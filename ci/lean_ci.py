#!/usr/bin/env python3
"""Deterministic, sharded from-source Lean verification for CI and audits.

Reuses proof/tools/integrity.py directly so source hashes, import closure,
forbidden-diagnostic rules and allowed-axiom checks stay single-sourced
without modifying any checksummed file inside proof/.
"""
from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import tempfile
import time

sys.dont_write_bytecode = True

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / 'proof'))

from tools.integrity import (  # noqa: E402
    ALLOWED,
    AXIOMS,
    BAD,
    DAG,
    HOME,
    META,
    MODULES,
    REQUIRED,
    ROOT,
    check_log,
    hash_file,
    ordered,
    package_audit,
    require,
    sha,
    source_audit,
)

# Recorded timings from proof/evidence/results.json are used solely to balance
# static shard sizes; verification never reuses prebuilt objects.
_TIMINGS_FILE = HOME / 'evidence/results.json'
_COSTS = (
    json.loads(_TIMINGS_FILE.read_text())['modules']
    if _TIMINGS_FILE.is_file()
    else {}
)


def _mod_cost(m: str) -> float:
    row = _COSTS.get(m, {})
    return float(row.get('build', {}).get('seconds', 1.0)) + float(
        row.get('replay', {}).get('seconds', 1.0)
    )


def _ancestors() -> dict[str, set[str]]:
    memo: dict[str, set[str]] = {}

    def visit(m: str) -> set[str]:
        if m not in memo:
            s = {m}
            for d in DAG[m]:
                s |= visit(d)
            memo[m] = s
        return memo[m]

    for m in MODULES:
        visit(m)
    return memo


def _split_chain(
    nodes: set[str], anc: dict[str, set[str]], parts: int
) -> list[set[str]]:
    seq = sorted(nodes, key=lambda m: (len(anc[m]), m))
    total = sum(_mod_cost(m) for m in seq)
    chunks: list[set[str]] = []
    cur: set[str] = set()
    acc = 0.0
    for idx, m in enumerate(seq):
        cur.add(m)
        acc += _mod_cost(m)
        remaining_items = len(seq) - idx - 1
        needed_chunks = parts - len(chunks) - 1
        if needed_chunks > 0 and (
            acc >= total / parts or remaining_items == needed_chunks
        ):
            chunks.append(cur)
            cur = set()
            acc = 0.0
    if cur:
        chunks.append(cur)
    require(len(chunks) == parts, f'Chain split expected {parts}, got {len(chunks)}')
    return chunks


def _greedy_bins(nodes: set[str], count: int) -> list[set[str]]:
    bins = [set() for _ in range(count)]
    loads = [0.0] * count
    for m in sorted(nodes, key=lambda x: (-_mod_cost(x), x)):
        i = min(range(count), key=lambda k: loads[k])
        bins[i].add(m)
        loads[i] += _mod_cost(m)
    return bins


def build_plan() -> tuple[dict[str, set[str]], dict[str, list[str]]]:
    """Partition all 2,106 local modules into balanced, dependency-closed shards."""
    anc = _ancestors()
    work: dict[str, set[str]] = {}
    needs: dict[str, list[str]] = {}

    # --- Upstream 6- and 7-set proofs (Puntos25, PresentResult, AbsentResult) ---
    p25, pr, ab = anc['Puntos25'], anc['PresentResult'], anc['AbsentResult']
    lopez_base = (p25 & pr) | (pr & ab) | (p25 & ab) | anc['Recinto']
    lopez_base |= {m for m in pr if 'Ledger' in m or m == 'PresentAdjustment'}
    lopez_base |= {m for m in ab if 'Ledger' in m or m == 'AbsentAdjustment'}
    lopez_base = set().union(*(anc[m] for m in lopez_base))

    work['lopez-base'] = lopez_base
    needs['lopez-base'] = []

    chain_parts = {
        'ImpinAPlus': 2,
        'ImpinCPlus': 2,
        'ImpoutBPlus': 2,
        'ImpoutCPlus': 3,
    }
    for name, parts in chain_parts.items():
        chunks = _split_chain(anc[name] - lopez_base, anc, parts)
        prev_groups = ['lopez-base']
        for idx, chunk in enumerate(chunks, 1):
            g = f'six-{name}-{idx}'
            work[g] = chunk
            needs[g] = list(prev_groups)
            prev_groups.append(g)

    for idx, bucket in enumerate(
        _greedy_bins(pr - lopez_base - {'PresentResult'}, 4), 1
    ):
        g = f'seven-present-{idx}'
        work[g] = bucket
        needs[g] = ['lopez-base']

    for idx, bucket in enumerate(
        _greedy_bins(ab - lopez_base - {'AbsentResult'}, 5), 1
    ):
        g = f'seven-absent-{idx}'
        work[g] = bucket
        needs[g] = ['lopez-base']

    # --- Eight-set certificates & higher-rank induction ---
    f_base = set.intersection(*(anc[d] for d in DAG['Frontier']))
    paid_defs = {
        'P1': [
            'P1LowFixedPaid', 'P1LowOrdPaid', 'CostsP1Low',
            'P1HighFixedPaid', 'P1HighOrdPaid', 'CostsP1High',
        ],
        'Q1': [
            'Q1LowFixedPaid', 'Q1LowOrdPaid', 'CostsQ1Low',
            'Q1HighFixedPaid', 'Q1HighOrdPaid', 'CostsQ1High',
        ],
        'Q0': [
            'Q0LowFixedPaid', 'Q0LowOrdPaid', 'CostsQ0Low',
            'Q0HighOrdPaid', 'CostsQ0High',
        ],
    }
    paid_ancs = {k: set().union(*(anc[x] for x in xs)) for k, xs in paid_defs.items()}
    rem_anc = anc['Remainder']
    ax_anc = anc['AllAxes'] | anc['Frequencies']

    eight_base = set(f_base)
    all_subs = [paid_ancs['P1'], paid_ancs['Q1'], paid_ancs['Q0'], rem_anc, ax_anc]
    for m in set().union(*all_subs):
        if sum(m in s for s in all_subs) >= 2:
            eight_base |= anc[m]

    work['eight-base'] = eight_base
    needs['eight-base'] = []

    work['eight-rem'] = rem_anc - eight_base
    needs['eight-rem'] = ['eight-base']
    work['eight-p1'] = paid_ancs['P1'] - eight_base
    needs['eight-p1'] = ['eight-base']
    work['eight-q1'] = (paid_ancs['Q1'] | ax_anc) - eight_base
    needs['eight-q1'] = ['eight-base']
    work['eight-q0'] = paid_ancs['Q0'] - eight_base
    needs['eight-q0'] = ['eight-base']

    eight_w12 = (
        work['eight-base']
        | work['eight-rem']
        | work['eight-p1']
        | work['eight-q1']
        | work['eight-q0']
    )
    mid_set = anc['MapAssembly'] - eight_w12
    work['eight-mid'] = mid_set
    needs['eight-mid'] = ['eight-base', 'eight-rem', 'eight-p1', 'eight-q1', 'eight-q0']

    lopez_done = (
        lopez_base
        | (p25 - {'Puntos25'})
        | (pr - {'PresentResult'})
        | (ab - {'AbsentResult'})
    )
    eight_mid_done = eight_w12 | mid_set
    remaining = set(MODULES) - lopez_done - eight_mid_done
    lopez_roots = {'Puntos25', 'PresentResult', 'AbsentResult'}
    indep = {m for m in remaining if not (anc[m] & lopez_roots)}
    final = remaining - indep

    amc_rem = (anc['AllMapsChecked'] - eight_mid_done) - {'AllMapsChecked'}
    post_amc = indep - amc_rem

    work['eight-maps'] = amc_rem
    needs['eight-maps'] = needs['eight-mid'] + ['eight-mid']

    work['eight-higher'] = post_amc
    needs['eight-higher'] = ['lopez-base'] + needs['eight-maps'] + ['eight-maps']

    work['report'] = final
    needs['report'] = [g for g in work if g != 'report']

    # Validate partition invariants strictly.
    total_count = sum(len(s) for s in work.values())
    union_set = set().union(*work.values())
    require(
        total_count == len(MODULES) and union_set == set(MODULES),
        f'Shard partition mismatch: sum={total_count}, union={len(union_set)}, total={len(MODULES)}',
    )
    for g, members in work.items():
        require(bool(members), f'Empty shard {g}')
        available = set(members)
        for dep_g in needs[g]:
            available |= work[dep_g]
        for m in members:
            missing = DAG[m] - available
            require(not missing, f'Shard {g} module {m} missing dependencies {sorted(missing)}')

    return work, needs


def _critical_path_hours(members: set[str]) -> float:
    cp: dict[str, float] = {}

    def f(m: str) -> float:
        if m not in cp:
            prev = [f(d) for d in DAG[m] if d in members]
            cp[m] = _mod_cost(m) / 3600.0 + (max(prev) if prev else 0.0)
        return cp[m]

    return max((f(m) for m in members), default=0.0)


def _run_text(args: list[str], cwd: Path, env: dict[str, str]) -> str:
    return subprocess.check_output(args, cwd=cwd, env=env, text=True).strip()


def _lean_env(mathlib: Path) -> tuple[dict[str, str], str, str, str, list[Path]]:
    env = dict(os.environ, LEAN_NUM_THREADS='1')
    env.pop('LEAN_PATH', None)
    env.pop('LEAN_SRC_PATH', None)
    prefix = Path(_run_text(['lean', '--print-prefix'], HOME, env)).resolve()
    lean = str(prefix / 'bin' / 'lean')
    checker = str(prefix / 'bin' / 'leanchecker')
    version = _run_text([lean, '--version'], HOME, env)
    require(
        f"version {META['lean']}," in version and META['lean_commit'] in version,
        f'Wrong Lean toolchain: {version}',
    )
    rev = _run_text(['git', 'rev-parse', 'HEAD'], mathlib, env)
    require(rev == META['mathlib'], f'Wrong Mathlib revision: {rev}')
    subprocess.run(['git', 'diff', '--quiet', 'HEAD', '--'], cwd=mathlib, env=env, check=True)
    path = _run_text([str(prefix / 'bin' / 'lake'), 'env', 'printenv', 'LEAN_PATH'], mathlib, env)
    dirs = [(mathlib / p).resolve() for p in path.split(os.pathsep) if p]
    require(
        bool(dirs) and all(p.is_relative_to(mathlib) or p.is_relative_to(prefix) for p in dirs),
        'Unexpected external project on LEAN_PATH',
    )
    for m in (HOME / 'MathlibModules.txt').read_text().splitlines():
        obj = Path(*m.split('.')).with_suffix('.olean')
        require(any((p / obj).is_file() for p in dirs), f'Missing Mathlib module {m}')
    return env, lean, checker, version, dirs


def _fresh_cmd(checker: str, target: str) -> list[str]:
    cmd = [checker, '--fresh', '-v', target]
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    limit = (65520 if sys.platform == 'darwin' else 65536) * 1024
    if hard != resource.RLIM_INFINITY:
        limit = min(limit, hard)
    if soft != resource.RLIM_INFINITY and soft < limit:
        cmd = [
            '/bin/sh', '-c', 'ulimit -S -s "$1" && shift && exec "$@"',
            'fresh-replay', str(limit // 1024), *cmd,
        ]
    return cmd


def _verify_incoming(
    group: str,
    members: set[str],
    dep_groups: list[str],
    work: dict[str, set[str]],
    incoming: Path | None,
) -> dict[str, dict]:
    """Validate incoming objects from upstream jobs in this run; refuse any prebuilt owned module."""
    if not dep_groups:
        return {}
    require(incoming is not None and incoming.is_dir(), f'Group {group} requires --incoming directory')
    manifest_dir = incoming / 'manifests'
    require(manifest_dir.is_dir(), f'Missing upstream manifests directory in {incoming}')
    upstream_records: dict[str, dict] = {}
    for dg in dep_groups:
        mf = manifest_dir / f'{dg}.json'
        require(mf.is_file(), f'Missing upstream manifest {mf}')
        data = json.loads(mf.read_text())
        require(data.get('group') == dg, f'Manifest group mismatch at {mf}')
        require(set(data.get('modules', {})) == work[dg], f'Manifest module list mismatch at {mf}')
        for m, rec in data['modules'].items():
            require(m not in members, f'Refusing pre-existing object for owned module {m}')
            require(rec.get('source') == MODULES[m]['sha256'], f'Upstream source hash mismatch at {m}')
            olean = incoming / f'{m}.olean'
            require(olean.is_file() and not olean.is_symlink(), f'Missing upstream object {olean}')
            require(hash_file(olean) == rec.get('object'), f'Upstream object hash mismatch at {m}')
            upstream_records[m] = rec
    for m in members:
        require(not (incoming / f'{m}.olean').exists(), f'Pre-existing object found for owned module {m}')
    return upstream_records


def _run_extra_checks(
    lean: str,
    checker: str,
    env: dict[str, str],
    out_dir: Path,
    incoming: Path | None,
    mathlib: Path,
    logs_dir: Path,
) -> dict:
    """Run Declarations audit, Claims tests, Check1020 bridge, upstream challenge, and negative controls."""
    summary: dict = {}

    # 1. Declaration and proof-term traversal audit
    print('Running proof/tools/Declarations.lean...', flush=True)
    decl_out = subprocess.check_output(
        [lean, '-j1', '-M8000', '-s131072', '../tools/Declarations.lean'],
        cwd=HOME / 'src',
        env=env,
        stderr=subprocess.STDOUT,
    )
    (logs_dir / 'declarations.txt').write_bytes(decl_out)
    require(
        b'No locally declared axioms. All local axiom lists passed.' in decl_out
        and b'Axioms reached by traversal' in decl_out,
        'Declaration audit did not pass',
    )
    summary['declarations'] = {'status': 0, 'sha256': sha(decl_out)}

    # 2. Standalone consumer tests (proof/tests/Claims.lean)
    print('Compiling and replaying proof/tests/Claims.lean...', flush=True)
    with tempfile.TemporaryDirectory(prefix='claims-') as tmp:
        c_env = dict(env, LEAN_PATH=tmp + os.pathsep + env['LEAN_PATH'])
        obj = Path(tmp) / 'Claims.olean'
        for phase, cmd in [
            ('build', [lean, '-j1', '-M5500', '-s131072', '-o', str(obj), 'Claims.lean']),
            ('replay', [checker, '-v', 'Claims']),
        ]:
            res = subprocess.run(
                cmd, cwd=HOME / 'tests', env=c_env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT
            )
            (logs_dir / f'Claims.{phase}.txt').write_bytes(res.stdout)
            require(res.returncode == 0, f'Claims {phase} failed')
            check_log('Claims', phase, res.stdout)
            if phase == 'build':
                text = res.stdout.decode()
                for name in [
                    'exact_cardinality', 'boundaries', 'equality_above_boundary',
                    'gap_at_33', 'restricted_at_36',
                ]:
                    require(f"'ReleaseTests.{name}' depends on axioms:" in text, f'Missing {name}')
    summary['claims'] = {'status': 0}

    # 3. The empty-environment replay runs in its own opt-in job (see run_fresh):
    #    it is expected to exceed the 6-hour limit on GitHub-hosted jobs.

    # 4. Formal Conjectures statement bridge (review/Check1020.lean)
    bridge = REPO / 'review/Check1020.lean'
    if bridge.is_file():
        print('Compiling and replaying review/Check1020.lean...', flush=True)
        with tempfile.TemporaryDirectory(prefix='bridge-') as tmp:
            b_env = dict(env, LEAN_PATH=tmp + os.pathsep + env['LEAN_PATH'])
            obj = Path(tmp) / 'Check1020.olean'
            for phase, cmd in [
                ('build', [lean, '-j1', '-M5500', '-s131072', '-o', str(obj), 'Check1020.lean']),
                ('replay', [checker, '-v', 'Check1020']),
            ]:
                res = subprocess.run(
                    cmd, cwd=bridge.parent, env=b_env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT
                )
                (logs_dir / f'Check1020.{phase}.txt').write_bytes(res.stdout)
                require(res.returncode == 0, f'Check1020 {phase} failed')
                check_log('Check1020', phase, res.stdout)
                if phase == 'build':
                    text = res.stdout.decode()
                    for decl in ('Erdos1020.check_1020', 'Erdos1020.check_1020_through_eight'):
                        require(f"'{decl}' depends on axioms:" in text, f'Missing {decl} report')
        summary['check_1020'] = {'status': 0}

    # 4b. Paper reader checks (paper/CheckPaper.lean)
    check_paper = REPO / 'paper/CheckPaper.lean'
    if check_paper.is_file():
        print('Compiling and replaying paper/CheckPaper.lean...', flush=True)
        with tempfile.TemporaryDirectory(prefix='check-paper-') as tmp:
            p_env = dict(env, LEAN_PATH=tmp + os.pathsep + env['LEAN_PATH'])
            obj = Path(tmp) / 'CheckPaper.olean'
            for phase, cmd in [
                ('build', [lean, '-j1', '-M5500', '-s131072', '-o', str(obj), 'CheckPaper.lean']),
                ('replay', [checker, '-v', 'CheckPaper']),
            ]:
                res = subprocess.run(
                    cmd, cwd=check_paper.parent, env=p_env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT
                )
                (logs_dir / f'CheckPaper.{phase}.txt').write_bytes(res.stdout)
                require(res.returncode == 0, f'CheckPaper {phase} failed')
                check_log('CheckPaper', phase, res.stdout)
                if phase == 'build':
                    text = res.stdout.decode()
                    for decl in (
                        'PaperChecks.rows',
                        'PaperChecks.limiting_branch',
                        'PaperChecks.lemma_four',
                        'PaperChecks.theorem_two',
                        'PaperChecks.deficit_table',
                    ):
                        require(f"'{decl}' depends on axioms:" in text, f'Missing {decl} report')
        summary['check_paper'] = {'status': 0}

    # 5. Independent upstream Stranger's Challenge (bypasses FCDefinitions.lean)
    challenge = REPO / 'scripts/upstream_challenge.py'
    if challenge.is_file():
        print("Running scripts/upstream_challenge.py --run against this run's objects...", flush=True)
        with tempfile.TemporaryDirectory(prefix='upstream-work-') as tmp:
            work_dir = Path(tmp)
            objs = work_dir / 'objects'
            objs.mkdir()
            if incoming is not None:
                for p in incoming.glob('*.olean'):
                    (objs / p.name).symlink_to(p)
            for p in out_dir.glob('*.olean'):
                (objs / p.name).symlink_to(p)
            res = subprocess.run(
                [
                    sys.executable, '-B', str(challenge),
                    '--run', '--mathlib', str(mathlib), '--work', str(work_dir),
                ],
                cwd=REPO,
                env=env,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
            )
            (logs_dir / 'upstream_challenge.txt').write_bytes(res.stdout)
            if res.returncode != 0:
                sys.stdout.buffer.write(res.stdout)
                raise RuntimeError(f'upstream_challenge.py failed (exit {res.returncode})')
        summary['upstream_challenge'] = {'status': 0}

    # 6. Negative controls: tampered boundary claims MUST fail to compile
    neg_dir = REPO / 'review/negative'
    neg_results = {}
    if neg_dir.is_dir():
        for neg_file in sorted(neg_dir.glob('*.lean')):
            print(f'Checking negative control (must fail): {neg_file.name}...', flush=True)
            with tempfile.TemporaryDirectory(prefix='neg-') as tmp:
                n_env = dict(env, LEAN_PATH=tmp + os.pathsep + env['LEAN_PATH'])
                obj = Path(tmp) / (neg_file.stem + '.olean')
                res = subprocess.run(
                    [lean, '-j1', '-M5500', '-s131072', '-o', str(obj), neg_file.name],
                    cwd=neg_dir,
                    env=n_env,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT,
                )
                (logs_dir / f'negative.{neg_file.stem}.txt').write_bytes(res.stdout)
                require(
                    res.returncode != 0,
                    f'NEGATIVE CONTROL FAILED: {neg_file.name} unexpectedly compiled!',
                )
                neg_results[neg_file.name] = {'rejected': True, 'returncode': res.returncode}
    summary['negative_controls'] = neg_results
    return summary


def run_group(args: argparse.Namespace) -> None:
    source_audit()
    package_audit()
    work, needs = build_plan()
    group = args.group
    require(group in work, f'Unknown shard group: {group}')

    members = work[group]
    dep_groups = needs[group]
    incoming = args.incoming.resolve() if args.incoming else None
    out_dir = args.out.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / 'manifests').mkdir(exist_ok=True)
    logs_dir = out_dir / 'logs'
    logs_dir.mkdir(exist_ok=True)

    upstream = _verify_incoming(group, members, dep_groups, work, incoming)
    env, lean, checker, version, mathlib_dirs = _lean_env(args.mathlib.resolve())

    search_dirs = [out_dir]
    if incoming is not None:
        search_dirs.append(incoming)
    search_dirs.extend(mathlib_dirs)
    env['LEAN_PATH'] = os.pathsep.join(map(str, search_dirs))

    # Refuse pre-existing objects in out_dir for owned modules
    for m in members:
        require(not (out_dir / f'{m}.olean').exists(), f'Pre-existing output object for {m}')

    # Schedule in dependency order prioritizing longest remaining build cost
    all_order = [m for m in ordered(ROOT) if m in members]
    rem_cost = {m: _mod_cost(m) for m in all_order}
    for m in reversed(all_order):
        for d in DAG[m]:
            if d in rem_cost:
                rem_cost[d] = max(rem_cost[d], rem_cost[m] + _mod_cost(d))

    built: set[str] = set()
    replayed: set[str] = set()
    busy: set[str] = set()
    records: dict[str, dict] = {}

    def verify_one(m: str, phase: str) -> tuple[str, float, list[str]]:
        binary = out_dir / f'{m}.olean'
        log_path = logs_dir / f'{m}.{phase}.txt'
        if phase == 'build':
            cmd = [lean, '-j1', '-M6400', '-s131072', '-o', str(binary), m + '.lean']
        else:
            cmd = [checker, '-v', m]
        t0 = time.monotonic()
        print(f'+ {phase} {m}', flush=True)
        with log_path.open('wb') as f:
            res = subprocess.run(cmd, stdout=f, stderr=subprocess.STDOUT, cwd=HOME / 'src', env=env)
        secs = round(time.monotonic() - t0, 3)
        output = log_path.read_bytes()
        if res.returncode != 0:
            sys.stdout.buffer.write(output)
            raise RuntimeError(f'{phase} of {m} failed (exit {res.returncode})')
        check_log(m, phase, output)
        require(hash_file(HOME / 'src' / f'{m}.lean') == MODULES[m]['sha256'], f'Source mutated: {m}')
        obj_hash = hash_file(binary)
        axioms = []
        if phase == 'build':
            for name, ax in AXIOMS.findall(output.decode()):
                deps = sorted(x.strip() for x in ax.split(',') if x.strip())
                require(set(deps) <= ALLOWED, f'Disallowed axioms for {name}: {deps}')
                axioms.append(f"'{name}' depends on axioms: [{', '.join(deps)}]")
            if group == 'report' or m in REQUIRED:
                sys.stdout.buffer.write(output)
        else:
            require(records[m]['object'] == obj_hash, f'Object changed during replay: {m}')
        return obj_hash, secs, axioms

    print(
        f'Building shard {group}: {len(members)} modules with --jobs {args.jobs} '
        f'(incoming={len(upstream)} upstream modules).',
        flush=True,
    )
    active = {}
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while len(replayed) < len(members):
            eligible = [
                m for m in all_order
                if m not in built and m not in busy and (DAG[m] & members) <= built
            ]
            checks = [m for m in built if m not in replayed and m not in busy]
            todo = [(m, 'build') for m in sorted(eligible, key=lambda a: -rem_cost[a])]
            todo += [(m, 'replay') for m in sorted(checks, key=lambda a: -_mod_cost(a))]
            for m, phase in todo[: args.jobs - len(active)]:
                busy.add(m)
                active[pool.submit(verify_one, m, phase)] = (m, phase)
            require(bool(active), f'Stalled dependency scheduler in group {group}')
            done_futs, _ = wait(active, return_when=FIRST_COMPLETED)
            for fut in done_futs:
                m, phase = active.pop(fut)
                busy.remove(m)
                obj_hash, secs, axioms = fut.result()
                if phase == 'build':
                    built.add(m)
                    records[m] = {
                        'source': MODULES[m]['sha256'],
                        'object': obj_hash,
                        'build_seconds': secs,
                        'axioms': axioms,
                    }
                else:
                    replayed.add(m)
                    records[m]['replay_seconds'] = secs
                print(
                    f'- {phase} {m} {secs}s (built {len(built)}/{len(members)}, '
                    f'replayed {len(replayed)}/{len(members)})',
                    flush=True,
                )

    manifest = {
        'group': group,
        'lean': version,
        'mathlib': META['mathlib'],
        'modules': records,
    }
    (out_dir / 'manifests' / f'{group}.json').write_text(
        json.dumps(manifest, indent=2, sort_keys=True) + '\n'
    )

    if group == 'report':
        all_records = dict(upstream)
        all_records.update(records)
        require(
            set(all_records) == set(MODULES),
            f'Final inventory incomplete: {len(all_records)} != {len(MODULES)}',
        )
        extras = _run_extra_checks(
            lean, checker, env, out_dir, incoming, args.mathlib.resolve(), logs_dir
        )
        final_report = {
            'lean': version,
            'mathlib': META['mathlib'],
            'root': ROOT,
            'total_modules': len(all_records),
            'extras': extras,
            'modules': all_records,
        }
        (out_dir / 'ci-report.json').write_text(
            json.dumps(final_report, indent=2, sort_keys=True) + '\n'
        )
        print(
            f'SUCCESS: Verified all {len(all_records)} modules from source + statement bridges + '
            'negative controls. Empty-environment replay is a separate job.',
            flush=True,
        )


def run_fresh(args: argparse.Namespace) -> None:
    """Replay ExactStatement and all its imports from an empty environment, using this run's objects."""
    source_audit()
    package_audit()
    work, _ = build_plan()
    incoming = args.incoming.resolve()
    out_dir = args.out.resolve()
    logs_dir = out_dir / 'logs'
    logs_dir.mkdir(parents=True, exist_ok=True)

    records = _verify_incoming('fresh-replay', set(), list(work), work, incoming)
    require(set(records) == set(MODULES), f'Incomplete objects: {len(records)} != {len(MODULES)}')
    env, _, checker, version, mathlib_dirs = _lean_env(args.mathlib.resolve())
    env['LEAN_PATH'] = os.pathsep.join(map(str, [incoming, *mathlib_dirs]))

    print(f'Running empty-environment fresh replay: leanchecker --fresh -v {ROOT}...', flush=True)
    log_path = logs_dir / f'{ROOT}.fresh.txt'
    t0 = time.monotonic()
    with log_path.open('wb') as f:
        res = subprocess.run(
            _fresh_cmd(checker, ROOT), cwd=HOME / 'src', env=env, stdout=f, stderr=subprocess.STDOUT
        )
    secs = round(time.monotonic() - t0, 3)
    output = log_path.read_bytes()
    if res.returncode != 0:
        sys.stdout.buffer.write(output)
        raise RuntimeError(f'Fresh replay of {ROOT} failed (exit {res.returncode})')
    check_log(ROOT, 'fresh', output)
    obj_hash = hash_file(incoming / f'{ROOT}.olean')
    require(obj_hash == records[ROOT]['object'], f'Object changed during fresh replay: {ROOT}')
    (out_dir / 'fresh-report.json').write_text(
        json.dumps(
            {
                'lean': version,
                'mathlib': META['mathlib'],
                'root': ROOT,
                'object': obj_hash,
                'seconds': secs,
                'sha256': sha(output),
                'status': 0,
            },
            indent=2,
            sort_keys=True,
        )
        + '\n'
    )
    print(f'SUCCESS: Fresh kernel replay of {ROOT} passed in {secs}s.', flush=True)


def print_plan(as_json: bool) -> None:
    source_audit()
    work, needs = build_plan()
    rows = []
    for g, members in work.items():
        cpu_h = sum(_mod_cost(m) for m in members) / 3600.0
        crit_h = _critical_path_hours(members)
        rows.append(
            {
                'group': g,
                'modules': len(members),
                'cpu_hours': round(cpu_h, 2),
                'critical_path_hours': round(crit_h, 2),
                'needs': needs[g],
            }
        )
    if as_json:
        print(json.dumps({'total_modules': len(MODULES), 'groups': rows}, indent=2))
        return
    print(f'Verified disjoint CI plan: {len(rows)} jobs covering all {len(MODULES)} modules.')
    print(f'{"Group":20s} {"Mods":>5s} {"CPU-h":>7s} {"Crit-h":>7s}  Needs')
    for r in rows:
        print(
            f"{r['group']:20s} {r['modules']:5d} {r['cpu_hours']:7.2f} "
            f"{r['critical_path_hours']:7.2f}  {len(r['needs'])} upstream"
        )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='cmd', required=True)
    p_plan = sub.add_parser('plan', help='validate and display the CI shard plan')
    p_plan.add_argument('--json', action='store_true')

    p_run = sub.add_parser('run', help='compile and replay one shard from source')
    p_run.add_argument('--group', required=True)
    p_run.add_argument('--mathlib', type=Path, required=True)
    p_run.add_argument('--out', type=Path, required=True)
    p_run.add_argument('--incoming', type=Path)
    p_run.add_argument('--jobs', type=int, default=2)

    p_fresh = sub.add_parser('fresh', help='replay the full closure from an empty environment')
    p_fresh.add_argument('--mathlib', type=Path, required=True)
    p_fresh.add_argument('--incoming', type=Path, required=True)
    p_fresh.add_argument('--out', type=Path, required=True)

    args = parser.parse_args()
    if args.cmd == 'plan':
        print_plan(args.json)
    elif args.cmd == 'fresh':
        run_fresh(args)
    else:
        run_group(args)


if __name__ == '__main__':
    main()
