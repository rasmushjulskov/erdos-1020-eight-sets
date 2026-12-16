#!/usr/bin/env python3
"""Check an archive or rebuild its Lean sources. Python 3.10+ and a POSIX host."""
from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import fcntl
import json
import os
import resource
from pathlib import Path
import subprocess
import sys
import tempfile
import time

sys.dont_write_bytecode = True
from tools.integrity import (  # noqa: E402
    HOME, META, MODULES, DAG, ROOT, require, ordered, source_audit, package_audit,
    evidence_audit, upstream_audit, check_log, hash_file, sha,
)

def run_text(args, cwd, env):
    return subprocess.check_output(args, cwd=cwd, env=env, text=True).strip()

def environment(mathlib):
    env = dict(os.environ, LEAN_NUM_THREADS='1')
    env.pop('LEAN_PATH', None)
    env.pop('LEAN_SRC_PATH', None)
    prefix = Path(run_text(['lean', '--print-prefix'], HOME, env)).resolve()
    lean, checker = (str(prefix / 'bin' / name) for name in ('lean', 'leanchecker'))
    version = run_text([lean, '--version'], HOME, env)
    require(f"version {META['lean']}," in version and META['lean_commit'] in version,
            f'Wrong Lean toolchain: {version}')
    rev = run_text(['git', 'rev-parse', 'HEAD'], mathlib, env)
    require(rev == META['mathlib'], f'Wrong Mathlib revision: {rev}')
    subprocess.run(['git', 'diff', '--quiet', 'HEAD', '--'], cwd=mathlib, env=env, check=True)
    path = run_text([str(prefix / 'bin' / 'lake'), 'env', 'printenv', 'LEAN_PATH'], mathlib, env)
    dirs = [(mathlib / p).resolve() for p in path.split(os.pathsep) if p]
    require(dirs and all(p.is_relative_to(mathlib) or p.is_relative_to(prefix) for p in dirs),
            'An unexpected external project is on the Lean search path')
    for m in (HOME / 'MathlibModules.txt').read_text().splitlines():
        obj = Path(*m.split('.')).with_suffix('.olean')
        require(any((p / obj).is_file() for p in dirs), f'Missing {m}. See Mathlib cache setup in README.')
    print(version, flush=True)
    print(f'Mathlib {rev}', flush=True)
    return env, lean, checker, version, dirs

def write_json(path, data):
    tmp = path.with_suffix('.tmp')
    tmp.write_text(json.dumps(data, sort_keys=True) + '\n')
    tmp.replace(path)

def check_claims(lean, checker, env, logs, work):
    """Compile the release examples separately so they cannot affect the proof."""
    with tempfile.TemporaryDirectory(dir=work, prefix='claims-') as tmp:
        env = dict(env, LEAN_PATH=tmp + os.pathsep + env['LEAN_PATH'])
        obj = Path(tmp) / 'Claims.olean'
        steps = [('build', [lean, '-j1', '-M5500', '-s131072', '-o', str(obj), 'Claims.lean']),
                 ('replay', [checker, '-v', 'Claims'])]
        for phase, cmd in steps:
            result = subprocess.run(cmd, cwd=HOME / 'tests', env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT)
            log = logs / f'Claims.{phase}.txt'
            log.write_bytes(result.stdout)
            require(result.returncode == 0, f'Claim {phase} failed, see {log}')
            check_log('Claims', phase, result.stdout)
            if phase == 'build':
                for name in ['exact_cardinality', 'boundaries', 'equality_above_boundary',
                             'gap_at_33', 'restricted_at_36']:
                    require(f"'ReleaseTests.{name}' depends on axioms:" in result.stdout.decode(),
                            f'Missing {name} report')
    print('All five release claims compiled and replayed.', flush=True)


def rebuild(args):
    target = args.target or ROOT
    order = ordered(target)
    env, lean, checker, version, dirs = environment(args.mathlib.resolve())
    work = args.work.resolve()
    require(not work.is_relative_to(HOME / 'src'),
            'Choose a work directory outside the proof source directory.')
    work.mkdir(parents=True, exist_ok=True)
    lock = (work / 'lock').open('w')
    fcntl.flock(lock, fcntl.LOCK_NB | fcntl.LOCK_EX)
    obj, logs, receipts = (work / name for name in ('objects', 'logs', 'state'))
    if args.resume:
        require(all(p.is_dir() for p in (obj, logs, receipts)), '--resume needs an existing build.')
    else:
        require(not any(p.exists() for p in (obj, logs, receipts)),
                'Use a new --work directory, or --resume to validate and reuse this run.')
    for d in (obj, logs, receipts):
        d.mkdir(exist_ok=True)
    require(all(p.name in {m + '.olean' for m in MODULES} and p.is_file() and not p.is_symlink()
                for p in obj.iterdir()), 'Unexpected file in the local object directory')
    env['LEAN_PATH'] = os.pathsep.join(map(str, [obj] + dirs))
    built, replayed = {}, set()

    def inputs(m):
        return {'src': MODULES[m]['sha256'], 'lean': version, 'mathlib': META['mathlib'],
                'deps': {d: built[d] for d in DAG[m]}}

    def paths(m, phase):
        return obj / (m + '.olean'), logs / f'{m}.{phase}.txt', receipts / f'{m}.{phase}.json'

    def reuse(m, phase):
        binary, log, receipt = paths(m, phase)
        if not (receipt.is_file() and log.is_file() and binary.is_file()):
            return False
        row = json.loads(receipt.read_text())
        if row.get('inputs') != inputs(m) or row.get('module') != m or row.get('phase') != phase:
            return False
        if row.get('status') != 0 or row['log'] != hash_file(log):
            return False
        if row['obj'] != (hash_file(binary) if phase == 'build' else built[m]):
            return False
        check_log(m, phase, log.read_bytes())
        return row['obj']

    if args.resume:
        for m in order:
            if DAG[m] <= built.keys():
                h = reuse(m, 'build')
                if h:
                    built[m] = h
                    if reuse(m, 'replay'):
                        replayed.add(m)

    def verify(m, phase):
        binary, log, receipt = paths(m, phase)
        entry = {'module': m, 'phase': phase, 'inputs': inputs(m)}
        if phase == 'build':
            cmd = [lean, '-j1', '-M6400', '-s131072', '-o', str(binary), m + '.lean']
        elif phase == 'replay':
            cmd = [checker, '-v', m]
        else:
            cmd = [checker, '--fresh', '-v', m]
            # Darwin can reject setrlimit in an already running Python
            # process. Set the soft stack limit in the launching shell.
            soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
            limit = (65520 if sys.platform == 'darwin' else 65536) * 1024
            if hard != resource.RLIM_INFINITY:
                limit = min(limit, hard)
            if soft != resource.RLIM_INFINITY and soft < limit:
                cmd = ['/bin/sh', '-c', 'ulimit -S -s "$1" && shift && exec "$@"',
                       'fresh-replay', str(limit // 1024), *cmd]
        t = time.monotonic()
        print(f'+ {phase} {m}', flush=True)
        receipt.unlink(missing_ok=True)
        if phase == 'build':
            binary.unlink(missing_ok=True)
        with log.open('wb') as f:
            result = subprocess.run(cmd, stdout=f, stderr=subprocess.STDOUT, cwd=(HOME / 'src'), env=env)
        secs = round(time.monotonic() - t, 3)
        output = log.read_bytes()
        require(result.returncode == 0, f'{phase} of {m} failed, see {log}')
        check_log(m, phase, output)
        require(hash_file((HOME / 'src') / (m + '.lean')) == entry['inputs']['src'],
                f'Source changed during the build of {m}')
        key = hash_file(binary)
        require(phase == 'build' or built[m] == key, f'Object changed during replay at {m}')
        entry.update(status=0, obj=key, log=sha(output), secs=secs, warnings=output.count(b'warning:'))
        write_json(receipt, entry)
        return key, secs

    reused_builds, reused_replays = len(built), len(replayed)
    print(f'Checking {target} with {len(order)} modules, {len(built)} compiled and '
          f'{len(replayed)} replayed at start. Work directory {work}', flush=True)
    active, busy = {}, set()
    costs = {}
    if (HOME / 'evidence/results.json').is_file():
        costs = json.loads((HOME / 'evidence/results.json').read_text())['modules']
    def cost(m, phase):
        return costs.get(m, {}).get(phase, {}).get('seconds', 1)
    remaining = {m: cost(m, 'build') for m in order}
    for m in reversed(order):
        for d in DAG[m]:
            remaining[d] = max(remaining[d], remaining[m] + cost(d, 'build'))
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while len(replayed) < len(order):
            eligible = [m for m in order if m not in built and m not in busy and DAG[m] <= built.keys()]
            checks = [m for m in built if m not in replayed and m not in busy]
            todo = [(m, 'build') for m in sorted(eligible, key=lambda a: -remaining[a])]
            todo += [(m, 'replay') for m in sorted(checks, key=lambda a: -cost(a, 'replay'))]
            for m, phase in todo[:args.jobs - len(active)]:
                busy.add(m)
                active[pool.submit(verify, m, phase)] = (m, phase)
            require(active, 'No module ready. Check dependency graph.')
            finished, _ = wait(active, return_when=FIRST_COMPLETED)
            for future in finished:
                m, phase = active.pop(future)
                busy.remove(m)
                key, secs = future.result()
                if phase == 'build':
                    built[m] = key
                else:
                    replayed.add(m)
                print(f'- {phase} {m} {secs}s. Compiled {len(built)}, replayed {len(replayed)}.',
                      flush=True)
    if ROOT in built:
        print("Checking local axiom lists and traversing the final proof terms.", flush=True)
        cmd = [lean, '-j1', '-M8000', '-s131072', '../tools/Declarations.lean']
        out = subprocess.check_output(cmd, cwd=HOME / 'src', env=env, stderr=subprocess.STDOUT)
        (logs / 'declarations.txt').write_bytes(out)
        print(out.decode(), end='', flush=True)
        require(b'No locally declared axioms. All local axiom lists passed.' in out and
                b'Axioms reached by traversal' in out, 'The declaration audit did not finish.')
        check_claims(lean, checker, env, logs, work)
    if args.fresh:
        _, secs = verify(target, 'fresh')
        print(f'Fresh kernel replay passed for {target} in {secs}s.', flush=True)
    print(f'Passed {target}. Validated {len(order)} modules. '
          f'This run compiled {len(order)-reused_builds} and replayed {len(order)-reused_replays}. '
          f'Reused {reused_builds} builds and {reused_replays} replays.')
    print((logs / (target + '.build.txt')).read_text(), end='')

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--check', action='store_true', help='check the archive and recorded logs offline (default)')
    mode.add_argument('--sources', action='store_true', help='check source manifest and import closure only')
    mode.add_argument('--build', action='store_true', help='compile and replay in a clean local directory')
    parser.add_argument('--require-fresh-record', action='store_true',
                        help='require enclosed evidence of a complete replay from an empty environment')
    parser.add_argument('--mathlib', type=Path, default=HOME / 'mathlib4', help='pinned Mathlib checkout')
    parser.add_argument('--upstream', type=Path, help='optional pinned López checkout to compare')
    parser.add_argument('--jobs', type=int, default=2, help='concurrent single-threaded jobs')
    parser.add_argument('--work', type=Path, default=HOME / '.verify')
    parser.add_argument('--resume', action='store_true', help='validate and reuse your own local build')
    parser.add_argument('--fresh', action='store_true', help='extra replay from an empty Lean environment')
    parser.add_argument('--target', help='optional single module and its dependencies, default ExactStatement')
    args = parser.parse_args()
    require(not args.target or args.target in MODULES, 'Unknown Lean module.')
    require(args.jobs >= 1, '--jobs must be positive')
    require(args.build or not (args.resume or args.fresh or args.target), 'Use these options with --build.')
    require(not args.require_fresh_record or not (args.sources or args.build),
            'Use --require-fresh-record with --check.')
    source_audit()
    if args.upstream is not None:
        upstream_audit(args.upstream.resolve())
    if not args.sources:
        if not args.build or (HOME / 'SHA256SUMS').exists():
            package_audit()
            has_fresh = evidence_audit()
            require(has_fresh or not args.require_fresh_record,
                    'No full replay from an empty environment is recorded in this edition.')
        if args.build:
            rebuild(args)

if __name__ == '__main__':
    os.umask(0o077)
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(f'Verification failed: {error}')
