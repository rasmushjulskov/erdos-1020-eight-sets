"""Source, log and dependency checks shared by the audit and rebuild modes."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import zipfile

HOME = Path(__file__).resolve().parents[1]
META = json.loads((HOME / 'MODULES.json').read_text())
MODULES = META['modules']
ROOT = META['root']
DAG = {m: set(row['imports']) & MODULES.keys() for m, row in MODULES.items()}
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
BAD = re.compile(r'error:|error\(|sorryAx|ofReduceBool|ofReduceNat|declaration uses .sorry.|\bpanic\b', re.I)
AXIOMS = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", re.S)
REQUIRED = {
    'SliceCases': {'Erdos1020.FourBounds.' + x for x in
       ('critical37', 'critical38', 'critical37_iff', 'critical38_iff')},
    'SliceDeletion': {'Erdos1020.Slice.' + x for x in
       ('deletion36', 'deletion37', 'through_clique')},
    'CertifiedRanks': {'Four.result25', 'Four.Grid.Present.solve', 'Four.Grid.Absent.solve',
                       'Erdos1020.Eight.six_certified', 'Erdos1020.Eight.seven_certified',
                       'Erdos1020.Eight.ranks'},
    'FourCases': {'Erdos1020.' + x for x in ('four_through_eight', 'four_all_sizes',
        'four_reduction', 'four_obstructions', 'nine_reduction', 'test_thirty_eight', 'higher_stars', 'higher_mixed', 'higher_counts', 'nine_classified', 'nine_known', 'nine_intervals', 'nine_strict')},
    'EightSolution': {'Erdos1020.' + x for x in (
        'erdos_1020_8_4', 'eight_all', 'eight_equality', 'eight_maximizers',
        'eight_uncovered', 'eight_near', 'eight_layers', 'eight_at_33',
        'eight_uncovered_33', 'eight_layers_33', 'eight_second_33', 'eight_first',
        'eight_first_33', 'eight_window', 'eight_sharp_layers', 'eight_guarantee', 'eight_exact_threshold', 'eight_restricted', 'eight_restricted_iff', 'eight_boundary_count', 'Eight.first_achieved', 'Eight.before_first',
        'Eight.exact_threshold', 'Eight.after_count', 'Eight.Example.witness')},
    'ExactStatement': {'EightFiniteSets.' + x for x in
        ('maximum', 'equality', 'unique_triple_33', 'counts', 'uncovered_boundary', 'four_maximum', 'restricted', 'restricted_equality', 'first_exceptional_count', 'nine_maximum', 'nine_equality', 'nine_bounds', 'nine_restricted', 'nine_restricted_equality', 'nine_counts', 'nine_counts_early')},
}

def require(condition, message):
    if not condition:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def hash_file(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b''):
            h.update(chunk)
    return h.hexdigest()

def ordered(target):
    """Dependency order, rejecting any cycle."""
    done, busy, queue = set(), set(), []
    def visit(m):
        if m in done:
            return
        require(m not in busy and m in DAG, f'Invalid dependency at {m}')
        busy.add(m)
        for k in sorted(DAG[m]):
            visit(k)
        busy.remove(m)
        done.add(m)
        queue.append(m)
    visit(target)
    return queue

def source_audit():
    require(set(ordered(ROOT)) == set(MODULES), 'Inventory differs from the root closure')
    names = {m + '.lean' for m in MODULES}
    require({p.name for p in (HOME / 'src').iterdir()} == names, 'Unexpected source tree contents')
    ext = set()
    for m, row in MODULES.items():
        require(re.fullmatch(r'[A-Za-z0-9_]+', m), f'Bad module name {m}')
        path = HOME / 'src' / (m + '.lean')
        require(not path.is_symlink(), f'Symlink source at {m}')
        # Read the full source file once (no prefix cap) so both hash and
        # import/header checks cover every byte without double I/O.
        raw = path.read_bytes()
        require(sha(raw) == row['sha256'], f'Source mismatch at {m}')
        if b'prelude' in raw or b'module' in raw:
            require(not re.search(rb'^[ \t]*(?:prelude|module)\b', raw, re.M),
                    f'Unexpected prelude/module header at {m}')
        direct = re.findall(rb'^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+([a-zA-Z0-9._]+)', raw, re.M) if b'import' in raw else []
        require(sorted({d.decode() for d in direct}) == row['imports'], f'Import mismatch at {m}')
        ext.update(set(row['imports']) - MODULES.keys())
    math = set((HOME / 'MathlibModules.txt').read_text().splitlines())
    require(ext == math | {'Std', 'Lean.Elab.Term'}, 'Unexpected external dependency')
    require(all(x.startswith('Mathlib.') for x in math), 'Invalid Mathlib list')
    print(f'Source integrity passed for all {len(MODULES)} local modules and {len(math)} direct Mathlib imports.')

def check_log(m, phase, data):
    text = data.decode()
    require(not BAD.search(text), f'Unexpected diagnostic in {m} {phase}')
    if phase == 'build':
        seen = {}
        for name, axioms in AXIOMS.findall(text):
            dependencies = {x.strip() for x in axioms.split(',') if x.strip()}
            require(dependencies <= ALLOWED, f'Unexpected axioms at {name}: {dependencies - ALLOWED}')
            seen[name] = dependencies
        missing = REQUIRED.get(m, set()) - seen.keys()
        require(not missing, f'Expected axiom reports missing in {m}: {missing}')
        return len(seen)
    expected = f'replaying {m}' + (' with --fresh' if phase == 'fresh' else '')
    require(text.strip() == expected, f'Unexpected replay output at {m}: {text[:250]}')
    return 0

def package_audit():
    lines = (HOME / 'SHA256SUMS').read_text().splitlines()
    files = set()
    for line in lines:
        digest, rel = line.split('  ', 1)
        p = HOME / rel
        require(not Path(rel).is_absolute() and Path(rel).as_posix() == rel
                and '..' not in Path(rel).parts and rel not in files and p.resolve().is_relative_to(HOME),
                f'Invalid manifest path {rel}')
        files.add(rel)
        if rel.startswith('src/'):
            require(p.stem in MODULES and rel == 'src/' + p.stem + '.lean'
                    and digest == MODULES[p.stem]['sha256'], f'Manifest mismatch at {rel}')
        else:
            require(not p.is_symlink() and hash_file(p) == digest, f'Checksum mismatch at {rel}')
    require({f'src/{m}.lean' for m in MODULES} <= files, 'Source missing from manifest')
    require({'MODULES.json', 'verify.py', 'tools/integrity.py', 'MathlibModules.txt',
             'tests/Claims.lean', 'tools/Declarations.lean', 'finite/recount.py', 'finite/inputs.sha256',
             'evidence/results.json', 'evidence/logs.zip', 'evidence/declarations.txt', 'lean-toolchain'} <= files,
            'Incomplete package manifest')
    print(f'Package checksums passed for {len(files)} files.')

def evidence_audit():
    evidence = HOME / 'evidence'
    data = json.loads((evidence / 'results.json').read_text())
    require(all(data.get(k) == META[k] for k in ('lean', 'lean_commit', 'mathlib', 'root', 'lopez', 'formal_conjectures')),
            'Version mismatch in the recorded run')
    has_fresh = 'fresh' in data
    require(has_fresh == (evidence / 'fresh.txt').is_file(), 'Inconsistent fresh replay record')
    results = data['modules']
    require(set(MODULES) == set(results), 'Incomplete build or replay inventory')
    reports = 0
    warnings = []
    with zipfile.ZipFile(evidence / 'logs.zip') as archive:
        expected = {f'{phase}/{m}.txt' for m in results for phase in ('build','replay')}
        if has_fresh:
            expected.add('fresh/' + ROOT + '.txt')
        require(len(archive.infolist()) == len(expected) and set(archive.namelist()) == expected,
                'Wrong inventory in recorded logs')
        for m, row in results.items():
            require(row['source'] == MODULES[m]['sha256'], f'Stale source at {m}')
            deps = {d: results[d]['object'] for d in DAG[m]}
            require(row['imports'] == deps, f'Stale dependency at {m}')
            for phase in ('build', 'replay'):
                info = row[phase]
                log = archive.read(f'{phase}/{m}.txt')
                require(info['status'] == 0 and sha(log) == info['log'], f'Stale {phase} of {m}')
                require(row['object'] == info['object'], f'Object mismatch at {m} {phase}')
                reports += check_log(m, phase, log)
                if phase == 'build':
                    warnings.extend(s for s in log.decode().splitlines() if 'warning:' in s)
                if phase == 'build' and m in REQUIRED:
                    require(log == (evidence / f'{m}.txt').read_bytes(), f'Mismatched transcript for {m}')
        if has_fresh:
            info = data['fresh']
            log = archive.read('fresh/' + ROOT + '.txt')
            require(info['status'] == 0 and sha(log) == info['log'] and
                    info['object'] == results[ROOT]['object'], 'Stale fresh replay')
            require(log == (evidence / 'fresh.txt').read_bytes(), 'Mismatched final replay transcript')
            check_log(ROOT, 'fresh', log)
    require(sorted(warnings) == sorted(data['stats']['warnings']), 'Warning inventory mismatch')
    require(data['stats']['modules'] == len(results) and data['stats']['axiom_reports'] == reports,
            'Mismatched totals in the record')
    check_declarations_record(evidence / 'declarations.txt', len(results))
    print(f'Recorded evidence passed for {len(results)} builds, {len(results)} individual replays, '
          f'{reports} printed axiom reports. Fresh replay present: {"fresh" in data}.')
    print('This audit checks records only. Use --build to run the prover locally.')
    return has_fresh


def check_declarations_record(path, expected_modules):
    require(path.is_file(), 'Missing declaration audit record')
    text = path.read_text()
    require(not BAD.search(text), 'Unexpected diagnostic in declarations record')
    m_mod = re.search(r'from (\d+) imported modules\.', text)
    require(m_mod and int(m_mod.group(1)) == expected_modules,
            'Module count mismatch in declarations record')
    require('No locally declared axioms. All local axiom lists passed.' in text,
            'Declaration audit did not confirm zero local axioms')
    m_ax = re.search(r'Axioms reached by traversal \[([^\]]*)\]', text)
    require(m_ax is not None, 'Missing traversal axiom summary in declarations record')
    traversed = {x.strip() for x in m_ax.group(1).split(',') if x.strip()}
    require(traversed <= ALLOWED, f'Unexpected axioms in traversal record: {traversed - ALLOWED}')

def upstream_audit(checkout):
    names = {'if_pos': 'ite_eq_left', 'if_neg': 'ite_eq_right',
             'dif_pos': 'dite_eq_left', 'dif_neg': 'dite_eq_right'}
    count = edits = 0
    for m, row in MODULES.items():
        if row['source'] not in ('lopez', 'extra'):
            continue
        old = (checkout / row['upstream']).read_bytes()
        require(sha(old) == row['original'], f'Upstream mismatch at {m}')
        if row['original'] != row['sha256']:
            old = re.sub(r'\b(?:d?if_(?:pos|neg))\b', lambda mat: names[mat[0]], old.decode()).encode()
            edits += 1
        require(sha(old) == row['sha256'], f'Port mismatch at {m}')
        count += 1
    print(f'Reproduced all {count} imported Lean modules, including {edits} syntax updates.')
