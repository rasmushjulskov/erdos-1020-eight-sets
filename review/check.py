#!/usr/bin/env python3
"""Single-command reviewer audit for offline records, manuscript tables, CI plan, red-team, and recount."""
from __future__ import annotations

import argparse
from math import comb
from pathlib import Path
import re
import subprocess
import sys

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parents[1]
PYTHON = [sys.executable, '-B']


def run(cmd: list[str], cwd: Path = ROOT) -> None:
    print(f'$ {" ".join(cmd)}', flush=True)
    subprocess.run(cmd, cwd=cwd, check=True)


def check_workflow_matches_plan() -> None:
    """Verify .github/workflows/lean.yml executes every shard produced by ci/lean_ci.py."""
    sys.path.insert(0, str(ROOT / 'ci'))
    import lean_ci  # noqa: E402

    work, _ = lean_ci.build_plan()
    wf = (ROOT / '.github/workflows/lean.yml').read_text()

    covered: set[str] = set()
    for name in work:
        if name in wf:
            covered.add(name)
    for chain in ('ImpinAPlus', 'ImpinCPlus', 'ImpoutBPlus', 'ImpoutCPlus'):
        if f'group: six-${{{{ matrix.chain }}}}-1' in wf and chain in wf:
            covered.add(f'six-{chain}-1')
        if f'group: six-${{{{ matrix.chain }}}}-2' in wf and chain in wf:
            covered.add(f'six-{chain}-2')

    missing = set(work) - covered
    if missing:
        raise SystemExit(f'Workflow .github/workflows/lean.yml is missing shards: {sorted(missing)}')
    print(f'Workflow .github/workflows/lean.yml covers all {len(work)} CI shards.')


def check_higher_ranks_table() -> None:
    """Verify HigherCases.lean start tables beat Frankl (7r-3) and Frankl-Kupavskii (28r)."""
    text = (ROOT / 'proof/src/HigherCases.lean').read_text()
    ord_block = text.split('def ordinaryStart', 1)[1].split('def restrictedStart', 1)[0]
    res_block = text.split('def restrictedStart', 1)[1].split('theorem ordinaryRange', 1)[0]

    ord_map = {int(r): int(n) for r, n in re.findall(r'\|\s*(\d+)\s*=>\s*(\d+)', ord_block)}
    res_map = {int(r): int(n) for r, n in re.findall(r'\|\s*(\d+)\s*=>\s*(\d+)', res_block)}

    expected_ranks = set(range(9, 39))
    if set(ord_map) != expected_ranks or set(res_map) != expected_ranks:
        raise SystemExit('Unexpected rank coverage in proof/src/HigherCases.lean')
    for r in range(9, 39):
        frankl = 7 * r - 3
        fk_hm = 28 * r
        if not (ord_map[r] < frankl and res_map[r] < fk_hm):
            raise SystemExit(
                f'Rank {r}: expected ordinaryStart({ord_map[r]}) < {frankl} '
                f'and restrictedStart({res_map[r]}) < {fk_hm}'
            )
    assert comb(31, 8) == 7888725
    assert comb(33, 8) - comb(30, 8) == 8031231
    assert comb(36, 8) - comb(33, 8) + 1 - comb(25, 7) == 15895485
    assert comb(35, 9) == 70607460
    assert comb(37, 9) - comb(34, 9) == 71952364
    assert comb(38, 9) - comb(35, 9) == 92404180
    print(
        'Checked HigherCases.lean tables for ranks 9..38 '
        f'(ordinaryStart[9]={ord_map[9]} < 60, ordinaryStart[38]={ord_map[38]} < 263; '
        f'restrictedStart[9]={res_map[9]} < 252, restrictedStart[38]={res_map[38]} < 1064).'
    )


def check_docs_links() -> None:
    for rel in [
        'README.md',
        'REVIEW.md',
        'VERIFYING.md',
        'THIRD-PARTY-NOTICES.md',
        'paper/README.md',
        'paper/REVIEW.md',
        'proof/README.md',
        'proof/finite/README.md',
    ]:
        doc = ROOT / rel
        for link in re.findall(r'\]\(([^)]+)\)', doc.read_text()):
            if '://' in link or link.startswith('#'):
                continue
            dst = (doc.parent / link.split('#')[0]).resolve()
            if not (dst.is_relative_to(ROOT) and dst.exists()):
                raise SystemExit(f'Broken local link in {rel}: {link}')
    print('Checked all relative links across README and documentation files.')


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--offline', action='store_true', help='skip network checks against Formal Conjectures')
    parser.add_argument('--red-team', action='store_true', help='also run the adversarial red-team falsifier suite')
    parser.add_argument('--recount', action='store_true', help='also run the C++17 integer recount')
    args = parser.parse_args()

    run(PYTHON + ['proof/verify.py', '--check'])
    run(PYTHON + ['proof/tests/test_verifier.py'])
    run(PYTHON + ['scripts/check_paper.py'])
    run(PYTHON + ['paper/check_projection.py'])
    run(PYTHON + ['paper/structural/check.py'])
    check_workflow_matches_plan()
    check_higher_ranks_table()
    check_docs_links()
    if not args.offline:
        run(PYTHON + ['proof/tools/reference.py'])
        run(PYTHON + ['scripts/upstream_challenge.py'])
    if args.red_team:
        run(PYTHON + ['scripts/red_team.py'])
    if args.recount:
        res = subprocess.run(
            PYTHON + ['proof/finite/recount.py'],
            cwd=ROOT,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
        expected = (ROOT / 'proof/finite/results.txt').read_bytes()
        if res.returncode != 0 or res.stdout != expected:
            sys.stderr.buffer.write(res.stdout)
            raise SystemExit('Recount failed or diverged from proof/finite/results.txt')
        print('Independent C++17 recount matched proof/finite/results.txt byte for byte.')
    print('All reviewer checks passed.')


if __name__ == '__main__':
    main()
