#!/usr/bin/env python3
"""Compare the paper's pivotal numbers with the finite certificate and integer recount."""
from itertools import combinations_with_replacement
from math import comb, prod
import gzip
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
FINITE = ROOT / 'proof/finite'


def check(ok, label):
    if not ok:
        raise ValueError(f'Paper check failed at {label}')


def numbers(text):
    return tuple(int(s.strip()) for s in text.split(','))


def check_induction(text):
    """Recompute every allowance in the paper from the three counting rules."""
    rows = {int(r): [int(x) for x in values.split(',')]
            for r, n, values in re.findall(r'\[([4-8])\],\s*\[(\d+)\],\s*\[([\d ,]+)\]', text)
            if int(n) == max(20, 4 * int(r) + 1)}
    check({r: len(values) for r, values in rows.items()} == {4: 1, 5: 11, 6: 8, 7: 7, 8: 7},
          'induction table shape')

    def penalty(n, r):
        return comb(n - r - 3, r - 1) + comb(n - r - 4, r - 2)

    base = {4: comb(13, 3) - 1, 5: 0, 6: 1540, 7: 0, 8: 474}
    special_m = sum(comb(7, i) * comb(23, 7 - i) for i in [5, 6, 7])
    sizes = [3 * comb(6, i) * comb(20, 5 - i) for i in [0, 1, 2]]
    check(sizes == [46512, 87210, 51300] and special_m == 5475, 'exceptional classes')
    special_c = sizes[0] + (sizes[1] - sizes[0]) // 3
    check(special_c == 60078, 'exceptional deficit')
    for r in range(4, 9):
        start = max(4 * r + 1, 20)
        check(penalty(start, r) - rows[r][0] == base[r], f'initial value for rank {r}')
        for index, proposed in enumerate(rows[r][1:]):
            n, d = start + index, rows[r][index]
            previous = rows[r - 1]
            b = previous[min(n - max(4 * (r - 1) + 1, 20), len(previous) - 1)]
            size = r - 2
            if (n, r) == (33, 7):
                m, c = special_m, special_c
            elif (r == 7 and n in (31, 32)) or (r == 8 and 33 <= n <= 36):
                t = n - r - 5
                m = (r - 2) * comb(n - r, 3)
                c = min(3 * comb(t, size), comb(t, size) + 6 * comb(t, size - 1))
            else:
                t = n - r - 4
                m = n
                c = min(2 * comb(t, size), comb(t, size) + 3 * comb(t, size - 1))
            delta = penalty(n + 1, r) - penalty(n, r)
            value = max(m + 1, delta + d + b - penalty(n, r - 1), delta + d + 1 - c)
            check(proposed == value, f'allowance for rank {r} at {n + 1}')
    gaps = [penalty(n, 8) - rows[8][n-33] for n in range(33, 40)]
    check(gaps[:3] == [474, 112101, 274870], 'small-population deficits')
    check(all(gaps[n-33] >= comb(n-11, 7) for n in range(36, 40)), 'two-exterior bound')
    print('Recomputed all 34 induction entries across ranks 4 to 8, including the exceptional step.')


def check_paper(text):
    width = (1, 1, 1, 4, 4, 4, 4, 4, 4, 4, 2)
    # Generate multisets of eight block labels, independently of profiles.py.
    profiles = []
    for labels in combinations_with_replacement(range(len(width)), 8):
        p = tuple(labels.count(i) for i in range(len(width)))
        if all(count <= w for count, w in zip(p, width)):
            profiles.append(p)
    profiles.sort()
    check(len(profiles) == 18729, 'number of profiles')
    weights = [prod(comb(w, count) for w, count in zip(width, p)) for p in profiles]
    check(sum(weights) == comb(33, 8), 'profile partition')
    for i in [2827, 3131]:
        rows = re.findall(rf'p_{i}\s*=\s*\(([\d, ]+)\)', text)
        check(len(rows) == 1 and numbers(rows[0]) == profiles[i], f'profile {i}')
        check(weights[i] == 24576, f'weight of profile {i}')
    check(profiles[4809] == (0, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0), 'first exterior')
    records = re.findall(r'data/(P1|Q1|Q0)-(low|high)\.gz T (\d+) J (-?\d+) upper (\d+) gap (\d+) rows (\d+)',
                         (FINITE / 'results.txt').read_text())
    check(len(records) == 6 and len({r[:2] for r in records}) == 6, 'six branches')
    total, maximum = comb(33, 8), comb(33, 8) - comb(30, 8)
    upper = {}
    for branch, side, t, j, cap, gap, count in records:
        with gzip.open(FINITE / 'data' / f'{branch}-{side}.gz', 'rt') as stream:
            scale, layout = stream.readline().split()
            check(tuple(map(int, layout)) == width, 'block sizes')
            for pivot in ('P',) if branch == 'P1' else ('P', 'Q'):
                name, present, *edge = stream.readline().split()
                check(name == pivot and int(present) == int(branch == pivot + '1'), branch)
                pattern = pivot + r'\s*=\s*\\\{([\d, ]+)\\\}'
                check(any(numbers(row) == tuple(map(int, edge)) for row in re.findall(pattern, text)),
                      'pivot ' + pivot)
            code, flag, i, pct, denom, _ = stream.readline().split()
        check(code == 'B' and int(flag) == int(side == 'low') and denom == '100', branch)
        # Subtract the ceiling of the missing-set bound, with exact integer division.
        value = total - ((int(t) + int(j) + int(scale) - 1) // int(scale))
        check(value == int(cap) == maximum - int(gap), f'{branch} {side} rounding')
        upper[branch, side] = value
        lines = [line for line in text.splitlines() if '(' + branch + ')' in line and '%' in line]
        check(len(lines) == 1, branch + ' table row')
        cells = re.findall(r'\[\*?([0-9,]+)%?\*?\]', lines[0])
        cells = [int(x.replace(',', '')) for x in cells]
        check(len(cells) == 4 and cells[:2] == [int(i), int(pct)], branch + ' cutoff')
        check(cells[2 if side == 'low' else 3] == value, f'{branch} {side} table value')
        signed = [line for line in text.splitlines() if f'[{branch} {side}]' in line
                  and len(re.findall(r'\[\*?([0-9,]+)\*?\]', line)) == 4]
        check(len(signed) == 1, f'{branch} {side} signed row')
        signed_cells = [int(x.replace(',', '')) for x in re.findall(r'\[\*?([0-9,]+)\*?\]', signed[0])]
        check(signed_cells == [int(count), int(t) + int(j), total - value, int(gap)],
              f'{branch} {side} rows, signed total, missing sets and deficit')
    check(sum(int(row[-1]) for row in records) == 512826, 'total number of rows')
    # The upper estimate for d(33) comes from all eight-sets on 31 points.
    # For 34 and 35 the exhibited uncovered family gives the upper estimate.
    window = [line for line in text.splitlines() if '[Upper bound on $d(n)$]' in line]
    check(len(window) == 1, 'restricted interval table')
    top = [int(x.replace(',', '')) for x in re.findall(r'\[([0-9,]+)\]', window[0])]
    check(top == [maximum - comb(31, 8), comb(23, 7) - 1, comb(24, 7) - 1], 'upper bounds on d')
    best = max(upper.values())
    check(maximum - best == 474, 'guaranteed gap')
    for key, value in {'total': total, 'cl': comb(31, 8), 'max33': maximum,
                       'cap33': best, 'next33': best + 1}.items():
        row = re.search(rf'^#let {key} = \$([^$]+)\$', text, re.M)
        check(row and int(re.sub(r'\D', '', row[1])) == value, key)
    check_induction(text)
    print('Checked 18,729 profiles, pivots, cutoffs, signed totals, all six bounds, the 474 gap and the three constructions.')


if __name__ == '__main__':
    check_paper((ROOT / 'paper/main.typ').read_text())
