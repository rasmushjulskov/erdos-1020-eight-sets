"""Check the local inequalities and the integer sums from the six raw coefficient lists."""

from itertools import combinations as choose, product
from math import comb, prod
from collections import Counter
from pathlib import Path
from functools import cache
from profiles import (
    profiles8,
    sizes,
    labels,
    P,
    Q,
    X,
    before,
    queries,
    maps,
    lookup,
    prefix,
    leaves,
    readrows,
    envelope,
)
from fractions import Fraction as F
from math import ceil, floor
import json
from itertools import accumulate, permutations

D = 10**11
np = len(profiles8)
wts = [prod(comb(b, x) for b, x in zip(sizes, p)) for p in profiles8]
assert sum(wts) == comb(33, 8) == 13884156
with open("physical.out") as f:
    physical = [tuple(map(int, f.readline().split())) for _ in range(np)]
    assert [row[0] for row in physical] == wts and all(
        len(row) == 9 for row in physical
    )
    z = list(map(int, f.readline().split()))
    assert len(z) == len(queries) and min(z) > 0
    partial = dict(zip(queries, z))
    offsets = {}
    for key in maps:
        offsets[key] = f.tell()
        assert f.readline().strip()
    assert not f.readline()


def sparse(f, key):
    f.seek(offsets[key])
    raw = list(map(int, f.readline().split()))
    assert len(raw) % 2 == 0 and max(raw[::2]) < np and min(raw[::2]) >= 0
    assert sum(raw[1::2]) == (1560780 if key[0] in ("R", "M") else 177100)
    return zip(raw[::2], raw[1::2])


assert profiles8[4809] == (0, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0) and wts[4809] == 1
assert physical[3131][-1] == 18432 and wts[3131] == 24576 and 18432 * 100 > 24576 * 67
assert not any(profiles8[2827][:3]) and not any(profiles8[3131][:3])
# If a set precedes a fixed present witness, no deadline with that witness can pass.
for wt, ep, dp, lp, eq, dq, union, ex, lx in physical:
    assert ep + dp <= wt and eq + dq <= wt
    assert max(lp, dq) + eq <= wt and union + ex <= wt


@cache
def shadow(b, r, d, s):
    A = list(product(choose(range(b), r), choose(range(d), s)))
    B = list(product(choose(range(b), r - 1), choose(range(d), s + 1)))
    N, M = len(A), len(B)
    factors = [
        F(r * (b - r), b)
        if d == 1
        else F(s * (d - s), d)
        if b == 1
        else F(1)
        if b == 4 and r == 2 or d == 4 and s == 2
        else F(b * d - 1, b * d)
    ]
    h = factors[0]
    # Generate both classes of forced sets as unions of principal ideals/filters.
    ct = []
    for up in (True, False):
        family = {0}
        sh = []
        for u, v in A:
            gen = sum(
                1 << j
                for j, (x, y) in enumerate(A)
                if (
                    before(u, x) and before(v, y)
                    if up
                    else before(x, u) and before(y, v)
                )
            )
            family |= {z | gen for z in family}
            sh.append(
                sum(
                    1 << j
                    for j, (x, y) in enumerate(B)
                    if set(x) <= set(u) and set(v) <= set(y)
                )
            )
        ct.append(len(family))
        for z in family:
            msk = 0
            for j, mask in enumerate(sh):
                if z >> j & 1:
                    msk |= mask
            a = z.bit_count()
            assert F(a * (N - a), N * N) <= h * (F(msk.bit_count(), M) - F(a, N))
    assert ct[0] == ct[1]
    return h, ct[0]


shapes = [
    (b, r, d, s)
    for b in (1, 2, 4)
    for d in (1, 2, 4)
    if (b, d) not in ((1, 1), (2, 2))
    for r in ([1] if b == 1 else range(1, b))
    for s in ([0] if d == 1 else range(1, d))
]
assert len(shapes) == 23 and sum(shadow(*shape)[1] for shape in shapes) == 3800
print("23 shadow spaces, 3800 filters and 3800 ideals passed", flush=True)


def passes(b, H, m, sets):
    deadlines = sorted(x for mult, S in zip(m, sets) for x in S for _ in range(mult))
    return all(x + H >= i for i, x in enumerate(deadlines, 1)) and all(
        1 <= x <= b for x in deadlines
    )


def verified(b, H, m, c, draw, expect):
    assert len(draw) > 0 and all(z > 0 for z, _ in draw)
    den = sum(z for z, _ in draw)
    hist = [Counter() for _ in c]
    for z, slots in draw:
        assert len(slots) == len(m) == len(c)
        assert passes(b, H, m, slots)
        for j, s in enumerate(slots):
            assert len(s) == len(set(s)) == c[j]
            hist[j][tuple(sorted(s))] += z
    actual = tuple(F(max(h.values()) * comb(b, k), den) for h, k in zip(hist, c))
    assert all(x <= y for x, y in zip(actual, expect)) and len(expect) == len(c)
    return expect


local = {}
for b, H, m, c, u, d, den, rows in json.loads(Path("data/local.json").read_text()):
    assert sum(z[0] for z in rows) == den
    local[b, H, tuple(m), tuple(c)] = verified(
        b, H, m, c, [(z, s) for z, *s in rows], (F(u, d),) + (1,) * (len(m) - 1)
    )


@cache
def block(b, H, m, c):
    assert H >= 0 and sum(m) == 4 and len(m) == len(c)
    if H >= sum((x - 1) * y for x, y in zip(m, c)):
        starts = list(accumulate((0, *c)))
        sample = [
            (1, [(p * 4)[lo:hi] for lo, hi in zip(starts, starts[1:])])
            for p in permutations(range(1, b + 1))
        ]
        return verified(b, H, m, c, sample, (1,) * len(c))
    if m != (2, 2):
        return local[b, H, m, c]
    assert H == 1 and b == 4 and sum(c) == 2
    if c == (1, 1):
        return verified(
            b, H, m, c, [(1, [(j,), ((j + 1) % 4 + 1,)]) for j in range(1, 5)], (1, 1)
        )
    sample = [
        (1, [s if k else () for k in c]) for s in choose(range(1, 5), 2) if s != (1, 2)
    ]
    return verified(b, H, m, c, sample, tuple(F(6, 5) if k else 1 for k in c))


@cache
def anchored(b, H, m, fixed, c1, c2):
    # Hall for all subsets of the left list, normalized to uniform weights.
    a, bis = [list(choose(range(1, b + 1), c)) for c in (c1, c2)]
    neighbors = [
        sum(
            1 << j
            for j, y in enumerate(bis)
            if passes(b, H, (m, 3 - m, 1), (fixed, x, y))
        )
        for x in a
    ]
    for s in range(1, 1 << len(a)):
        mask = 0
        for j, n in enumerate(neighbors):
            if s >> j & 1:
                mask |= n
        assert mask.bit_count() * len(a) >= s.bit_count() * len(bis)


def variation(op, fields, low, piv, t, add):
    a, i, *moves = fields
    assert len(moves) == 11 and 0 <= i < np and a > 0
    p = profiles8[i]
    groups = []
    for j, z in enumerate(moves):
        if not z:
            continue
        if op == "V":
            assert abs(z) == 1
            u = j
            v = j + z
            while 0 <= v < 11 and p[v] == sizes[v]:
                v += z
        else:
            u, v = divmod(abs(z) - 1, 11)
        assert (
            0 <= u < 11
            and 0 <= v < 11
            and u != v
            and p[u]
            and p[v] < sizes[v]
            and j in [u, v]
        )
        group = (u, v) if op == "W" and z < 0 else (j,)
        groups.extend(group)
        key = (
            *((sizes[u], p[u]) if u in group else (1, 1)),
            *((sizes[v], p[v]) if v in group else (1, 0)),
        )
        assert key in shapes
        h = shadow(*key)[0] * (1 if u < v else -1)
        q = list(p)
        q[u] -= 1
        q[v] += 1
        add(i, -a * h)
        add(lookup[tuple(q)], a * h)
    assert sorted(groups) == [j for j, n in enumerate(p) if 0 < n < sizes[j]]
    b = [0] + [(max if low else min)(x, y) for x, y in zip(prefix[piv], prefix[i])]
    k = lookup[tuple(y - x for x, y in zip(b, b[1:]))]
    add(k, -a if low else a)
    add(i, a * t if low else a * (t - 1))
    return 0 if low else floor(a * t)


def numeric(path, literal, low):
    it = readrows(path)
    assert next(it) == ("ordinary", D, int("11144444442"))
    assert next(it) == ("P", int(literal == "P1"), *P)
    if literal != "P1":
        assert next(it) == ("Q", int(literal == "Q1"), *Q)
    piv = 2827 if literal == "P1" else 3131
    t = F({"P1": 46, "Q1": 49, "Q0": 67}[literal], 100)
    op, side, pivot, num, den, w = next(it)
    assert (
        op == "B"
        and low == side
        and pivot == piv
        and den == 100
        and F(num, den) == t
        and w >= 0
    )
    fixed = {"P1": P, "Q1": Q, "Q0": X if low else ()}[literal]
    regions = []
    for j, (wt, ep, dp, lp, eq, dq, union, ex, lx) in enumerate(physical):
        if literal == "P1":
            lower_count, upper_count = dp, wt - ep
        elif literal == "Q1":
            lower_count, upper_count = max(lp, dq), wt - eq
        else:
            lower_count, upper_count = union, wt - ex if low else wt
        if literal != "P1" and j == 4809:
            upper_count = 0
        assert 0 <= lower_count <= upper_count <= wt
        regions.append((lower_count, upper_count))
    balance = [D * z for z in wts]
    T = 0

    def add(i, t):
        balance[i] -= ceil(t)

    signed = -w if low else w
    T += floor(signed * t)
    add(piv, signed)
    maps_here = Counter()
    rows = Counter()
    for op, *fields in it:
        rows[op] += 1
        a, *tail = fields
        assert a > 0
        if op in ("R", "H", "I", "M", "D"):
            flag, *q = tail
            g = 1 if op in ("R", "M") else 2
            assert len(q) == g * 4 + (6 if op in ("I", "D") else 3)
            assert all(0 <= j < 11 and q.count(j) <= sizes[j] for j in q)
            maps_here[op, *q] += a
            T += a * comb(4 * (8 - g) - 2, 8 - g)
            if flag == -2:
                continue
            assert flag != -3 and g == 2
            cap = envelope(tuple(q[:8]))
            T += 1540 * a
            if flag == -1:
                assert fixed and before(cap, fixed)
            elif flag >= 0:
                assert flag < np
                first = tuple(x for L, k in zip(labels, profiles8[flag]) for x in L[:k])
                assert before(cap, first)
                add(flag, 1540 * a)
            else:
                assert literal == "Q0"
                i = -4 - flag
                assert 0 <= i < np
                count = partial[i, *cap]
                assert 0 < count <= wts[i] - regions[i][0]
                ratio = F(a * 1540, count)
                add(i, ratio * wts[i])
                T += floor(ratio * regions[i][0])
        elif op in ("V", "W"):
            assert (op == "V") == (literal == "P1")
            T += variation(op, fields, low, piv, t, add)
        else:
            assert op == "ordinary"
            i, j, k, last = tail
            if k == -2:
                assert (
                    0 <= i < np
                    and 0 <= j < np
                    and last == -1
                    and before(prefix[j], prefix[i])
                )
                add(i, -a)
                add(j, a)
                continue
            T += a
            H = 0
            if k in (-6, -7):
                assert fixed and 0 <= i < np and 0 <= j < np and last == -1
                m = -k - 5
                for L, x, y in zip(labels, profiles8[i], profiles8[j]):
                    f = tuple(v - L[0] + 1 for v in L if v in fixed)
                    anchored(len(L), H, m, f, x, y)
                    H += len(L) - m * len(f) - (3 - m) * x - y
                assert H == 1
                add(i, a)
                add(j, a)
                continue
            if j == -1:
                assert k == last == -1
                mult = (4,)
            elif k in (-3, -4):
                assert last == -1
                mult = (3, 1) if k == -3 else (2, 2)
            elif last == -1:
                mult = (2, 1, 1)
            else:
                mult = (1, 1, 1, 1)
            slots = tail[: len(mult)]
            assert all(0 <= x < np for x in slots)
            coeff = [a] * len(mult)
            for b, *c in zip(sizes, *(profiles8[x] for x in slots)):
                factors = block(b, H, mult, tuple(c))
                coeff = [x * y for x, y in zip(coeff, factors)]
                H += b - sum(m * x for m, x in zip(mult, c))
            assert H == 1
            for idx, factor in zip(slots, coeff):
                add(idx, factor)
    with open("physical.out") as f:
        for key, w in maps_here.items():
            for j, z in sparse(f, key):
                balance[j] -= z * w
    J = sum(
        floor(F(c * (lower_count if c >= 0 else upper_count), wt))
        for c, (lower_count, upper_count), wt in zip(balance, regions, wts)
    )
    upper = sum(wts) - ceil(F(T + J, D))
    print(
        path,
        "T",
        T,
        "J",
        J,
        "upper",
        upper,
        "gap",
        8031231 - upper,
        "rows",
        sum(rows.values()),
        flush=True,
    )
    assert upper < 8031231
    return upper


assert [numeric(path, *parameters) for path, parameters in leaves.items()] == [
    8019394,
    8021356,
    8029762,
    8028320,
    8018766,
    8030757,
]
print(
    "All six leaves pass. Local block cache",
    block.cache_info(),
    "anchor cache",
    anchored.cache_info(),
)
