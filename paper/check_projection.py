#!/usr/bin/env python3
"""Reproduce the two-group example in Section 7 using only the standard library."""
from collections import Counter
import gzip
from itertools import combinations, permutations, product
from math import comb, prod
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "proof/src"
BLOCKS = [(1,), (2,), (3,)] + [tuple(range(i, min(i + 4, 34))) for i in range(4, 34, 4)]
POINTS = set(range(1, 34))
BLOCK = {x: j for j, b in enumerate(BLOCKS) for x in b}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def profiles(rank, blocks):
    if not blocks:
        if rank == 0:
            yield ()
        return
    for i in range(min(rank, len(blocks[0])) + 1):
        for rest in profiles(rank - i, blocks[1:]):
            yield (i, *rest)


def profile(points):
    counts = [0] * len(BLOCKS)
    for x in points:
        counts[BLOCK[x]] += 1
    return tuple(counts)


def lift(a, groups, marks):
    out, deadlines = set(a), []
    for group, triggers in zip(groups, marks):
        early = [c for c, d in zip(group[:3], triggers) if d in a]
        out.update(early or group[-1:])
        deadlines.extend([BLOCKS[BLOCK[group[3]]][0]] * (len(early) - 1))
    for cutoff in sorted(deadlines):
        out.remove(max(x for x in out if x < cutoff))
    check(len(out) == 8, "wrong lift size")
    return tuple(sorted(out))


def main():
    with gzip.open(ROOT / "proof/finite/data/Q1-low.gz", "rt") as src:
        line, row = next((i, s) for i, s in enumerate(src, 1) if s.startswith("D "))
    a, flag, *slots = map(int, row.split()[1:])
    check((line, a, flag) == (185, 20486525025, 1320), "row identification")
    free = [list(b) for b in BLOCKS]
    roles = tuple(free[b].pop() for b in slots)
    groups, marks = (roles[:4], roles[4:8]), (roles[8:11], roles[11:])
    check(groups == ((1, 2, 3, 7), (6, 5, 4, 15)), "reserved groups")
    check(marks == ((19, 31, 14), (30, 29, 28)), "marks")
    keys = list(profiles(8, BLOCKS))
    index = {p: i for i, p in enumerate(keys)}
    check(len(keys) == len(index) == 18729, "profile count")

    # The only variable reserve roles are a permutation of 4..7 and one of 12..15.
    bounds = []
    for perm, last in product(permutations(BLOCKS[3]), BLOCKS[5]):
        w = sorted(POINTS.difference((1, 2, 3, *perm, last)))
        bounds.append(sorted([*w[3:9], perm[0], last]))
    cap = tuple(map(max, zip(*bounds)))
    first = tuple(x for b, k in zip(BLOCKS, keys[flag]) for x in b[:k])
    check(cap == (7, 11, 12, 13, 14, 15, 16, 17), "envelope")
    check(first == (8, 12, 13, 14, 15, 16, 17, 18), "earliest set")
    check(all(x <= y for x, y in zip(cap, first)), "premium condition")

    sample = (8, 10, 19, 29, 30, 31)
    target = (1, 5, 6, 8, 19, 29, 30, 31)
    check(lift(sample, groups, marks) == target, "worked lift")
    p = profile(target)
    check(p == (1, 0, 0, 2, 1, 0, 1, 0, 0, 3, 0) and index[p] == 14445, "profile")
    check(prod(comb(len(b), k) for b, k in zip(BLOCKS, p)) == 384, "weight")
    hist, hits = Counter(), set()
    for subset in combinations(sorted(POINTS.difference(roles[:8])), 6):
        result = lift(subset, groups, marks)
        i = index[profile(result)]
        hist[i] += 1
        if i == index[p]:
            hits.add(subset)
    expected = {(*x, 19, *y, 31) for x in combinations(BLOCKS[4], 2)
                for y in combinations((28, 29, 30), 2)}
    check(hits == expected and len(hits) == 18, "hand count")
    check(sum(hist.values()) == comb(25, 6) and len(hist) == 2035, "histogram size")
    check(hist[flag] == 0, "unexpected unadjusted coefficient at 1320")

    # Read the Lean literals independently of the numerical recount.
    costs = (SRC / "CostsQ1Low.lean").read_text()
    entries = [int(x) for xs in re.findall(r"List Entry := \[([0-9,]+)\]", costs)
               for x in xs.split(",")]
    check(len(entries) == 320, "projection list")
    entry, = (v for v in entries if v // 2097152 == a)
    recipe, quote = entry % 1024, entry // 1024 % 2048 - 86  # Ledger.decode
    check((recipe, quote) == (78, 1435), "entry decoding")
    page = (SRC / f"Price{quote // 64:02}.lean").read_text()
    record = re.findall(r"⟨([^⟩]+)⟩", page)[quote % 64].split(",")
    check(record[2:] == ["16", "16", "0", "false"], "full-profile charge")
    check(tuple(1 + (int(record[0]) >> (6*i)) % 64 for i in range(8)) == cap, "Lean cap")
    check(tuple(int(record[1]) >> (3*i) & 7 for i in reversed(range(11))) == keys[flag],
          "Lean charge profile")
    words = (SRC / f"Words{recipe // 32:02}.lean").read_text()
    digits = re.findall(r'digits64% "([0-9 ]+)"', words)[recipe % 32].split()
    check(list(map(int, digits)) == [x for item in sorted(hist.items()) for x in item],
          "histogram differs from Lean")
    premium = (comb(25, 6) - comb(22, 6)) - comb(23, 6)
    rhs = comb(25, 6) - comb(23, 6)
    check((premium, rhs) == (1540, 76153), "lower-rank arithmetic")
    check((a*rhs, a*hist[index[p]], a*premium) ==
          (1560110340228825, 368757450450, 31549248538500), "signed contributions")
    print("Q1 low, line 185. All 177,100 lifts match Lean map 78 in 2,035 nonzero bins.")
    print("Checked the 18 inputs, 96 reserve allocations, quote 1435 and weighted terms.")


if __name__ == "__main__":
    main()
