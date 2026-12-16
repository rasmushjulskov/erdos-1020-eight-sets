"""Index the profiles and prepare the instructions for direct enumeration."""

from itertools import accumulate, permutations
from math import prod
from functools import cache
from pathlib import Path
import gzip

if not __debug__:
    raise RuntimeError("Enable assertions")
sizes = (1, 1, 1, 4, 4, 4, 4, 4, 4, 4, 2)
labels = tuple(
    tuple(range(1 + sum(sizes[:j]), 1 + sum(sizes[: j + 1]))) for j in range(11)
)
P = (7, 11, 12, 16, 20, 21, 23, 27)
Q = (7, 9, 10, 13, 16, 19, 23, 30)
X = (5, 8, 9, 12, 16, 20, 24, 28)


def profiles(sizes, rank):
    if not sizes:
        if not rank:
            yield ()
        return
    for t in range(max(0, rank - sum(sizes[1:])), min(sizes[0], rank) + 1):
        for tail in profiles(sizes[1:], rank - t):
            yield (t, *tail)


profiles8 = list(profiles(sizes, 8))
assert len(profiles8) == 18729
lookup = {p: i for i, p in enumerate(profiles8)}
prefix = [tuple(accumulate(p)) for p in profiles8]
leaves = {
    Path("data") / (lit + "-" + name + ".gz"): (lit, low)
    for lit in ["P1", "Q0", "Q1"]
    for low, name in enumerate(["high", "low"])
}


def before(a, b):
    return len(a) == len(b) and all(x <= y for x, y in zip(a, b))


@cache
def envelope(reserved):
    assert len(reserved) == 8
    # Compute the pointwise maximum of every allocation of local labels to
    # the reserved positions. Each block has at most 24 injective assignments.
    ans = []
    base = 0
    for j, L in enumerate(labels):
        slots = [h for h, b in enumerate(reserved) if b == j]
        end = base + len(L) - len(slots)

        def local():
            for perm in permutations(L, len(slots)):
                rem = sorted(set(L) - set(perm))
                out = [v for h, v in zip(slots, perm) if h % 4 == 3]
                out.extend(x for h, x in enumerate(rem, base) if 3 <= h < 9)
                yield sorted(out)

        ans.extend(map(max, zip(*local())))
        base = end
    assert len(ans) == 8 and base == 25
    return tuple(ans)


def readrows(path):
    with gzip.open(path, "rt") as f:
        for line in f:
            op, *rest = line.split()
            yield (
                (op, *map(int, rest))
                if op.isalpha()
                else ("ordinary", int(op), *map(int, rest))
            )


maps = set()
queries = set()
for path in leaves:
    for op, *tail in readrows(path):
        if op not in ("R", "H", "I", "M", "D"):
            continue
        w, flag, *q = tail
        maps.add((op, *q))
        if flag <= -4:
            queries.add((-flag - 4, *envelope(tuple(q[:8]))))
maps = sorted(maps)
queries = sorted(queries)
if __name__ == "__main__":
    with open("physical.in", "w") as f:
        for p in profiles8:
            print(
                sum(x * prod(1 + s for s in sizes[:j]) for j, x in enumerate(p)), file=f
            )
        for rows in [queries, maps]:
            print(len(rows), file=f)
            for row in rows:
                print(*row, file=f)
