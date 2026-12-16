"""Small rational calculations for the separate 33-point research note."""

if not __debug__:
    raise SystemExit("Re-run without -O so all assertions are enabled.")
from fractions import Fraction as Q
from math import comb as C, prod


def falling(n, j):
    return prod(range(n - j + 1, n + 1))


def coefficient(m, k, ell, r, j):
    return sum(
        (-1) ** (j - i)
        * C(j, i)
        * Q(
            falling(r, i) * falling(ell - r, j - i),
            falling(k, i) * falling(m - k, j - i),
        )
        for i in range(j + 1)
    )


def spectrum(m, k, ell, weights, v):
    def mode(x, y, j):
        return sum(w * coefficient(m, x, y, r, j) for r, w in weights.items())

    values = [mode(k, ell, j) * mode(ell, k, j) for j in range(1, min(k, ell) + 1)]
    assert min(values) >= 0 and max(values) < v
    print((m, k, ell), "maximum squared multiplier", max(values), "<", v)
    return sum(weights.values()), v


first = spectrum(30, 8, 7, {0: 1, 5: Q(7, 25)}, Q(313, 10000))
second = spectrum(
    30,
    8,
    7,
    {0: 1, 5: Q(177, 1000), 6: Q(554, 1000), 7: -Q(349, 1000)},
    Q(2123, 100000),
)
single = spectrum(31, 7, 8, {0: 1, 6: Q(9, 50)}, Q(344, 10000))
double = spectrum(31, 6, 8, {0: 1, 6: Q(1, 7)}, Q(291, 10000))

B = C(33, 8) - C(30, 8)
S = B - 473
N = C(30, 8)
M = 3 * C(30, 7)
assert (B, S, N, M) == (8031231, 8030758, 5852925, 6107400)
for h, g in enumerate([0, Q(4, 11), Q(2, 3), 1]):
    assert Q(h, 3) <= g and g * g <= Q(h, 3) - 6 * (g - Q(h, 3))
assert C(22, 7) - 473 == 170071
for (t, v), start, end, c, bound in [
    (first, 170071, 1040000, Q(962, 1000), Q(3621, 10000)),
    (second, 1040001, 1090000, Q(959, 1000), Q(3635, 10000)),
]:
    a = Q(end, N)
    b = c * a
    assert Q((start + 473) * N, start * M) <= c
    assert a < Q(19, 100) and b < Q(19, 100)
    assert 6**2 * v * (1 - a) / a > t * t
    # The derivative of sqrt((1-ca)(1-a)) has absolute value at most 1/(1-a).
    assert (t * c * (1 - a)) ** 2 > v * c
    assert 0 < bound - t * b and bound < Q(4, 11)
    assert (bound - t * b) ** 2 > v * c * (1 - b) * (1 - a)
    print("excluded exterior interval", start, end)
assert C(29, 7) < 2 * 1040001
assert (1090001 - 7 * 473 + 7) // 8 == 135837
assert 2 * Q(2, 3) >= 3 * Q(4, 11)
assert 29 * Q(1, 1) + Q(21, 7) == 32

delta = S - C(31, 8)
limit = 1600000
b = Q(limit - delta, C(31, 8))
assert delta == 142033 and b < Q(185, 1000)
total = 0
for (t, v), z, n in [(single, Q(1, 3), 2 * C(31, 7)), (double, Q(9, 25), C(31, 6))]:
    assert z - t * b > 0 and (z - t * b) * (2 * t - z - t * b) > v
    upper = n * v * b * (1 - b) / ((z - t * b) ** 2 + v * b * (1 - b))
    print("pair class bound below", upper.__ceil__())
    total += upper
assert total < limit

base = sum(C(16, k) * C(17, 8 - k) for k in range(4, 9))
early = sum(C(16, k) * C(17, 8 - k) for k in range(5, 9))
forced = sum(C(4 * i, 4) * C(20 - 4 * i, 4) for i in range(1, 5))
excluded = C(15, 3) * (C(17, 4) - C(15, 4))
assert (base, early, forced, excluded) == (8598278, 4266678, 72940, 461825)
assert early + forced <= B <= base - excluded
assert base - B == 567047
for j, count in [(3, 1090000), (4, 135836)]:
    avoid = sum(C(16 - j, k) * C(17, 8 - k) for k in range(4, 9))
    assert avoid - (base - B) > count
    print("surviving sets avoiding", j, "points at least", avoid - (base - B))
core = sum(C(16, k) * C(15, 8 - k) for k in range(4, 9))
assert B - core > limit
print("surviving sets meeting a pair at least", B - core)
assert 2273648 - 100000 == 2173648 > C(29, 7)
q = 135837 - 100000
cost = C(29, 7) - (1090001 - 100000)
assert cost == 570779
for indices, need, shadow, result in [
    ((25, 24, 23), 32131, 648945, 78166),
    ((26, 24), 76406, 792396, 221617),
    ((26, 25, 24), 161414, 877404, 306625),
    ((27, 23), 297781, 988977, 418198),
    ((27, 25), 349140, 1065130, 494351),
]:
    assert all(x > y for x, y in zip(indices, indices[1:]))
    assert q >= need == sum(C(x, 21 - i) for i, x in enumerate(indices))
    assert shadow == sum(C(x, 7 - i) for i, x in enumerate(indices))
    q = shadow - cost
    assert q == result
assert q > C(29, 6) == 475020
print("shadow lower bound", q, "exceeds reflection bound", C(29, 6))
print("All arithmetic checks passed. No certificate data used.")
