# SPDX-License-Identifier: 0BSD
"""Exact checks of WaveLib/Recovery/SensorSpacing.lean that do not use the Lean file."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement as multisets, product
from math import ceil
import random

random.seed(7)


def best_error(dist, sensors, x, rate, eps, k):
    """Half the largest gap at x between two fields that can give the same readings: leave out any
    2k sensors and bound the difference by shortest paths through the others."""
    n = len(dist)
    worst = F(0)
    for size in range(min(2 * k, len(sensors)) + 1):
        for out in combinations(range(len(sensors)), size):
            top = [None] * n
            for i, s in enumerate(sensors):
                if i not in out and (top[s] is None or top[s] > 2 * eps):
                    top[s] = 2 * eps
            for _ in range(n):
                for a, b in product(range(n), repeat=2):
                    if top[a] is not None:
                        v = top[a] + 2 * rate * dist[a][b]
                        if top[b] is None or v < top[b]:
                            top[b] = v
            if top[x] is None:
                return None
            worst = max(worst, top[x] / 2)
    return worst


def formula(dist, sensors, x, rate, eps, k):
    """The (2k+1)-st smallest of eps + rate * distance."""
    r = sorted(eps + rate * dist[x][s] for s in sensors)
    return r[2 * k] if len(r) > 2 * k else None


cases = 0
for _ in range(700):
    n = random.randint(2, 5)
    w = [[F(0) if a == b else F(random.randint(1, 9), random.randint(1, 3)) for b in range(n)]
         for a in range(n)]
    for a, b in product(range(n), repeat=2):
        w[a][b] = w[b][a]
    for m, a, b in product(range(n), repeat=3):
        w[a][b] = min(w[a][b], w[a][m] + w[m][b])
    sensors = [random.randrange(n) for _ in range(random.randint(0, 6))]
    k, rate, eps = random.randint(0, 2), F(random.randint(0, 5), 2), F(random.randint(0, 4), 3)
    for x in range(n):
        assert best_error(w, sensors, x, rate, eps, k) == formula(w, sensors, x, rate, eps, k)
        cases += 1
print("Best error at a point equals the (2k+1)-st smallest bound in", cases, "cases")

# Whole-number fields on a path, every reading on a grid: how far apart can the fields be that fit?
tried = 0
for n, sensors, k in [(4, (0, 0, 1), 1), (4, (0, 1, 3), 1), (5, (1, 1, 2), 1), (5, (0, 2), 0)]:
    V = range(-4, 5)
    fields = [f for f in product(V, repeat=n) if all(abs(f[i] - f[i + 1]) <= 1 for i in range(n - 1))]
    dist = [[F(abs(a - b)) for b in range(n)] for a in range(n)]
    gap = [0] * n
    for y in product(range(-3, 4), repeat=len(sensors)):
        fit = [f for f in fields if sum(abs(v - f[s]) > 1 for v, s in zip(y, sensors)) <= k]
        for x in range(n):
            if fit:
                gap[x] = max(gap[x], max(f[x] for f in fit) - min(f[x] for f in fit))
        tried += 1
    for x in range(n):
        assert gap[x] <= 2 * formula(dist, sensors, x, F(1), F(1), k)
        if 2 * formula(dist, sensors, x, F(1), F(1), k) <= 6:
            assert gap[x] == 2 * formula(dist, sensors, x, F(1), F(1), k), (n, sensors, k, x, gap[x])
print("Fields played out on a grid:", tried, "sets of readings")


def fewest(length, width, m, ring):
    """Fewest arcs of whole width on half-unit positions that cover every point m times. Whole-number
    ends are enough for an optimal layout on the line; the ring is checked in both directions below."""
    cells = length * 2
    arcs = []
    for c in range(cells + (0 if ring else 1)):
        lo = c - width
        cover = {t % cells for t in range(lo, c + width)} if ring else {
            t for t in range(lo, c + width) if 0 <= t < cells}
        arcs.append(cover)
    for n in range(m, 40):
        for pick in multisets(range(len(arcs)), n):
            if ring and pick[0] != 0:
                break
            if all(sum(t in arcs[p] for p in pick) >= m for t in range(cells)):
                return n


lines = rings = 0
for length, width, m in product(range(1, 7), range(1, 7), (1, 2, 3)):
    if m * ceil(F(length, width)) <= 6:
        assert fewest(length, width, m, False) == m * ceil(F(length, width)), (length, width, m)
        lines += 1
    if width <= length and ceil(F(m * length, width)) <= 6:
        got, want = fewest(length, width, m, True), ceil(F(m * length, width))
        assert got >= want
        n = want  # evenly spaced sensors, exact positions
        for num in range(0, 4 * n * length + 1):
            x = F(num, 4 * n)
            near = 0
            for j in range(n):
                d = (x - F(j * length, n)) % length
                near += min(d, length - d) <= F(width, 2)
            assert near >= m, (length, width, m, x)
        rings += 1
print("Fewest sensors by search:", lines, "lines and", rings, "rings")

# One sensor may be wrong, reach 3/8 of the way round each side: six sensors on a line, four on a ring.
assert 3 * ceil(F(4, 3)) == 6 and ceil(3 * F(4, 3)) == 4
print("Line 6, ring 4 at length four thirds of the reach")
