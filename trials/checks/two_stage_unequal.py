#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Exact-fraction controls for CancerLib.Trials, written separately from the Lean proofs.

Every number is a `Fraction`. No patient data and no clinical conclusion.
"""
import random
from fractions import Fraction as F
from math import comb


def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def pmf(chances):
    """Distribution of the number of successes of independent trials."""
    row = [F(1)]
    for p in chances:
        row = [(row[k] * (1 - p) if k < len(row) else 0) + (row[k - 1] * p if k else 0)
               for k in range(len(row) + 1)]
    return row


def expected(first, second, score):
    return sum(x * y * score(i, j) for i, x in enumerate(first) for j, y in enumerate(second))


def active(r1, r):
    return lambda i, j: 1 if i > r1 and i + j > r else 0


def candidates(n, total):
    """Sure failures, sure successes and one common chance, with the given sum."""
    for ones in range(n + 1):
        for m in range(n - ones + 1):
            if ones <= total <= ones + m:
                middle = [(total - ones) / m] * m if m else []
                yield [F(1)] * ones + middle + [F(0)] * (n - ones - m)


def rows(n, total):
    return [pmf(c) for c in candidates(n, total)]


# 1. Equal chances are the worst case when each stage has the planned average.
for r1, n1, r, n, p in [(0, 9, 2, 17, F(1, 20)), (1, 10, 5, 29, F(1, 10))]:
    score = active(r1, r)
    equal = expected(pmf([p] * n1), pmf([p] * (n - n1)), score)
    second = rows(n - n1, (n - n1) * p)
    worst = max(expected(a, b, score) for a in rows(n1, n1 * p) for b in second)
    need(worst == equal < F(1, 20), (r1, n1, r, n))
    print(f"{r1}/{n1} {r}/{n} at {p}: worst case {float(worst):.6f} equals equal chances")

score = active(3, 12)
p = F(1, 5)
equal = expected(pmf([p] * 13), pmf([p] * 30), score)
need(equal < F(1, 20), "3/13 12/43 level")

# 2. Only the overall average is right.
drift = expected(pmf([F(3, 10)] * 13), pmf([F(47, 300)] * 30), score)
need(13 * F(3, 10) + 30 * F(47, 300) == 43 * p, "overall average")
need(F(67, 1000) < drift < F(68, 1000), "drift")
print(f"3/13 12/43 at 1/5: equal {float(equal):.6f}, drift between stages {float(drift):.6f}")

# 3. A random stage one group: the level only depends on the total number of responses.
def over_groups(k):
    return F(sum(comb(k, j) * comb(43 - k, 13 - j) * score(j, k - j)
                 for j in range(max(0, k - 30), min(13, k) + 1)), comb(43, 13))


table = [over_groups(k) for k in range(44)]
worst = max(sum(x * t for x, t in zip(row, table)) for row in rows(43, 43 * p))
need(worst == equal, "random order")
drift_chances = pmf([F(3, 10)] * 13 + [F(47, 300)] * 30)
need(sum(x * t for x, t in zip(drift_chances, table)) <= equal, "random order, drift chances")
print("random order: worst case over all 43 chances equals equal chances")

# 4. The reduction itself, for arbitrary scores.
rng = random.Random(1)


def split(total, n):
    while True:
        x = [F(rng.randint(0, 20), 20) for _ in range(n - 1)]
        last = total - sum(x)
        if 0 <= last <= 1:
            return x + [last]


cases = 0
for _ in range(300):
    n1, n2 = rng.randint(1, 4), rng.randint(1, 4)
    g = [[F(rng.randint(-5, 5)) for _ in range(n2 + 1)] for _ in range(n1 + 1)]
    value = lambda i, j: g[i][j]
    s1, s2 = F(rng.randint(0, 20 * n1), 20), F(rng.randint(0, 20 * n2), 20)
    bound = max(expected(a, b, value) for a in rows(n1, s1) for b in rows(n2, s2))
    for _ in range(10):
        cases += 1
        need(expected(pmf(split(s1, n1)), pmf(split(s2, n2)), value) <= bound, "reduction")
print(f"reduction to equal chances inside (0, 1): {cases} random cases")

# 5. Equal chances are not always the worst case, so the finite check is needed.
need(max(expected(a, [F(1)], lambda i, j: i == 1) for a in rows(2, F(1)))
     > expected(pmf([F(1, 2)] * 2), [F(1)], lambda i, j: i == 1), "falsifier")
print("exactly one success in two trials with sum 1: unequal chances do better")
