#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Exact control for integration/SmoothNoise.lean (standard library only).

`best_weights(corr, times, var)` returns, as fractions, the unit-gain weights of least mean squared
error for readings at `times` with noise correlation `corr` and independent error variance `var`.
The Lean theorem says that for a smooth correlation some times make a weight negative, whatever
`var` is, and that evenly spaced times over a fixed window do so once their number exceeds a
multiple of 1 + `var`. Here both are exhibited for 1 / (1 + s^2) at four variances, by exact
elimination and independently of the Lean proof. Four variances are a test, not a proof. Inputs
outside the domain are refused with the reason.
"""
from fractions import Fraction as F
import random


class OutOfDomain(ValueError):
    pass


def smooth(s):
    """1 / (1 + s^2): strictly positive definite, decreasing, slope zero at lag zero."""
    return 1 / (1 + F(s) ** 2)


def kinked(s):
    """1 / (1 + s): convex, so its slope at lag zero is negative."""
    return 1 / (1 + F(s))


def best_weights(corr, times, var):
    if not times:
        raise OutOfDomain("no reading times")
    if not all(isinstance(v, (int, F)) and not isinstance(v, bool) for v in [*times, var]):
        raise OutOfDomain("times and variance must be exact integers or fractions")
    if var < 0:
        raise OutOfDomain("variance is negative")
    if any(b <= a for a, b in zip(times, times[1:])):
        raise OutOfDomain("times are not strictly increasing")
    k = len(times)
    m = [[corr(abs(s - t)) + (var if i == j else 0) for j, t in enumerate(times)] + [F(1)]
         for i, s in enumerate(times)]
    for c in range(k):  # positive definite matrix, so every pivot is positive
        if m[c][c] <= 0:
            raise OutOfDomain("covariance is not positive definite")
        for i in range(c + 1, k):
            q = m[i][c] / m[c][c]
            if q:
                m[i] = [a - q * b if j >= c else a for j, (a, b) in enumerate(zip(m[i], m[c]))]
    x = [F(0)] * k
    for i in reversed(range(k)):
        x[i] = (m[i][k] - sum(m[i][j] * x[j] for j in range(i + 1, k))) / m[i][i]
    total = sum(x)
    return [v / total for v in x]


def mean_sq(corr, times, var, h):
    return (sum(a * b * corr(abs(s - t)) for a, s in zip(h, times) for b, t in zip(h, times))
            + var * sum(a * a for a in h))


def clusters(centres, m, gap):
    return [c + i * gap for c in centres for i in range(m)]


def refused(reason, *args):
    try:
        best_weights(*args)
    except OutOfDomain as e:
        assert reason in str(e), (args, e)
        return
    raise AssertionError(("accepted", args))


def main():
    rng = random.Random(20270102)
    gap = F(1, 10000)
    # More independent error needs more readings near each of the three times.
    for var, near, m in ((F(0), F(1, 10), 1), (F(1, 8), F(3, 10), 2), (F(1, 4), F(3, 10), 3),
                         (F(1, 2), F(3, 10), 6)):
        times = clusters((F(0), near, F(1)), m, gap)
        h = best_weights(smooth, times, var)
        assert sum(h) == 1 and min(h) < 0 and sum(map(abs, h)) > 1, (var, h)
        best = mean_sq(smooth, times, var, h)
        for _ in range(4):
            z = [F(rng.randint(-3, 3), 50) for _ in range(len(h) - 1)]
            z.append(-sum(z))
            if any(z):
                assert mean_sq(smooth, times, var, [a + b for a, b in zip(h, z)]) > best
        # A convex correlation at the same times never subtracts a reading.
        assert min(best_weights(kinked, times, var)) >= 0
        # With one reading per time, enough independent error does remove the subtraction.
        if var:
            assert min(best_weights(smooth, [F(0), near, F(1)], var)) >= 0
        print(f"variance {var}: {len(h)} readings, least weight {float(min(h)):.5f}")
    # Evenly spaced times k / N: the first N with a negative weight roughly doubles with the variance.
    for var, first in ((F(1, 8), 4), (F(1, 4), 8), (F(1, 2), 14), (F(1), 30)):
        grid = [[F(k, N) for k in range(N + 1)] for N in (first - 1, first)]
        assert min(best_weights(smooth, grid[0], var)) >= 0 > min(best_weights(smooth, grid[1], var))
        assert min(best_weights(kinked, grid[1], var)) >= 0
        print(f"variance {var}: N = {first} evenly spaced steps subtract, N = {first - 1} do not")
    refused("no reading", smooth, [], F(1))
    refused("exact", smooth, [0.0, 1.0], F(1))
    refused("negative", smooth, [F(0), F(1)], F(-1))
    refused("increasing", smooth, [F(0), F(0)], F(1))
    refused("positive definite", lambda s: F(1), [F(0), F(1)], F(0))
    print("convex correlation: no negative weight; refusals ok")


if __name__ == "__main__":
    main()
