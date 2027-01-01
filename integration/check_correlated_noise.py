#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Exact control for integration/CorrelatedNoise.lean (standard library only).

`best_taps(r)` takes the noise autocorrelation at lags 0, 1, ..., K-1 sample periods and returns the
unit-gain FIR taps of least noise power as fractions. It refuses inputs outside the theorem's
hypotheses and names the one that fails. Independent of the Lean proof: it solves the linear system
and compares with perturbed taps. Samples of convex decreasing sequences are a test, not a proof.
"""
from fractions import Fraction as F
import random


class OutOfDomain(ValueError):
    pass


def check_domain(r):
    if not r:
        raise OutOfDomain("no lags given")
    if not all(isinstance(v, (int, F)) and not isinstance(v, bool) for v in r):
        raise OutOfDomain("lags must be exact integers or fractions")
    if any(b > a for a, b in zip(r, r[1:])):
        raise OutOfDomain("autocorrelation increases with lag")
    if any(a - 2 * b + c < 0 for a, b, c in zip(r, r[1:], r[2:])):
        raise OutOfDomain("autocorrelation is not convex in lag")
    if len(r) > 1 and r[0] == r[1]:
        raise OutOfDomain("autocorrelation is constant: every unit-gain average is equally good")


def solve_unit_gain(r):
    """Taps with equal potentials and unit sum, by exact elimination; no domain check."""
    k = len(r)
    m = [[F(r[abs(i - j)]) for j in range(k)] + [F(-1), F(0)] for i in range(k)]
    m.append([F(1)] * k + [F(0), F(1)])
    for c in range(k + 1):
        p = next((i for i in range(c, k + 1) if m[i][c]), None)
        if p is None:
            raise OutOfDomain("no unique solution")
        m[c], m[p] = m[p], m[c]
        m[c] = [v / m[c][c] for v in m[c]]
        for i in range(k + 1):
            if i != c and m[i][c]:
                m[i] = [a - m[i][c] * b for a, b in zip(m[i], m[c])]
    return [row[-1] for row in m[:k]]


def best_taps(r):
    check_domain(r)
    return solve_unit_gain(r)


def power(r, h):
    return sum(a * b * r[abs(i - j)] for i, a in enumerate(h) for j, b in enumerate(h))


def refused(r, reason):
    try:
        best_taps(r)
    except OutOfDomain as e:
        assert reason in str(e), (r, e)
        return
    raise AssertionError(("accepted", r))


def main():
    rng = random.Random(20270101)
    zero = 0
    for _ in range(600):
        k = rng.randint(2, 8)
        # Nonnegative combination of tents, so convex and nonincreasing at integer lags.
        tents = [(rng.randint(1, k + 2), F(rng.randint(1, 9), rng.randint(1, 5)))
                 for _ in range(rng.randint(1, 4))]
        shift = rng.randint(-5, 5)
        r = [shift + sum(w * max(c - d, 0) for c, w in tents) for d in range(k)]
        h = best_taps(r)
        assert sum(h) == 1 and min(h) >= 0, (r, h)
        zero += min(h) == 0
        for _ in range(4):
            z = [F(rng.randint(-3, 3)) for _ in range(k - 1)]
            z.append(-sum(z))
            if any(z):
                assert power(r, [a + b for a, b in zip(h, z)]) > power(r, h)
    assert zero > 0  # a nonstrict kernel can leave a tap at zero, so "positive" would be false
    assert solve_unit_gain([3, 2, 0]) == [1, -1, 1]  # three_taps_iff
    assert power([3, 2, 0], [1, -1, 1]) == 1 < power([3, 2, 0], [F(1, 3)] * 3)
    refused([3, 2, 0], "not convex")
    refused([2, 1, 3], "increases")
    refused([1, 1, 1], "constant")
    refused([], "no lags")
    refused([1.0, 0.5], "exact")
    print("600 convex autocorrelations:", zero, "with a zero tap, none negative; refusals ok")


if __name__ == "__main__":
    main()
