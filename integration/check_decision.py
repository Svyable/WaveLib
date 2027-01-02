#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Exact control for WaveLib/Recovery/Decision.lean (standard library only).

The first part takes random finite problems: a few states, each with a gain and a set of readings it
can give. For every reading it finds the best share without the theorem, from the corners of the
worst-case regret as a function of the share, and compares the result with the formula over pairs of
states. The second part takes symmetric problems with one reading, where the least regret must be
half the best measurement error, and plays the clipped rule against states and errors on a grid.
Random cases are a test, not a proof.
"""
from fractions import Fraction as F
import random


class OutOfDomain(ValueError):
    pass


def regret(gain, share):
    if not all(isinstance(x, (int, F)) and not isinstance(x, bool) for x in (gain, share)):
        raise OutOfDomain("gains and shares must be exact numbers")
    if not 0 <= share <= 1:
        raise OutOfDomain("a share lies between 0 and 1")
    return max(gain, 0) - share * gain


def worst(gains, share):
    return max(regret(g, share) for g in gains)


def corners(gains):
    """All shares at which the largest of the regrets can change slope."""
    lines = [(max(g, 0), -g) for g in gains]
    found = {F(0), F(1)}
    for a, b in lines:
        for c, d in lines:
            if b != d and 0 <= F(c - a) / (b - d) <= 1:
                found.add(F(c - a) / (b - d))
    return found


def by_search(gains, gives):
    """Least worst regret with and without splitting, reading by reading."""
    split = whole = F(0)
    for y in range(len(gives[0])):
        seen = [g for g, row in zip(gains, gives) if row[y]]
        if seen:
            split = max(split, min(worst(seen, p) for p in corners(seen)))
            whole = max(whole, min(worst(seen, F(0)), worst(seen, F(1))))
    return split, whole


def by_pairs(gains, gives):
    """The formulas of `exists_share_iff` and `exists_whole_iff`."""
    split = whole = F(0)
    for a, row in zip(gains, gives):
        for b, other in zip(gains, gives):
            if a > 0 > b and any(p and q for p, q in zip(row, other)):
                split = max(split, a * -b / (a - b))
                whole = max(whole, min(a, -b))
    return split, whole


def clipped(measured, error):
    if error <= 0:
        raise OutOfDomain("the measurement error must be positive")
    return max(F(0), min(F(1), (measured + error) / (2 * error)))


def main():
    rng = random.Random(5)
    splits = 0
    for _ in range(4000):
        states, readings = rng.randint(1, 5), rng.randint(1, 4)
        gains = [F(rng.randint(-6, 6), rng.randint(1, 3)) for _ in range(states)]
        gives = [[rng.random() < .6 for _ in range(readings)] for _ in range(states)]
        assert by_search(gains, gives) == by_pairs(gains, gives), (gains, gives)
        splits += by_pairs(gains, gives)[0] > 0
    print("Random problems: 4000, of which a mistake is possible in", splits)

    # One gain within [-top, top] read with an error of at most `noise`. The best measurement is off
    # by r = min(top, noise), a split loses r / 2 and a rule for the whole loses r.
    for top, noise in ((3, 1), (1, 3), (2, 2), (5, 2)):
        grid = [F(k, 4) for k in range(-4 * top, 4 * top + 1)]
        shifts = [F(k, 4) for k in range(-4 * noise, 4 * noise + 1)]
        outputs = sorted({g + e for g in grid for e in shifts})
        gives = [[abs(y - g) <= noise for y in outputs] for g in grid]
        r = F(min(top, noise))
        assert by_pairs(grid, gives) == (r / 2, r)
        rule = {y: clipped(y if noise <= top else F(0), r) for y in outputs}
        lost = max(regret(g, rule[g + e]) for g in grid for e in shifts)
        assert lost == r / 2, (top, noise, lost)
    print("Symmetric problems: half the measurement error with a split, all of it without")

    # `symmetry_needed`: gains 3 and -1 that no reading tells apart.
    assert by_search([F(3), F(-1)], [[True], [True]]) == (F(3, 4), F(1))
    print("Lopsided pair 3 and -1: measured within 2, a split loses 3/4, a rule for the whole 1")

    for call in (lambda: regret(1, 2), lambda: regret(1.0, 1), lambda: regret(1, True),
                 lambda: clipped(F(1), 0)):
        try:
            call()
        except OutOfDomain:
            continue
        raise AssertionError("input outside the hypotheses was accepted")
    print("Input outside the hypotheses is refused")


if __name__ == "__main__":
    main()
