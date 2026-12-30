#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Finite, exact regression checks for WaveLib.Seed.SparseRecovery.

Use rational elimination independently of the Lean support induction.
All indices start at zero, including the DC moment with weight 0**0 = 1.
"""

from fractions import Fraction
from itertools import combinations, product
from math import comb


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def rank(columns):
    """Reduce each incoming column against the preceding normalized pivots."""
    basis = []
    for column in columns:
        v = list(map(Fraction, column))
        for pivot, row in basis:
            factor = v[pivot]
            v = [a - factor * b for a, b in zip(v, row)]
        pivot = next((i for i, a in enumerate(v) if a), None)
        if pivot is not None:
            basis.append((pivot, [a / v[pivot] for a in v]))
    return len(basis)


def moments(signal, count):
    return tuple(sum(x * i**k for i, x in enumerate(signal)) for k in range(count))


def check_collision(n, s, count):
    """One fewer reading misses the signed finite difference of order count - 1."""
    weights = [(-1)**i * comb(count - 1, i) for i in range(count)] + [0] * (n - count)
    # Split the null vector into the difference of two admissible signals.
    x = [w if i < s else 0 for i, w in enumerate(weights)]
    y = [-w if i >= s else 0 for i, w in enumerate(weights)]
    case = f"n={n}, s={s}, count={count}"
    require(x != y and all(sum(map(bool, z)) <= s for z in (x, y)), case)
    require(moments(x, count - 1) == moments(y, count - 1), f"missing collision at {case}")
    require(moments(x, count) != moments(y, count), f"collision persisted at {case}")


def check_measurements():
    cases = supports = collisions = 0
    for n in range(10):
        for s in range(n + 2):
            cases += 1
            count = min(n, 2 * s)
            # Every smaller support extends to a support of this size.
            for support in combinations(range(n), count):
                columns = [[i**k for k in range(count)] for i in support]
                require(rank(columns) == count, f"rank loss at n={n}, s={s}, support={support}")
                supports += 1
            if count:
                check_collision(n, s, count)
                collisions += 1

    # Omitting DC makes the origin invisible even with the right reading count.
    shifted = [[i**k for k in (1, 2)] for i in (0, 1)]
    require(rank(shifted) == 1, "failed to detect the missing DC reading")
    require((cases, supports, collisions) == (65, 547, 54), "measurement coverage changed")
    print(f"{cases} dimension/sparsity pairs, {supports} support ranks, {collisions} collisions")


def check_diameter():
    """Use a scalar identity sensor with inverse energy gain one."""
    cases = tight = 0
    opposite_units_fail_at_three = False
    for x, y, observed in product(range(-12, 13), repeat=3):
        budget = max((x - observed)**2, (y - observed)**2)
        separation = (x - y)**2
        require(separation <= 4 * budget, f"diameter failure at {(x, y, observed)}")
        cases += 1
        tight += separation == 4 * budget > 0
        if (x, y, observed) == (1, -1, 0):
            opposite_units_fail_at_three = separation > 3 * budget

    # A common zero observation hides opposite unit inputs. Factor three fails.
    require(opposite_units_fail_at_three, "weaker factor unexpectedly held")
    require((cases, tight) == (15625, 288), "diameter coverage changed")
    print(f"{cases} noisy comparisons, {tight} nonzero equality cases")


if __name__ == "__main__":
    check_measurements()
    check_diameter()
