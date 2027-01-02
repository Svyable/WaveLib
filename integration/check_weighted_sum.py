#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Exact control for WaveLib/Recovery/WeightedSum.lean (standard library only).

An unknown point of a convex polygon is read by a few linear readings, each with its own error
bound, and one linear quantity is wanted. `best_error` is half the largest difference in that
quantity between two points of the polygon that can give the same readings. `best_weights` looks for
the best weighted sum plus a constant that uses at most two readings. The theorem says that the two
agree and that no procedure does better. The two are computed in different ways: the first clips a
polygon, the second tries weights. Both refuse input outside the theorem's hypotheses. `attack` then
feeds the chosen sum the worst points and errors. Random cases are a test, not a proof.
"""
from fractions import Fraction as F
from itertools import combinations, product
import random


class OutOfDomain(ValueError):
    pass


def number(t):
    return isinstance(t, (int, F)) and not isinstance(t, bool)


def dot(a, x):
    return a[0] * x[0] + a[1] * x[1]


def hull(points):
    """Corners of the convex hull, counterclockwise."""
    points = sorted(set(points))
    if len(points) < 3:
        return points

    def half(ps):
        out = []
        for p in ps:
            while len(out) > 1 and ((out[-1][0] - out[-2][0]) * (p[1] - out[-2][1])
                                    <= (out[-1][1] - out[-2][1]) * (p[0] - out[-2][0])):
                out.pop()
            out.append(p)
        return out[:-1]
    return half(points) + half(points[::-1])


def clip(polygon, a, b):
    """The part of a convex polygon where `dot(a, x) <= b`."""
    out = []
    for i, p in enumerate(polygon):
        q = polygon[(i + 1) % len(polygon)]
        fp, fq = dot(a, p) - b, dot(a, q) - b
        if fp <= 0:
            out.append(p)
        if fp * fq < 0:
            t = fp / (fp - fq)
            out.append((p[0] + t * (q[0] - p[0]), p[1] + t * (q[1] - p[1])))
    return out


def check(corners, readings, target):
    vectors = [*corners, *(a for a, _ in readings), target]
    if not all(len(v) == 2 and all(map(number, v)) for v in vectors):
        raise OutOfDomain("all coordinates must be exact numbers")
    if any(not number(bound) or bound < 0 for _, bound in readings):
        raise OutOfDomain("error bounds must be exact and not negative")
    if len(hull(corners)) < 3:
        raise OutOfDomain("the corners must span a polygon")


def differences(corners):
    return hull([(F(p[0] - q[0]), F(p[1] - q[1])) for p in corners for q in corners])


def best_error(corners, readings, target):
    check(corners, readings, target)
    polygon = differences(corners)
    for a, bound in readings:
        polygon = clip(polygon, a, 2 * bound)
        polygon = clip(polygon, (-a[0], -a[1]), 2 * bound)
    return max(dot(target, p) for p in polygon) / 2


def best_weights(corners, readings, target):
    """`(error, weights, constant)` of the best sum with at most two weights that are not zero."""
    check(corners, readings, target)
    size = len(readings)

    def result(w):
        rest = [target[j] - sum(t * a[j] for t, (a, _) in zip(w, readings)) for j in (0, 1)]
        values = [dot(rest, p) for p in corners]
        cost = sum(abs(t) * bound for t, (_, bound) in zip(w, readings))
        return F(max(values) - min(values)) / 2 + cost, w, F(max(values) + min(values)) / 2

    # The error is convex and piecewise linear in the weights, so corners of its pieces are enough.
    polygon = differences(corners)
    sides = [(polygon[i][0] - polygon[i - 1][0], polygon[i][1] - polygon[i - 1][1])
             for i in range(len(polygon))]
    found = [result([F(0)] * size)]
    for i, (a, _) in enumerate(readings):
        for side in sides:
            if dot(a, side):
                w = [F(0)] * size
                w[i] = F(dot(target, side)) / dot(a, side)
                found.append(result(w))
    for i, j in combinations(range(size), 2):
        a, b = readings[i][0], readings[j][0]
        det = a[0] * b[1] - a[1] * b[0]
        if det:
            w = [F(0)] * size
            w[i] = F(target[0] * b[1] - target[1] * b[0]) / det
            w[j] = F(a[0] * target[1] - a[1] * target[0]) / det
            found.append(result(w))
    return min(found, key=lambda r: r[0])


def attack(corners, readings, target, weights, constant):
    """The largest error of the sum over all corners and all extreme reading errors."""
    return max(abs(sum(w * (dot(a, p) + s * bound) for w, s, (a, bound)
                       in zip(weights, signs, readings)) + constant - dot(target, p))
               for p in corners for signs in product((-1, 1), repeat=len(readings)))


def random_case(rng):
    while True:
        corners = hull([(rng.randint(-6, 6), rng.randint(-6, 6)) for _ in range(rng.randint(3, 6))])
        if len(corners) > 2:
            break
    readings = [((rng.randint(-3, 3), rng.randint(-3, 3)), F(rng.randint(0, 4), 2))
                for _ in range(rng.randint(1, 4))]
    return corners, readings, (rng.randint(-3, 3), rng.randint(-3, 3))


def main():
    rng = random.Random(20270102)
    cases = used = 0
    for _ in range(4000):
        case = random_case(rng)
        error, weights, constant = best_weights(*case)
        assert error == best_error(*case), case
        assert attack(*case, weights, constant) == error, case
        cases += 1
        used = max(used, sum(w != 0 for w in weights))
    assert used == 2
    print(f"{cases} random cases: a weighted sum of at most two readings is as good as any procedure")

    # Three states that are not convex: reading the first coordinate tells them apart, but the best
    # affine rule for the second is off by exactly 1/2.
    states = [(0, 0), (1, 1), (2, 0)]
    assert len({x for x, _ in states}) == 3
    grid = [F(k, 8) for k in range(-16, 17)]
    assert min(max(abs(g * x + c - y) for x, y in states) for g in grid for c in grid) == F(1, 2)
    print("without convexity a weighted sum can be off by 1/2 where a table is exact")

    square = [(0, 0), (1, 0), (1, 1), (0, 1)]
    bad = [
        (square, [((1, 0), F(-1))], (1, 1)),          # negative error bound
        (square, [((1, 0), 0.5)], (1, 1)),            # a float is not exact
        (square, [((1, 0), True)], (1, 1)),           # a flag is not a number
        ([(0, 0), (1, 1), (2, 2)], [], (1, 1)),       # no area
        (square, [((1, 0, 0), F(1))], (1, 1)),        # wrong dimension
    ]
    for case in bad:
        for solve in (best_error, best_weights):
            try:
                solve(*case)
            except OutOfDomain:
                continue
            raise AssertionError(case)
    print(f"{len(bad)} inputs outside the hypotheses are refused")


if __name__ == "__main__":
    main()
