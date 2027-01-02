#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Exact control for WaveLib/Recovery/BadReadings.lean (standard library only).

An unknown point of a convex polygon is read by a few linear readings, each with its own error
bound, but up to `k` readings may show anything. The theorem says that the best worst-case error is
the largest one left after any `2 * k` readings are deleted. `deleted_error` computes that number.
It is compared with a decoder that knows nothing of the theorem: it tries every set of `k` readings
that may be bad, collects the points that the others allow, and answers with the middle of their
values. The decoder runs on random readings and on the worst ones. A weighted sum runs on the same
worst reading. Random cases are a test, not a proof.
"""
from fractions import Fraction as F
from itertools import combinations
import importlib.util
import pathlib
import random

spec = importlib.util.spec_from_file_location(
    "check_weighted_sum", pathlib.Path(__file__).with_name("check_weighted_sum.py"))
base = importlib.util.module_from_spec(spec)
spec.loader.exec_module(base)
OutOfDomain, dot, clip = base.OutOfDomain, base.dot, base.clip


def check_count(k):
    if not isinstance(k, int) or isinstance(k, bool) or k < 0:
        raise OutOfDomain("the number of bad readings must be a whole number, not negative")


def deleted_error(corners, readings, target, k):
    """The largest best error after `2 * k` deletions, and the readings that were deleted."""
    check_count(k)
    size = len(readings)

    def error(gone):
        kept = [r for i, r in enumerate(readings) if i not in gone]
        return base.best_error(corners, kept, target)
    return max((error(gone), gone) for gone in combinations(range(size), min(2 * k, size)))


def decode(corners, readings, target, k, y):
    """The middle of all values of `target` that the readings `y` allow."""
    values = []
    for bad in combinations(range(len(readings)), min(k, len(readings))):
        part = corners
        for i, (a, bound) in enumerate(readings):
            if i not in bad:
                part = clip(part, a, y[i] + bound)
                part = clip(part, (-a[0], -a[1]), bound - y[i])
        values += [dot(target, p) for p in part]
    assert values, "the readings fit no point"
    return F(min(values) + max(values)) / 2


def worst_pair(corners, readings, target):
    """Two points that the readings cannot tell apart and that differ most in `target`."""
    polygon = base.differences(corners)
    for a, bound in readings:
        polygon = clip(polygon, a, 2 * bound)
        polygon = clip(polygon, (-a[0], -a[1]), 2 * bound)
    d = max(polygon, key=lambda p: dot(target, p))
    # a point p of the polygon with p + d in it as well
    shifted = [(p[0] - d[0], p[1] - d[1]) for p in corners]
    both = list(corners)
    for i, p in enumerate(shifted):
        q = shifted[(i + 1) % len(shifted)]
        normal = (q[1] - p[1], p[0] - q[0])
        both = clip(both, normal, dot(normal, p))
    return both[0], (both[0][0] + d[0], both[0][1] + d[1])


def main():
    rng = random.Random(20270103)
    cases = lost = 0
    for _ in range(1500):
        corners, _, target = base.random_case(rng)
        size, k = rng.randint(2, 6), rng.randint(1, 2)
        readings = [((rng.randint(-3, 3), rng.randint(-3, 3)), F(rng.randint(0, 4), 2))
                    for _ in range(size)]
        error, gone = deleted_error(corners, readings, target, k)
        # random readings
        weights = [rng.randint(1, 5) for _ in corners]
        p = tuple(F(sum(w * c[j] for w, c in zip(weights, corners)), sum(weights)) for j in (0, 1))
        y = [dot(a, p) + bound * F(rng.randint(-4, 4), 4) for a, bound in readings]
        for i in rng.sample(range(size), rng.randint(0, min(k, size))):
            y[i] += rng.randint(-9, 9)
        assert abs(decode(corners, readings, target, k, y) - dot(target, p)) <= error
        # the worst readings: half of the deleted ones side with one point, half with the other
        p, q = worst_pair(corners, [r for i, r in enumerate(readings) if i not in gone], target)
        y = [dot(a, q) if i in gone[:k] else dot(a, p) if i in gone else (dot(a, p) + dot(a, q)) / 2
             for i, (a, _) in enumerate(readings)]
        for z in (p, q):
            assert sum(abs(v - dot(a, z)) > bound for v, (a, bound) in zip(y, readings)) <= k
        answer = decode(corners, readings, target, k, y)
        assert max(abs(answer - dot(target, p)), abs(answer - dot(target, q))) == error
        # a weighted sum with a weight that is not zero follows a bad reading anywhere
        _, weights, constant = base.best_weights(corners, readings, target)
        used = [i for i, w in enumerate(weights) if w]
        if used:
            y = [dot(a, p) for a, _ in readings]
            y[used[0]] += 1000 / abs(weights[used[0]])
            lost += abs(sum(w * v for w, v in zip(weights, y)) + constant - dot(target, p)) > 500
        else:
            lost += 1
        cases += 1
    assert lost == cases
    print(f"{cases} random cases: a decoder's worst error is the largest one after 2k deletions")
    square, readings = [(0, 0), (1, 0), (1, 1), (0, 1)], [((1, 0), F(1))]
    for bad in (-1, 0.5, True):
        try:
            deleted_error(square, readings, (1, 1), bad)
        except OutOfDomain:
            continue
        raise AssertionError(bad)
    for case in ((square, [((1, 0), F(-1))], (1, 1)), (square, [((1, 0), 0.5)], (1, 1))):
        try:
            deleted_error(*case, 0)
        except OutOfDomain:
            continue
        raise AssertionError(case)
    print("5 inputs outside the hypotheses are refused")


if __name__ == "__main__":
    main()
