#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Exact control for WaveLib/Sampling/FaultyLinks.lean (standard library only).

`blind_error` computes the best worst-case error of any decoder for the difference between two
vertices of a network in which up to `k` readings are bad and nobody knows which. `recover` is such
a decoder. Both refuse input outside the theorem's hypotheses. The checks do not use the Lean
proof: on small random networks they search all pairs of states and all records on an integer grid
for two states with the same record, and they feed records with planted bad readings to `recover`.
Random cases are a test, not a proof. Both functions try all sets of edges, so they are for small
networks only.
"""
from fractions import Fraction as F
from itertools import combinations, product
import random


class OutOfDomain(ValueError):
    pass


def number(t):
    return isinstance(t, (int, F)) and not isinstance(t, bool)


def check(size, edges, k, u, v):
    """`edges` is a list of `(a, b, bound)`; parallel edges are allowed."""
    if not (isinstance(size, int) and isinstance(k, int)) or isinstance(k, bool) or k < 0:
        raise OutOfDomain("the number of bad readings must be a whole number, zero or more")
    if not (0 <= u < size and 0 <= v < size):
        raise OutOfDomain("both ends must be vertices")
    for a, b, bound in edges:
        if not (0 <= a < size and 0 <= b < size) or a == b:
            raise OutOfDomain("an edge must join two different vertices")
        if not number(bound) or bound < 0:
            raise OutOfDomain("error bounds must be exact and not negative")


def shortest(size, arcs, source):
    """Bellman and Ford: shortest distances from `source`, or None if there is a negative cycle."""
    best = [None] * size
    best[source] = F(0)
    for turn in range(size + 1):
        changed = False
        for a, b, w in arcs:
            if best[a] is not None and (best[b] is None or best[a] + w < best[b]):
                best[b], changed = best[a] + w, True
        if not changed:
            return best
    return None


def blind_error(size, edges, k, u, v):
    """The exact best worst-case error for `x[u] - x[v]`, or None if no decoder has a bound."""
    check(size, edges, k, u, v)
    worst = F(0)
    for lost in combinations(range(len(edges)), min(2 * k, len(edges))):
        arcs = [arc for i, (a, b, w) in enumerate(edges) if i not in lost
                for arc in ((a, b, w), (b, a, w))]
        d = shortest(size, arcs, u)[v]
        if d is None:
            return None
        worst = max(worst, d)
    return worst


def recover(size, edges, readings, k, u, v):
    """The centre of all values of `x[u] - x[v]` that the record allows. `readings[i]` belongs to
    `edges[i] = (a, b, bound)` and measures `x[a] - x[b]`."""
    check(size, edges, k, u, v)
    if len(readings) != len(edges) or not all(map(number, readings)):
        raise OutOfDomain("every edge needs one exact reading")
    low = high = None
    for lost in combinations(range(len(edges)), min(k, len(edges))):
        arcs = []
        for i, (a, b, w) in enumerate(edges):
            if i not in lost:  # y - w <= x[a] - x[b] <= y + w
                arcs += [(b, a, readings[i] + w), (a, b, w - readings[i])]
        up, down = shortest(size, arcs, v), shortest(size, arcs, u)
        if up is None or down is None:
            continue  # no state has this record with these readings bad
        if up[u] is None:
            return None
        high = up[u] if high is None else max(high, up[u])
        low = -down[v] if low is None else min(low, -down[v])
    if high is None:
        raise OutOfDomain("no state fits: more readings are bad than allowed")
    return (low + high) / 2


def widest_pair(size, edges, k, u, v, reach):
    """Largest `d[u] - d[v]` over integer differences `d` of two states with a common record."""
    bad = {}
    for w in {w for _, _, w in edges}:
        for gap in range(-2 * reach, 2 * reach + 1):
            pairs = {(abs(y - gap) > w, abs(y) > w) for y in range(-3 * reach, 3 * reach + 1)}
            bad[w, gap] = [p for p in pairs
                           if not any(q != p and q[0] <= p[0] and q[1] <= p[1] for q in pairs)]
    best = 0
    others = [a for a in range(size) if a != v]
    for values in product(range(-reach, reach + 1), repeat=size - 1):
        d = dict(zip(others, values))
        d[v] = 0
        if d[u] <= best:
            continue
        counts = {(0, 0)}
        for a, b, w in edges:
            counts = {(i + p, j + q) for i, j in counts for p, q in bad[w, d[a] - d[b]]
                      if i + p <= k and j + q <= k}
        if counts:
            best = d[u]
    return best


def main():
    rng = random.Random(1)
    bounded = unbounded = 0
    for _ in range(700):
        size = rng.choice([2, 3, 3, 4])
        pairs = [rng.sample(range(size), 2) for _ in range(rng.randint(1, 7))]
        edges = [(a, b, rng.choice([0, 1, 1, 2] if size < 4 else [0, 1, 1])) for a, b in pairs]
        k, u, v = rng.choice([0, 1, 1, 2]), 0, rng.randrange(1, size)
        exact = blind_error(size, edges, k, u, v)
        reach = 2 * 2 * (size - 1) + 1 if size < 4 else 7
        found = widest_pair(size, edges, k, u, v, reach)
        if exact is None:
            assert found == reach, (size, edges, k, found)
            unbounded += 1
        else:
            assert found == 2 * exact, (size, edges, k, found, exact)
            bounded += 1
    print(f"{bounded + unbounded} random networks agree, {unbounded} of them with no bound")

    # The decoder keeps to the bound whatever the bad readings show.
    decoded = 0
    while decoded < 400:
        size = rng.choice([3, 4, 5])
        pairs = [rng.sample(range(size), 2) for _ in range(rng.randint(4, 9))]
        edges = [(a, b, F(rng.randint(0, 4), 2)) for a, b in pairs]
        k, u, v = rng.choice([0, 1, 1, 2]), 0, rng.randrange(1, size)
        exact = blind_error(size, edges, k, u, v)
        if exact is None:
            continue
        x = [F(rng.randint(-20, 20), 2) for _ in range(size)]
        readings = [x[a] - x[b] + w * F(rng.randint(-2, 2), 2) for a, b, w in edges]
        for i in rng.sample(range(len(edges)), min(k, len(edges))):
            readings[i] += rng.choice([-9, -3, 2, 5, 40])
        assert abs(recover(size, edges, readings, k, u, v) - (x[u] - x[v])) <= exact
        decoded += 1
    print(f"{decoded} records with planted bad readings decoded within the bound")

    # All pairs measured: 2k + 2 points are needed, and then the error is twice that of one reading.
    for size in range(2, 7):
        edges = [(a, b, F(5)) for a, b in combinations(range(size), 2)]
        for k in range(0, 3):
            want = F(5) if k == 0 else F(10) if 2 * k + 2 <= size else None
            assert blind_error(size, edges, k, 0, 1) == want, (size, k)
    # A closed loop cannot repair one bad reading, however long it is.
    for size in range(3, 9):
        loop = [(a, (a + 1) % size, 1) for a in range(size)]
        assert all(blind_error(size, loop, 1, 0, v) is None for v in range(1, size))
    print("Complete networks and closed loops agree")

    # 2k + 1 separate routes repair k bad readings, with at most the error of the longest one.
    for k in (1, 2):
        for lengths in combinations(range(1, 6), 2 * k + 1):
            size, edges = 2, []
            for n in lengths:
                stops = [0, *range(size, size + n - 1), 1]
                size += n - 1
                edges += [(a, b, 1) for a, b in zip(stops, stops[1:])]
            assert blind_error(size, edges, k, 0, 1) == max(lengths)
    print("Separate routes agree")

    edges = [(0, 1, 1), (1, 2, 1), (0, 2, 1)]
    for call in (lambda: blind_error(3, edges, -1, 0, 1), lambda: blind_error(3, edges, 1.5, 0, 1),
                 lambda: blind_error(3, edges, True, 0, 1), lambda: blind_error(3, edges, 1, 0, 3),
                 lambda: blind_error(3, [(0, 1, -1)], 1, 0, 1),
                 lambda: blind_error(3, [(0, 1, 0.5)], 1, 0, 1),
                 lambda: blind_error(3, [(1, 1, 1)], 1, 0, 1),
                 lambda: recover(3, edges, [0, 0], 1, 0, 1),
                 lambda: recover(3, edges, [0, 0, float("nan")], 1, 0, 1),
                 lambda: recover(3, edges, [0, 0, 9], 0, 0, 1)):
        try:
            call()
        except OutOfDomain:
            continue
        raise AssertionError("input outside the hypotheses was accepted")
    print("Input outside the hypotheses is refused")


if __name__ == "__main__":
    main()
