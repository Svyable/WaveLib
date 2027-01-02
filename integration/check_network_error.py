#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Exact control for WaveLib/Sampling/NetworkError.lean (standard library only).

`network_error` computes the best worst-case error of any decoder for the difference between two
vertices of a network whose readings are wrapped, whether or not reliable edges join them. It
refuses input outside the theorem's hypotheses. The checks do not use the Lean proof: on small
random graphs they search all differences of two signals with the same readings on an integer grid
and compare the largest rise with the formula. Random cases are a test, not a proof.
"""
from fractions import Fraction as F
import heapq
import random


class OutOfDomain(ValueError):
    pass


def climb(height, step, band, period):
    """The last point within `band` of a multiple of `period` that `height + step` can reach."""
    turns = (height + step + band) // period
    return min(height + step, turns * period + band)


def crest(start, source, near, band, period):
    """The highest admissible value in every vertex when `source` has the value `start`.

    An edge acts by a monotone map that never lowers a value in the band, so the method of Dijkstra
    finds all of them, as Knuth showed in 1977."""
    done, queue = {}, [(start, source)]
    while queue:
        height, a = heapq.heappop(queue)
        if a in done:
            continue
        done[a] = height
        for b, step in near[a]:
            if b not in done:
                heapq.heappush(queue, (climb(height, step, band, period), b))
    return done


def prefix_sums(source, near):
    """Total steps along all simple paths from `source`. Exponential, so for small networks only."""
    sums, stack = {F(0)}, [(source, frozenset([source]), F(0))]
    while stack:
        a, seen, total = stack.pop()
        for b, step in near[a]:
            if b not in seen:
                sums.add(total + step)
                stack.append((b, seen | {b}, total + step))
    return sums


def network_error(size, steps, period, noise, u, v):
    """The exact best worst-case error for `x[u] - x[v]`, or None if nothing connects them."""
    for t in [period, noise, *steps.values()]:
        if not isinstance(t, (int, F)) or isinstance(t, bool):
            raise OutOfDomain("all numbers must be exact integers or fractions")
    if period <= 0:
        raise OutOfDomain("period must be positive")
    if noise < 0 or any(s < 0 for s in steps.values()):
        raise OutOfDomain("step bounds and noise must be nonnegative")
    near = {a: [] for a in range(size)}
    if u not in near or v not in near:
        raise OutOfDomain("vertex outside the network")
    for (a, b), s in steps.items():
        if a == b or a not in near or b not in near:
            raise OutOfDomain("edge outside the network")
        near[a].append((b, F(2 * s)))
        near[b].append((a, F(2 * s)))
    band, period = F(2 * noise), F(period)
    # Between two jumps the rise does not grow with the starting value, so only jumps count.
    starts = {-band}
    for total in prefix_sums(v, near):
        t = -band - total
        t += -((t + band) // period) * period
        while t <= band:
            starts.add(t)
            t += period
    rises = [crest(t, v, near, band, period).get(u) for t in starts]
    if rises[0] is None:
        return None
    return max(r - t for r, t in zip(rises, starts)) / 2


def brute_rise(size, twice, period, band, u, v):
    """Largest integer rise over all admissible integer differences. Connected graphs only."""
    limit = sum(twice.values()) + band
    allowed = [t for t in range(-limit, limit + 1)
               if 2 * band >= period or (t + band) % period <= 2 * band]
    order, seen = [v], {v}
    while len(order) < size:
        for a, b in twice:
            for c, d in ((a, b), (b, a)):
                if c in seen and d not in seen:
                    order.append(d)
                    seen.add(d)
    best = 0

    def extend(i, z):
        nonlocal best
        if i == size:
            best = max(best, z[u] - z[v])
            return
        x = order[i]
        bounds = [(z[b if a == x else a], s) for (a, b), s in twice.items()
                  if x in (a, b) and (b if a == x else a) in z]
        low, high = max(t - s for t, s in bounds), min(t + s for t, s in bounds)
        for t in allowed:
            if low <= t <= high:
                z[x] = t
                extend(i + 1, z)
                del z[x]

    for start in range(-band, band + 1):
        extend(1, {v: start})
    return best


def main():
    half = F(1, 2)
    one, two = {(0, 1): half, (1, 3): 1}, {(0, 2): 1, (2, 3): half}
    ring = [network_error(4, s, 4, half, 3, 0) for s in (one, two, one | two)]
    assert ring == [F(3, 2), F(3, 2), 1], ring
    print("ring: each route alone", ring[0], "and both together", ring[2])

    rng = random.Random(20270102)
    cases = above = together = 0
    for _ in range(4000):
        size = rng.randint(2, 5)
        twice = {(rng.randrange(b), b): rng.randint(0, 7) for b in range(1, size)}
        for _ in range(rng.randint(0, 2)):
            a, b = sorted(rng.sample(range(size), 2))
            twice.setdefault((a, b), rng.randint(0, 9))
        period, band = rng.randint(1, 9), rng.randint(0, 3)
        u, v = rng.sample(range(size), 2)
        steps = {e: F(s, 2) for e, s in twice.items()}
        value = network_error(size, steps, period, F(band, 2), u, v)
        assert 2 * value == brute_rise(size, twice, period, band, u, v), (twice, period, band, u, v)
        cases += 1
        reliable = [e for e, s in twice.items() if s + 2 * band < period]
        group = {v}
        for _ in range(size):
            group |= {x for e in reliable if group & set(e) for x in e}
        if u in group:
            assert value <= band
        else:
            above += 1
            assert value >= F(period, 2) - band
            # Dropping edges can only make the error larger.
            for e in list(steps):
                less = network_error(size, {k: s for k, s in steps.items() if k != e}, period,
                                     F(band, 2), u, v)
                assert less is None or less >= value
                together += less is not None and less > value
    print(cases, "random networks agree with the search;", above, "without reliable edges;",
          together, "times an edge that was not needed for connection lowered the error")

    assert network_error(3, {(0, 1): 1}, 4, 0, 2, 0) is None
    refused = 0
    for args in [(2, {(0, 1): 1}, 0, 0, 1, 0), (2, {(0, 1): -1}, 1, 0, 1, 0),
                 (2, {(0, 1): 1}, 1, F(-1, 2), 1, 0), (2, {(0, 2): 1}, 1, 0, 1, 0),
                 (2, {(0, 1): 0.5}, 1, 0, 1, 0), (2, {(0, 1): 1}, 1, 0, 2, 0),
                 (2, {(1, 1): 1}, 1, 0, 1, 0)]:
        try:
            network_error(*args)
        except OutOfDomain:
            refused += 1
    assert refused == 7
    print("7 inputs outside the hypotheses are refused")


if __name__ == "__main__":
    main()
