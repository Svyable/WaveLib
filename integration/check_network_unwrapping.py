#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Exact control for WaveLib/Sampling/UnwrapNetwork.lean (standard library only).

`unwrap_network` recovers the values at the vertices of a graph from readings modulo `period`, one
group of vertices at a time: inside a group every difference is right within twice the noise, and
between groups nothing is claimed. It refuses input outside the theorem's hypotheses. The checks do
not use the Lean proof: on small random graphs they compute the largest possible disagreement
between two signals that share every reading, by exact relaxation, and compare it with the formula.
Random cases are a test, not a proof.
"""
from fractions import Fraction as F
import itertools
import random


class OutOfDomain(ValueError):
    pass


def unwrap_network(readings, steps, period, noise):
    """`steps` maps pairs of vertex numbers to step bounds. Returns (groups, values)."""
    for v in [period, noise, *readings, *steps.values()]:
        if not isinstance(v, (int, F)) or isinstance(v, bool):
            raise OutOfDomain("all numbers must be exact integers or fractions")
    if period <= 0:
        raise OutOfDomain("period must be positive")
    if noise < 0 or any(s < 0 for s in steps.values()):
        raise OutOfDomain("step bounds and noise must be nonnegative")
    if 8 * noise >= period:
        raise OutOfDomain("noise must be below an eighth of the period")
    near = {v: [] for v in range(len(readings))}
    for (a, b), s in steps.items():
        if a == b or a not in near or b not in near:
            raise OutOfDomain("edge outside the network")
        if 2 * s + 4 * noise < period:
            near[a].append(b)
            near[b].append(a)
    values, groups = {}, []
    for root in near:
        if root in values:
            continue
        values[root], group, queue = F(readings[root]), [root], [root]
        while queue:
            a = queue.pop()
            for b in near[a]:
                if b not in values:
                    d = F(readings[b] - readings[a]) % period
                    values[b] = values[a] + (d - period if 2 * d > period else d)
                    group.append(b)
                    queue.append(b)
        groups.append(sorted(group))
    return groups, [values[v] for v in range(len(readings))]


def clip(t, period, width):
    """The largest number up to `t` that is within `width` of a multiple of `period`."""
    return min(t, (t + width) // period * period + width)


def disagreement(n, steps, period, width, read=None):
    """Largest change between vertices 0 and n - 1 of a difference of two signals with the same
    readings. That difference steps by at most `steps` and stays within `width` of whole periods at
    the vertices in `read` (all of them if None). All numbers are integers, so the relaxation is
    exact."""
    near = {v: [] for v in range(n)}
    for (a, b), s in steps.items():
        near[a].append((b, s))
        near[b].append((a, s))
    best = 0
    for start in range(-width, width + 1):
        top = [None] * n
        top[0] = start
        changed = True
        while changed:
            changed = False
            for a in range(n):
                for b, s in near[a]:
                    if top[a] is not None:
                        t = top[a] + s
                        if read is None or b in read:
                            t = clip(t, period, width)
                        if top[b] is None or t < top[b]:
                            top[b], changed = t, True
        if top[n - 1] is None:
            return None
        best = max(best, top[n - 1] - start)
    return best


def walks(near, a, b, seen):
    if a == b:
        yield []
    else:
        for c, s in near[a]:
            if c not in seen:
                for rest in walks(near, c, b, seen | {c}):
                    yield [s, *rest]


def refused(text, *args):
    try:
        unwrap_network(*args)
    except OutOfDomain as e:
        assert text in str(e), (text, e)
    else:
        raise AssertionError(f"accepted input outside the domain: {text}")


def main():
    rng = random.Random(1992)
    joined = apart = combined = 0
    for _ in range(3000):
        n, period = rng.randint(3, 5), rng.choice([6, 8, 10, 12])
        width = rng.randint(0, (period - 1) // 2)  # twice the noise
        # Twice the step bounds, as integers.
        steps = {e: rng.randint(0, period + period // 2)
                 for e in itertools.combinations(range(n), 2) if rng.random() < .7}
        gap = disagreement(n, steps, period, width)
        if gap is None:
            continue
        near = {v: [] for v in range(n)}
        for (a, b), s in steps.items():
            near[a].append((b, s))
            near[b].append((a, s))
        paths = list(walks(near, 0, n - 1, {0}))
        part = {0}
        for _ in range(n):
            for (a, b), s in steps.items():
                if s + 2 * width < period and part & {a, b}:
                    part |= {a, b}
        if n - 1 in part:
            assert gap == min(2 * width, min(map(sum, paths)))
            joined += 1
        else:
            assert gap >= period - 2 * width
            apart += 1
            alone = min(disagreement(len(p) + 1, {(i, i + 1): s for i, s in enumerate(p)},
                                     period, width) for p in paths)
            assert gap <= alone
            combined += gap < alone
    assert joined > 500 and apart > 500
    # Where no reliable edges join the ends, two paths together can beat each path alone.
    steps = {(0, 2): 4, (0, 3): 9, (1, 2): 3, (1, 3): 5, (2, 3): 9}
    assert disagreement(4, steps, 6, 1) == 7
    near = {v: [] for v in range(4)}
    for (a, b), s in steps.items():
        near[a].append((b, s))
        near[b].append((a, s))
    assert min(disagreement(len(p) + 1, {(i, i + 1): s for i, s in enumerate(p)}, 6, 1)
               for p in walks(near, 0, 3, {0})) == 8
    # Only some vertices are read: the distances between them decide.
    sparse = [0, 0]
    for _ in range(3000):
        n, period = rng.randint(3, 7), rng.choice([8, 10, 12, 16])
        width = rng.randint(0, (period - 1) // 2)
        steps = {(rng.randrange(b), b): rng.randint(0, period) for b in range(1, n)}
        steps |= {e: rng.randint(0, period)
                  for e in itertools.combinations(range(n), 2) if rng.random() < .2}
        dist = {(a, b): 0 if a == b else min(steps.get((a, b), 10**6), steps.get((b, a), 10**6))
                for a in range(n) for b in range(n)}
        for c, a, b in itertools.product(range(n), repeat=3):
            dist[a, b] = min(dist[a, b], dist[a, c] + dist[c, b])
        read = {0, n - 1, *rng.sample(range(n), rng.randint(1, n))}
        part = {0}
        for _ in read:
            part |= {a for a in read if any(dist[a, b] + 2 * width < period for b in part)}
        gap = disagreement(n, steps, period, width, read)
        if n - 1 in part:
            assert gap == min(2 * width, dist[0, n - 1])
        else:
            assert gap >= period - 2 * width
        sparse[n - 1 in part] += 1
    assert min(sparse) > 500
    # The instrument: an image with reliable rows and one reliable column, large steps elsewhere.
    for _ in range(200):
        rows, cols, noise = 4, 5, F(1, 10)
        x = [[F(rng.randint(-9, 9))] for _ in range(rows)]
        for r in range(1, rows):
            x[r][0] = x[r - 1][0] + F(rng.randint(-29, 29), 100)
        for r in range(rows):
            for _ in range(cols - 1):
                x[r].append(x[r][-1] + F(rng.randint(-29, 29), 100))
        at = lambda r, c: r * cols + c
        steps = {(at(r, c), at(r, c + 1)): F(29, 100) for r in range(rows) for c in range(cols - 1)}
        steps |= {(at(r, c), at(r + 1, c)): F(29, 100) if c == 0 else F(99)
                  for r in range(rows - 1) for c in range(cols)}
        true = [v for row in x for v in row]
        read = [(v + F(rng.randint(-10, 10), 100)) % 1 for v in true]
        groups, got = unwrap_network(read, steps, 1, noise)
        assert groups == [list(range(rows * cols))]
        errors = [g - v for g, v in zip(got, true)]
        assert max(errors) - min(errors) <= 2 * noise
        # Without the reliable column the rows fall apart, and the output says so.
        del steps[at(1, 0), at(2, 0)]
        assert len(unwrap_network(read, steps, 1, noise)[0]) == 2
    # The tie 2 * step + 4 * noise = period is not reliable.
    assert unwrap_network([0, 0], {(0, 1): F(1, 4)}, 1, F(1, 8) - F(1, 800))[0] == [[0, 1]]
    assert unwrap_network([0, 0], {(0, 1): F(3, 10)}, 1, F(1, 10))[0] == [[0], [1]]
    refused("exact", [0, 0.5], {(0, 1): 0}, 1, 0)
    refused("period", [0, 0], {(0, 1): 0}, 0, 0)
    refused("nonnegative", [0, 0], {(0, 1): -1}, 1, 0)
    refused("eighth", [0, 0], {(0, 1): 0}, 1, F(1, 8))
    refused("edge", [0, 0], {(0, 2): 0}, 1, 0)
    refused("edge", [0, 0], {(1, 1): 0}, 1, 0)
    print(f"{joined} pairs joined by reliable edges, {apart} not; in {combined} of those several "
          "paths together beat each path alone")
    print(f"with readings at some vertices only: {sparse[1]} pairs joined, {sparse[0]} not")


if __name__ == "__main__":
    main()
