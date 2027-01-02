# SPDX-License-Identifier: 0BSD
"""Exact control for WaveLib/Recovery/Calibration.lean. Standard library only.

A response rises by between m and M per unit. The standards s_i are read within e, a sample within d,
and up to k standards may be read badly wrong. Two samples x > y can give the same record if and only
if two responses f, g exist with f(s_i), g(s_i) within 2e except at 2k standards, and f(x), g(y)
within 2d. That is a system of bounds on differences, so a negative cycle decides it."""
from fractions import Fraction as F
from itertools import combinations
import random


def confusable(m, M, s, x, y, e, d, bad):
    """Bellman-Ford on `value(b) - value(a) <= w`."""
    edges = []
    def response(tag, points):
        points = sorted(points, key=lambda p: p[0])
        for (a, i), (b, j) in zip(points, points[1:]):
            edges.append(((tag, i), (tag, j), M * (b - a)))
            edges.append(((tag, j), (tag, i), -m * (b - a)))
    base = [(a, i) for i, a in enumerate(s)]
    response('f', base + [(x, 'x')])
    response('g', base + [(y, 'x')])
    for i in range(len(s)):
        if i not in bad:
            edges += [(('f', i), ('g', i), 2 * e), (('g', i), ('f', i), 2 * e)]
    edges += [(('f', 'x'), ('g', 'x'), 2 * d), (('g', 'x'), ('f', 'x'), 2 * d)]
    dist = {v: F(0) for edge in edges for v in edge[:2]}
    for _ in range(len(dist)):
        change = False
        for a, b, w in edges:
            if dist[a] + w < dist[b]:
                dist[b], change = dist[a] + w, True
        if not change:
            return True
    return False


def reach(m, M, eta, C):
    """Half the largest spacing of standards."""
    return (C * (M + m) - 2 * eta) / (M - m)


def depth(s, c, r):
    return sum(abs(a - c) <= r for a in s)


def main():
    rng, yes, no = random.Random(20270102), 0, 0
    while yes < 150 or no < 150:
        m = F(rng.randint(1, 4)); M = m + F(rng.randint(1, 12), 2)
        e, d = F(rng.randint(0, 3), 4), F(rng.randint(0, 3), 4)
        C = (e + d) / m + F(rng.randint(0, 6), 4)
        T = 2 * C + F(rng.randint(1, 20), 2)
        k, n = rng.choice([0, 0, 1]), rng.randint(1, 5)
        r = reach(m, M, e + d, C)
        assert r >= C
        s = sorted(F(rng.randint(0, 24), 24) * T for _ in range(n))
        # the depth changes only at s_i - r and s_i + r, so these points and points between decide
        cuts = sorted({C, T - C, *(c for a in s for c in (a - r, a + r) if C < c < T - C)})
        tests = cuts + [(a + b) / 2 for a, b in zip(cuts, cuts[1:])]
        good = all(depth(s, c, r) > 2 * k for c in tests)
        left_out = list(combinations(range(n), min(2 * k, n)))
        if good and yes < 150:
            yes += 1
            tiny = F(1, 1000)
            for _ in range(25):
                c = C + tiny + (T - 2 * C - 2 * tiny) * F(rng.randint(0, 24), 24)
                x, y = c + C + tiny, c - C - tiny
                assert not any(confusable(m, M, s, x, y, e, d, set(b)) for b in left_out)
        if not good and no < 150:
            c = next(c for c in [(a + b) / 2 for a, b in zip(cuts, cuts[1:])]
                     if depth(s, c, r) <= 2 * k)
            near = [i for i, a in enumerate(s) if abs(a - c) <= r]
            q = min([abs(a - c) for i, a in enumerate(s) if i not in near] + [r + 1])
            half = min((2 * (e + d) + (M - m) * q) / (M + m), c, T - c, q)
            if half <= C:
                continue
            no += 1
            assert confusable(m, M, s, c + half, c - half, e, d, set(near))
    for _ in range(300):                                     # the least number of standards
        m = F(rng.randint(1, 4)); M = m + F(rng.randint(1, 12), 2)
        eta = F(rng.randint(0, 6), 4); C = eta / m + F(rng.randint(1, 6), 4)
        T = 2 * C + F(rng.randint(1, 40), 2); r = reach(m, M, eta, C)
        n = -(-(T - 2 * C) // (2 * r))
        s = [C + (T - 2 * C) * F(2 * i + 1, 2 * n) for i in range(n)]
        pts = [C + (T - 2 * C) * F(i, 60) for i in range(61)]
        assert all(depth(s, c, r) for c in pts)
        assert 2 * r * (n - 1) < T - 2 * C
    print("ok: 150 good and 150 bad layouts decided exactly, and 300 least numbers of standards")


if __name__ == "__main__":
    main()
