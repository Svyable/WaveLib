# SPDX-License-Identifier: 0BSD
"""Exact arithmetic reference implementation for WaveLib.Period.recover."""
from fractions import Fraction as Q
from itertools import product
from random import Random


def estimate(readings, cap):
    """Compute all scores in O(cap²) arithmetic operations and O(cap) memory."""
    n = 2 * cap - 2
    if cap < 2 or len(readings) < n:
        raise ValueError("Need cap >= 2 and at least 2*cap-2 readings")
    total, twice = [Q(0)], [Q(0)]
    for z in readings[:n]:
        total.append(total[-1] + Q(z))
    for a in total:
        twice.append(twice[-1] + a)

    def score(p, q):
        if p == q:
            return total[p] / p
        return (twice[p+q] - twice[p] - twice[q]) / (p*q)

    periods = range(1, cap+1)
    return max(min(score(p, q) for q in periods) for p in periods)


def direct(z, cap):
    def score(p, q):
        if p == q:
            return Q(sum(z[:p]), p)
        return Q(sum(z[i+j] for i in range(p) for j in range(q)), p*q)
    periods = range(1, cap+1)
    return max(min(score(p, q) for q in periods) for p in periods)


def test():
    count = 0
    for cap in range(2, 6):
        n = 2*cap-2
        for z in product((-1, 0, 1), repeat=n):
            assert estimate(z, cap) == direct(z, cap)
            count += 1
    print(f"{count} exact comparisons to the double sums")
    random = Random(388390391)
    trials = 0
    for cap in [*range(2, 18), 82]:
        n = 2*cap-2
        for p in range(1, cap+1):
            base = [Q(random.randint(-300, 300), 7) for _ in range(p)]
            a = sum(base) / p
            eps = Q(3, 5)
            for sign in (-1, 0, 1):
                noise = [sign*eps if sign else Q(random.randint(-6, 6), 10)
                         for _ in range(n)]
                z = [base[i % p] + noise[i] for i in range(n)]
                assert abs(estimate(z, cap)-a) <= eps
                trials += 1
        # Two global pulse trains with means cap-1 and cap.
        def train(p):
            return [cap*(cap-1) if i % p == cap-2 else 0 for i in range(n)]
        x, y = train(cap), train(cap-1)
        assert x[:-1] == y[:-1] and x[-1] != y[-1]
        assert (estimate(x, cap), estimate(y, cap)) == (cap-1, cap)
        try:
            estimate(x[:-1], cap)
        except ValueError:
            pass
        else:
            raise AssertionError("short input accepted")
    print(f"{trials} noisy records and 17 sharp pulse pairs")
    print("K=82: 161 identical readings, means 81 and 82 recovered at 162")


if __name__ == "__main__":
    test()
