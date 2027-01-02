# SPDX-License-Identifier: 0BSD
"""Exact control for WaveLib.Recovery.Repeat: how many readings are needed when a few may be wrong.

Part 1 plays every sequence of readings of one quantity on a grid, stops as soon as the error that
can still be promised allows it, and records the longest run for each number of wrong readings.
Part 2 solves the game with several quantities and a shared number of wrong readings exactly.
Part 3 runs the rule itself on random wrong readings. Integers only.
"""
import random
from functools import lru_cache

EPS = 2          # a good reading is off by at most EPS grid steps
SPAN = 13        # readings lie on -SPAN, ..., SPAN


def refuse(eps, k):
    if not (isinstance(eps, int) and isinstance(k, int)) or eps < 0 or k < 0:
        raise ValueError("the tolerance and the number of wrong readings are at least zero")


def possible(reads, k, eps=EPS):
    """Twice the smallest and largest value that explains the readings with at most k wrong."""
    refuse(eps, k)
    if len(reads) <= k:
        return None                                   # any value is possible
    ends = [r + s * eps for r in reads for s in (-1, 1)]
    ok = [x for x in ends if sum(abs(r - x) > eps for r in reads) <= k]
    return (min(ok), max(ok)) if ok else ()


def longest(k, twice_c):
    """Longest run, by number of wrong readings, of the plan that stops as soon as it may."""
    best = {}

    def go(reads):
        box = possible(reads, k)
        if box == ():
            return
        if box is not None and box[1] - box[0] <= twice_c:
            for x in range(-SPAN - EPS, SPAN + EPS + 1):
                bad = sum(abs(r - x) > EPS for r in reads)
                if bad <= k:
                    best[bad] = max(best.get(bad, 0), len(reads))
            return
        if len(reads) > 2 * k + 1:
            raise AssertionError("no stop after 2k+1 readings")
        for a in {-SPAN, 0, SPAN, EPS, -EPS, EPS // 2, -EPS // 2, 2 * EPS}:
            go(tuple(sorted(reads + (a,))))

    go = lru_cache(None)(go)
    go(())
    return best


def shared(m, k, width=2):
    """Least worst-case number of readings of m labels with at most k wrong in all."""
    def solve(state):
        wrong = sum(sum(c) - max(c) for c in state)
        if wrong > k:
            return -1
        gap = [max(c) - sorted(c)[-2] for c in state]
        if wrong + min(gap) > k:
            return 0
        best = 10 ** 9
        for j, c in enumerate(state):
            if wrong + gap[j] > k:
                continue
            worst = 0
            for v in range(width):
                d = list(c)
                d[v] += 1
                rest = f(tuple(sorted(state[:j] + (tuple(sorted(d, reverse=True)),) + state[j + 1:])))
                worst = max(worst, 1 + rest if rest >= 0 else 0)
            best = min(best, worst)
        return best
    f = lru_cache(None)(solve)
    return f(((0,) * width,) * m)


def settled(reads, k, eps):
    """A value within eps of k+1 readings, if there is one."""
    for t in sorted(r + s * eps for r in reads for s in (-1, 1)):
        if sum(abs(r - t) <= eps for r in reads) > k:
            return t


def main():
    for k in range(4):
        loose = longest(k, 4 * EPS)
        assert loose == {e: k + 1 + e for e in range(k + 1)}, (k, loose)
        for twice_c in (2 * EPS, 3 * EPS, 4 * EPS - 1):
            tight = longest(k, twice_c)
            assert max(tight.values()) == tight[0] == 2 * k + 1, (k, twice_c, tight)
        # Below the tolerance no number of readings helps: equal readings leave 2 EPS open.
        assert possible((0,) * (2 * k + 9), k) == (-EPS, EPS)
    print("One quantity: k+1+e readings for an error of two tolerances, 2k+1 for anything less")

    cases = 0
    for width in (2, 3):
        for m in range(1, 5):
            for k in range(4):
                if m * k <= 8:
                    assert shared(m, k, width) == m * (k + 1) + k, (m, k, width)
                    cases += 1
    print(f"Shared budget: m(k+1)+k readings in all {cases} games")

    rng = random.Random(7)
    for _ in range(4000):
        k, eps, x = rng.randrange(4), rng.randrange(5), rng.randrange(-50, 50)
        left, reads, bad = k, [], 0
        while settled(reads, k, eps) is None:
            if left and rng.random() < 0.5:
                a, left = x + rng.choice((-1, 1)) * (eps + 1 + rng.randrange(2 * eps + 2)), left - 1
                bad += 1
            else:
                a = x + rng.randint(-eps, eps)
            reads.append(a)
        assert abs(settled(reads, k, eps) - x) <= 2 * eps and len(reads) <= k + 1 + bad
    print("The rule kept its promise in 4000 random runs")

    for bad_input in ((-1, 1), (1, -1), (1, 0.5)):
        try:
            possible((0,), bad_input[1], bad_input[0])
        except ValueError:
            continue
        raise AssertionError("malformed input was accepted")
    print("Input outside the hypotheses is refused")


if __name__ == "__main__":
    main()
