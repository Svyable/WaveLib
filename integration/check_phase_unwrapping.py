#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Exact control for WaveLib/Sampling/Unwrap.lean and SlipRate.lean (standard library only).

`unwrap_change` recovers the change of a signal from readings modulo `period`, as fractions, and
states its error bound. It refuses settings outside the theorem's hypotheses. The checks do not use
the Lean proof: they compute the largest possible disagreement between two signals that share every
reading, by exact greedy search, and compare it with the formula. Random cases are a test, not a
proof.
"""
from fractions import Fraction as F
import math
import random


class OutOfDomain(ValueError):
    pass


def check_domain(period, step, noise):
    for v in (period, step, noise):
        if not isinstance(v, (int, F)) or isinstance(v, bool):
            raise OutOfDomain("period, step and noise must be exact integers or fractions")
    if period <= 0:
        raise OutOfDomain("period must be positive")
    if step < 0 or noise < 0:
        raise OutOfDomain("step and noise must be nonnegative")
    if 2 * step + 4 * noise >= period:
        raise OutOfDomain("beyond the noise limit 2 * step + 4 * noise < period")


def nearest(u, period):
    """Representative in [-period/2, period/2)."""
    return (F(u) + F(period) / 2) % period - F(period) / 2


def unwrap(readings, period):
    return sum((nearest(b - a, period) for a, b in zip(readings, readings[1:])), F(0))


def unwrap_change(readings, period, step, noise):
    check_domain(period, step, noise)
    if not readings:
        raise OutOfDomain("no readings")
    if not all(isinstance(v, (int, F)) and not isinstance(v, bool) for v in readings):
        raise OutOfDomain("readings must be exact integers or fractions")
    return unwrap(readings, period), 2 * F(noise)


def disagreement(step, noise, n):
    """Largest difference at step n between the changes of two signals with the same readings.

    Period 1. The separation moves by at most 2 * step and stays within 2 * noise of an integer.
    Jumping as high as allowed is monotone in the start, so a grid of starts holding every band edge
    is enough.
    """
    if 4 * noise >= 1:
        return 2 * step * n
    den = math.lcm(step.denominator, noise.denominator)
    best = F(0)
    for i in range(math.ceil(-2 * noise * den), math.floor(2 * noise * den) + 1):
        start = d = F(i, den)
        for _ in range(n):
            top = d + 2 * step
            d = min(top, math.floor(top + 2 * noise) + 2 * noise)
        best = max(best, d - start)
    return best


def slip(eta, big_n, k):
    """The separation used in the Lean lower bound, period 1."""
    return k // (big_n + 1) - 2 * eta + 4 * eta * F(k % (big_n + 1), big_n)


def slip_rate(step, noise):
    """First clear multiple q and whole turns p of the closed formula in SlipRate.lean, period 1."""
    q = 1
    while (q * 2 * step) % 1 >= 1 - 4 * noise:
        q += 1
    return q, math.floor(q * 2 * step)


def refused(reason, *args):
    try:
        unwrap_change(*args)
    except OutOfDomain as e:
        assert reason in str(e), (args, e)
        return
    raise AssertionError(("accepted", args))


def main():
    rng = random.Random(20270101)
    below = above = 0
    for _ in range(3000):
        den = rng.randint(2, 24)
        step, noise = F(rng.randint(0, den), den), F(rng.randint(0, den), 2 * den)
        n = rng.randint(1, 9)
        gap = disagreement(step, noise, n)
        if 2 * step + 4 * noise < 1:
            # Half the gap is the best error: min (2 * noise) (n * step).
            assert gap == 2 * min(2 * noise, n * step), (step, noise, n)
            x = [F(rng.randint(-9, 9), 7)]
            for _ in range(n):
                x.append(x[-1] + step * F(rng.randint(-6, 6), 6))
            y = [(v + noise * F(rng.randint(-6, 6), 6) + rng.randint(-5, 5)) % 1 for v in x]
            got, bound = unwrap_change(y, 1, step, noise)
            assert abs(got - (x[-1] - x[0])) <= bound
            below += 1
        elif step > 0:
            eta = min(noise, F(1, 4))
            big_n = max(1, math.ceil(4 * eta / (2 * step)))
            d = [slip(eta, big_n, k) for k in range(3 * (big_n + 1) + 1)]
            assert all(0 <= b - a <= 2 * step for a, b in zip(d, d[1:]))
            assert all(abs(v - k // (big_n + 1)) <= 2 * noise for k, v in enumerate(d))
            assert d[-1] - d[0] == 3 and gap >= n // (big_n + 1)
            above += 1
        else:
            assert gap == 0  # a still signal is recovered whatever the noise
        if 4 * noise < 1:
            # Twice the best error minus n * p / q stays between zero and one period.
            q, p = slip_rate(step, noise)
            assert 0 <= gap - F(n * p, q) <= 1, (step, noise, n, p, q)
            assert (p == 0) == (2 * step + 4 * noise < 1)
        else:
            assert gap == 2 * n * step  # the readings say nothing
    assert below > 100 and above > 100
    # The tie is already lost: step 1/4, noise 1/8 gives 2/4 + 4/8 = 1.
    assert [disagreement(F(1, 4), F(1, 8), n) for n in (2, 4, 6, 8)] == [1, 2, 3, 4]
    assert [disagreement(F(6, 25), F(1, 8), n) for n in (2, 4, 6, 8)] == [F(1, 2)] * 4
    # The rate is a staircase: it is constant on ranges of the step and jumps between them.
    rates = [slip_rate(F(k, 200), F(1, 10)) for k in range(50, 101, 5)]
    assert [F(p, q) for q, p in rates] == [
        0, 0, F(1, 2), F(1, 2), F(1, 2), F(1, 2), F(2, 3), F(2, 3), F(4, 5), F(8, 9), 1]
    refused("noise limit", [0, 0], 1, F(1, 4), F(1, 8))
    refused("period", [0, 0], 0, 0, 0)
    refused("nonnegative", [0, 0], 1, F(-1, 4), 0)
    refused("nonnegative", [0, 0], 1, 0, F(-1, 9))
    refused("exact", [0, 0], 1, 0.1, 0)
    refused("no readings", [], 1, 0, 0)
    refused("readings", [0, 0.5], 1, 0, 0)
    refused("noise limit", [0, 90], 1, 90, 0)  # a step in degrees against a period in turns
    print(below, "settings below the limit,", above, "at or above it; tie and refusals ok")


if __name__ == "__main__":
    main()
