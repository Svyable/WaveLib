# SPDX-License-Identifier: 0BSD
"""Finite exact checks of WaveLib.Haar using flat arrays and a separate optimizer."""
from fractions import Fraction
from itertools import product


def analyze(samples):
    """Adjacent pairs, storing detail rows from finest to coarsest."""
    row = tuple(map(Fraction, samples))
    assert row and len(row) & (len(row) - 1) == 0
    details = []
    while len(row) > 1:
        pairs = list(zip(row[::2], row[1::2]))
        details.append(tuple((x - y) / 2 for x, y in pairs))
        row = tuple((x + y) / 2 for x, y in pairs)
    return row[0], details


def synthesize(dc, details):
    row = (dc,)
    for level in reversed(details):
        assert len(level) == len(row)
        row = tuple(z for a, h in zip(row, level) for z in (a + h, a - h))
    return row


def error(x, y):
    assert len(x) == len(y)
    return Fraction(sum((a - b) ** 2 for a, b in zip(x, y)), len(x))


def compress(x, tau):
    dc, levels = analyze(x)
    assert synthesize(dc, levels) == x
    kept = [tuple(h if abs(h) > tau else 0 for h in level) for level in levels]
    y = synthesize(dc, kept)
    assert analyze(y) == (dc, kept)
    loss = error(x, y)
    assert loss == sum(error(a, b) for a, b in zip(levels, kept))
    assert loss <= len(levels) * tau ** 2
    silence = (0,) * len(x)
    assert error(x, silence) == error(y, silence) + loss
    return y


def optimize_four():
    # Work in integer quarter-units. Enumerate all possible coarse means
    # and details on the input grid, including free changes to the mean.
    coarse = range(-4, 5)
    fine = range(-4, 5, 2)
    candidates = {}
    for a, h, l, r in product(coarse, coarse, fine, fine):
        y = (a + h + l, a + h - l, a - h + r, a - h - r)
        # Twice the expected active path length, measured from samples.
        u, v, w, z = y
        candidates[y] = 2 * (u + v != w + z) + (u != v) + (w != z)
    assert len(candidates) == 2025
    cases = 0
    for x in product((-4, 0, 4), repeat=4):
        # Direct sample-space search, independent of the coefficient error law.
        distances = {y: sum((a - b) ** 2 for a, b in zip(x, y)) for y in candidates}
        for t in range(5):
            y = compress(x, t)
            # 64 times the objective in original units (4 samples, 4 ticks/unit).
            score = distances[y] + 2 * t * t * candidates[y]
            assert score == min(distances[z] + 2 * t * t * c for z, c in candidates.items())
            cases += 1
    return cases, len(candidates)


def sharpness():
    # Count signs along each path directly, without invoking synthesis.
    cases = 0
    steps = (-2, Fraction(-2, 5), 0, Fraction(2, 5), 2)
    for n, dc, step in product(range(9), (0, Fraction(-7, 3)), steps):
        x = tuple(dc + step * (n - 2 * i.bit_count()) for i in range(2 ** n))
        y = compress(x, abs(step))
        assert y == (dc,) * len(x)
        assert error(x, y) == n * step ** 2
        cases += 1
    assert compress((3, 1), 1) == (2, 2)
    assert error((4, 0, 0, -4), compress((4, 0, 0, -4), 2)) == 8
    return cases


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so the exact checks are enabled")
    count, size = optimize_four()
    print(f"Haar: {count} optima over {size} candidates each, "
          f"{sharpness()} sharp cases at depths 0–8, both Lean examples passed")
