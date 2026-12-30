# SPDX-License-Identifier: 0BSD
"""Small exact oracles for binary experiments and deterministic Blackwell tests."""
from functools import cache
from itertools import combinations, product


def check_designs():
    # Each bit in an integer mask names a state. Each query is its "yes" set.
    count = 0
    for ordered in (True, False):
        tests = ([256 - (2 << q) for q in range(7)] if ordered else [170, 204, 240])
        for targets in (range(8), [x % 3 for x in range(8)]):
            @cache
            def depth(live):
                labels = {targets[i] for i in range(8) if live >> i & 1}
                if len(labels) <= 1:
                    return 0
                return 1 + min(max(depth(live & t), depth(live & ~t))
                               for t in tests if live & t and live & ~t)

            # Exhaust all fixed masks in increasing cost order. A mask is valid
            # exactly when its observed words can be assigned consistent labels.
            masks = [m for n in range(len(tests)+1) for m in combinations(tests, n)]
            words = [[tuple(t >> i & 1 for t in m) for i in range(8)] for m in masks]
            for live in range(256):
                states = [i for i in range(8) if live >> i & 1]
                fixed = next(len(m) for m, w in zip(masks, words)
                             if len({(w[i], targets[i]) for i in states}) ==
                                len({w[i] for i in states}))
                d = depth(live)
                assert d <= fixed <= 2**d - 1, (tests, targets, live)
                if isinstance(targets, range) and ordered:
                    assert (d, fixed) == (max(0, len(states)-1).bit_length(),
                                          max(0, len(states)-1))
                if isinstance(targets, range) and live == 255:
                    assert (d, fixed) == (3, 7 if ordered else 3)
                if isinstance(targets, range) and not ordered and 0 in states:
                    if all(x ^ y in states for x in states for y in states):
                        assert d == fixed, states
                count += 1
    return count


def check_anchors():
    """Use actual pairwise disagreement sets to minimize reference count."""
    for n in range(6):
        levels = range(2*n)
        edges = {(i,j): {q for q in levels if (i > q) != (j > q)}
                 for i,j in combinations(levels, 2)}

        def works(refs):
            touched = [d for pair,d in edges.items() if refs.intersection(pair)]
            return all(any(a <= d for a in touched) for d in edges.values())

        assert works(set(range(0,2*n,2)))
        assert all(not works(set(s)) for s in combinations(levels,max(0,n-1)) if n)
    print("Minimum reference counts on chains of 0, 2, 4, 6, 8 and 10 levels")


def check_decisions():
    # Four equally weighted states and three report letters, including unused
    # letters. Enumerate all deterministic policies to compute prediction value.
    reports = list(product(range(3), repeat=4))
    count = successes = 0
    for report in reports:
        predictions = {tuple(policy[r] for r in report) for policy in product(range(3), repeat=3)}
        rules = {tuple(cut[r] for r in report) for cut in product(range(2), repeat=3)}
        for target in reports:
            value = max(sum(y == z for y, z in zip(word, target)) for word in predictions)
            separates = all(report[i] != report[j] or target[i] == target[j]
                            for i, j in combinations(range(4), 2))
            binary = all(tuple(cut[t] for t in target) in rules
                         for cut in product(range(2), repeat=3))
            assert (value == 4) == separates == binary, (report, target)
            successes += separates
            count += 1
    assert 0 < successes < count
    return count, successes


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable checks")
    print(f"Adaptive and fixed design optima for {check_designs()} models")
    check_anchors()
    total, passed = check_decisions()
    print(f"Decision tests for {total} report pairs, including {passed} refinements")
