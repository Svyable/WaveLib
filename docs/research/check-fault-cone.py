#!/usr/bin/env python3
"""Independent geometric expansion, not a Lean-proof substitute."""
checks = 0
for N in range(1, 81):
    for n in range(81):
        reached = {0}
        total = 0
        for k in range(n):
            assert len(reached) == min(2*k+1, N)
            total += len(reached)
            reached = {(p+d) % N for p in reached for d in (-1, 0, 1)}
        assert total == sum(min(2*k+1, N) for k in range(n))
        assert total <= min(n*n, n*N)
        checks += 1
for n in range(101):
    reached = {0}
    total = 0
    for k in range(n):
        total += len(reached)
        reached = {p+d for p in reached for d in (-1, 0, 1)}
    assert total == n*n
    checks += 1
for ft, fx in [(1, 0), (0, -1), (0, 0), (0, 1)]:
    bad = set()
    for t in range(2):
        bad = {p+d for p in bad for d in (-1, 0, 1)}
        if t == ft:
            bad.add(fx)
    assert 0 in bad
assert checks == 6581
print(f"PASS {checks} exact line/ring footprint tests; 4/4 line witnesses")
