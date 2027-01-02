# SPDX-License-Identifier: 0BSD
"""Exact checks for WaveLib/Quantization/WrappedMinor.lean (rational arithmetic only)."""
from fractions import Fraction as F
import itertools, random

def det(M):
    M = [row[:] for row in M]; n = len(M); d = F(1)
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None: return F(0)
        if p != c: M[c], M[p] = M[p], M[c]; d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            M[r] = [M[r][j] - f * M[c][j] for j in range(n)]
    return d

def rank(M):
    M = [[F(x) for x in row] for row in M]; r = 0; cols = len(M[0]) if M else 0
    for c in range(cols):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c] / M[r][c]
                M[i] = [M[i][j] - f * M[r][j] for j in range(cols)]
        r += 1
    return r

rng = random.Random(20270102)
tight = checked = 0
for trial in range(4000):
    s = rng.randint(1, 4); R = rng.randint(0, s); b = rng.randint(0, 3); q = rng.randint(0, 3)
    P = [[rng.randint(-3, 3) for _ in range(R)] for _ in range(s)]
    Q = [[rng.randint(-3, 3) for _ in range(s)] for _ in range(R)]
    A = [[sum(P[i][k] * Q[k][j] for k in range(R)) for j in range(s)] for i in range(s)]
    B = [[rng.randint(-2, 2) for _ in range(s)] for _ in range(s)]
    assert rank(A) <= R
    M = [[F(A[i][j], 2 ** b) + 2 ** q * B[i][j] for j in range(s)] for i in range(s)]
    D = det(M)
    if D != 0:
        checked += 1
        lhs, rhs = F(2) ** (q * (s - R)), F(2) ** (b * R) * abs(D)
        assert lhs <= rhs, (A, B, b, q, R)
        tight += lhs == rhs
# the diagonal example attains the bound
for R, k, b, q in itertools.product(range(4), range(4), range(4), range(4)):
    d = [F(1, 2 ** b)] * R + [F(2 ** q)] * k
    M = [[d[i] if i == j else F(0) for j in range(R + k)] for i in range(R + k)]
    assert F(2) ** (q * k) == F(2) ** (b * R) * abs(det(M))
# with no real error, Z = 1 - 2^q B is an integer matrix with odd determinant
for trial in range(2000):
    s = rng.randint(1, 4); q = rng.randint(1, 3)
    B = [[rng.randint(-3, 3) for _ in range(s)] for _ in range(s)]
    Z = [[F((1 if i == j else 0) - 2 ** q * B[i][j]) for j in range(s)] for i in range(s)]
    assert det(Z) % 2 == 1 and rank(Z) == s
print(f"minor bound held on {checked} nonzero determinants ({tight} tight); attained family and odd determinants checked")
