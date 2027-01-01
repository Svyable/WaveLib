<!-- SPDX-License-Identifier: CC0-1.0 -->
# Estimating a periodic mean with an unknown integer period

Suppose each observation differs by at most ε from a hidden real sequence.
The hidden sequence has mean a on every full block of p consecutive readings,
where p is unknown and 1 ≤ p ≤ K. Assume K ≥ 2 and ε ≥ 0. There is no bound
on the amplitude of the hidden sequence.

[The finite decoder theorem](../../WaveLib/Sampling/PeriodMinimax.lean)
uses K = k+2. A decoder on N readings achieves uniform absolute error at most R
**if and only if N ≥ 2K−2 and R ≥ ε**. This holds for every decoder class
containing the displayed estimator, including all functions on finite records.

## The estimator

For each distinct p and q between 1 and K, average z(i+j) over 0 ≤ i < p
and 0 ≤ j < q. For equal periods use just the first p samples. The largest
index read is K+(K−1)−2 = 2K−3. Take the minimum in each row, then the
maximum of those minima. The estimator takes neither p nor ε as input.

In the row indexed by the true period, each entry is an average of accurate
block means. Every entry in that row is at least a−ε. By symmetry every
entry in the corresponding column is at most a+ε, so every row minimum
is at most a+ε. The Python implementation uses two levels of prefix sums
for O(K²) arithmetic operations and O(K) working storage.

The two lower bounds hold for arbitrary decoders. An all-zero observation
can mask either constant +ε or −ε. For the sample count, place a pulse of
height K(K−1) at residue K−2 in two periodic sequences with periods K and
K−1. Their first 2K−3 samples agree and their means are K−1 and K.
Scaling the height gives any prescribed gap. With K = 82 the first 161
readings agree and the next reading separates the two means.

## Physical scope

[OpenAI family 390 V](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Vacuum-gravitational-collapse-V-Stable-attractors-and-curvature-growth-in-vacuum-collapse-December-30-2026/build/main.tex#L3462-L3550)
motivates the periodic first-difference example. The theorem `fits_echo`
uses z(i) = a + f(i) − f(i+1) plus bounded error, where f repeats after p
sample steps. Continuous periodic variation can lose periodicity after
sampling. The manuscript's continuous estimate, its error rate, and the
underlying field equations are outside the scope of this discrete model.

The [optional EnergyLib example](../../integration/PeriodStorage.lean)
uses observed net recharge per time step. Demand and available refill are
nonnegative and repeat on the same unknown integer cycle. If estimate−ε ≥ 0,
some finite ideal storage capacity works forever. If estimate+ε < 0, none
does. Near zero this test can abstain. Sizing an individual store also
requires a bound on drawdown. The adapter imports EnergyLib's exact
`supplies_forever_iff` at revision `410ea13e1fa59706c520b8a6514f73425ff1cd76`.
It is separate from the normal dependency graph.

## Reproduction

After `lake update` and `lake exe cache get`, run from the repository root.

```sh
python3 docs/research/check-period.py
bash scripts/audit-period.sh
bash scripts/check-period-storage.sh
```

The last command fetches the specified EnergyLib revision to a temporary
directory. All three checks are independent of the OpenAI Lean distribution.
The analysis uses no priority claim.
