<!-- SPDX-License-Identifier: CC0-1.0 -->
# Rate-limited measurement filters and sample-clock error

Cohort targets: `WaveLib:bounded-slew-fir` and
`WaveLib:finite-clock-interp`. Base pinned to
`0a196e9105e9ad377964d272525d2652c6bf71e4` (overlap-save #12 merged).
This proof candidate is separate from held FIR #4's independent-sample
peak, and from the merged clipping/quantization Chain Desk. No audio or
protected music is used. Original 0BSD code, CC0 documentation. AI-assisted
under Sven Hardy Benson; human review remains required.

## Statements

For each fixed causal FIR output n, m=min(K,n+1) naturally available
samples are enough. Number them by lag i, current sample first.
The feasible set of real y in R^m is the compact symmetric polytope
`-B≤y_i≤B`, `-S≤y_(i+1)-y_i≤S`. Maximize the linear sum of active
tap coefficients times y. Define all samples outside the lag window by
the corresponding nearest endpoint; the original amplitude and adjacent
slew bounds remain true. The positive linear objective maximum is the
exact absolute peak on arbitrary natural-time inputs. The theorem
`tapOutput_exact_slew_peak` produces both a maximizing lag vector and
a globally admissible realizing signal, including K=0. This is an
existence/certificate theorem, not a numerical LP solver or an LP
duality result.

Direct minus delayed path: before delay d begins the radius is B.
At n≥d the exact radius is min(2B,dS), attained by a ramp starting at
n−d and clipped at ±B. Signed amplification g scales by |g|.
For general filters a directly checkable upper bound is
`|DC| B + ∑ |h_i| differenceRadius B S i n`; it need not be exact.
The native zero-DC specialization uses only the difference terms.
Example taps (1,0,0,−1), B=1, S=1/4, n=3: exact peak 3/4 rather than 2.
At n=1 constant full-scale input with S=0 produces 1; forgetting startup
would incorrectly predict zero. The unrestricted sign-aligned witness
produces 2 but violates the slew premise.

For clock positions (n,α), α∈[0,1], the native linear hold at physical
time nT+Tα is globally Lipschitz with constant S/T, for T>0.
`linearHold_jitter_bound` bounds the amplitude difference by
(S/T)Δt over any number of intervals. A linear ramp attains equality;
no amplitude constraint is needed for that clock-specific theorem.
For T=10 ms, S=0.2 amplitude/sample, positions (2,1/4) and (7,3/4),
the total 55 ms separation yields amplitude difference 1.1.
Without bounded slew, even a 1 ms mistake can produce arbitrarily large
errors. This is exact piecewise linear interpolation only, not a claim
about analog, bandlimited or floating-point hardware.

## Independent finite controls

`node scripts/check-slew.mjs`: 2,100 LP/finite-prefix objective comparisons,
16,016 feasible lag vectors and constant extensions, 40,992 feasible
prefixes, 420 two-tap comparisons (240 startup), 204,960 centered-bound
checks, 4,754,225 quarter-sample clock comparisons. All passed in an
independent JS evaluation using exact small integers; 41 strictly smaller
rate-limited radii than unrestricted sign-aligned witness. This is a
supplemental finite test, not universal proof.

## Verification boundary

At source authoring, local executor is unavailable. The dedicated exact-head
workflow is required to compile the actual native umbrella, directly check
all three new modules with warnings fatal, audit the 48 new declarations
(37 theorems and 11 definitions) using the standard axioms only, and
freshly replay each new module. No theorem claim until those gates pass.
No change to the 100 original tasks, no fake receipts or score claims.

First native run 52431812639 confirmed the pinned Mathlib closure and all
integer-grid tests but stopped at shared Sampling/Slew: lexical spacing
around absolute-value multiplication, additive commutation, and redundant
field-simp tactic. These were repaired without changing mathematical
statements. A direct independent exact-head gate is still required.

Second native run 52432350681 built the complete Sampling/Slew module.
FIR/Slew reached two elaboration errors only: cardinal positivity for
an existing Fin coordinate, and IsMaxOn membership versus its
pointwise propositional form. The next scoped repair uses the coordinate's
actual isLt and an explicit optimality inequality. The new theorem
statements and their domains remain unchanged.

Third native run 52432747095 built both proof-bearing modules and the
native WaveLib umbrella without warnings in the new source. Only one
regression elaboration remained: the Fin four-tap expression uses condition
2<n while the native lag-three delay writes 3≤n. The final correction
splits on these definitionally equivalent natural-number guards.
