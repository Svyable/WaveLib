# Local fault cone · finite-horizon certificate

**Scope:** a nearest-neighbor discrete chain or cyclic bank of cells, with a specified good-state invariant. This is a finite-time bound, not a proof of perpetual reliable memory.

For each update and site, a fault event has probability at most ε. The model allows these events to be arbitrarily correlated. A site remains good if it was good, both neighbors were good, and that update has no fault. Start with all sites good.

At a readout after n updates, trace a bad site backward until a local fault. Only the following distinct depth/site positions can contain this witness:

- Line: exactly n² possible update-site pairs.
- N-cell ring: exactly ∑_{k=0}^{n−1} min(2k+1,N) possible update-site pairs (the potential geometric footprint; a particular rule may use less).

The finite weighted union bound gives probability of a bad readout at most the count times ε. For normalized probability weights, one can also cap the result at 1. The marginal caps must be supplied by a separate model, measurement, or independently proved result; this calculator/example alone does not establish them.

## Example: three updates on a two-cell ring

```text
backward depth      distinct sites          width
0                   0                       1
1                   0, 1                    2
2                   0, 1                    2
total                                       5
```

At ε = 0.01:

| Geometry | Potential updates | Union-bound cap |
|---|---:|---:|
| Unwrapped line | 9 | 9% |
| Ring, coarse Nn | 6 | 6% |
| Ring, exact layer count | 5 | 5% |

Wrapping prevents counting the same local fault twice in a given update. This is not a claim that the underlying hardware or algorithm is automatically safe.

For eight updates with five ring cells, exact widths are 1,3,5,5,5,5,5,5: count 34. At a 0.1% marginal cap, the exact geometric union bound is 3.4%, versus 4% using the rectangular cap and 6.4% using the line cap.

The finite-time bound can be attained: at depth two on the line, four equally likely histories each contain exactly one fault at a different position in the cone. Failure propagates by local OR. Each fault marginal is 1/4 and the target is bad in every history. On the one-cell ring, two disjoint fault times each of mass 1/2 attain the corresponding exact bound. Dropping the noiseless closure premise invalidates the result, even with no faults.

## Source and proof

- Original mathematical source: Peter Gács, *Reliable cellular automata with self-organization*, [arXiv:math/0003117v2](https://arxiv.org/abs/math/0003117v2).
- Andy Walters's AI-assisted formal proof, [Paper/Cone.lean at exact donor pin](https://github.com/andywalters47/reliable-memory/blob/b768293bce3a15d01b15ca559da3ab2be9e4be51/Paper/Cone.lean), blob 906769d7917f05bb806629d1dfca101ac9404ba5. CC0 source file; donor's specific Apache-2.0 exception does not apply to this file.
- Native WaveLib adapter: [LocalNoiseCone.lean](https://github.com/Svyable/WaveLib/blob/a9673aba62c63aa74373a3efa5d0baa9cdc10420/WaveLib/LocalNoiseCone.lean).
- [Finite controls](https://github.com/Svyable/WaveLib/blob/a9673aba62c63aa74373a3efa5d0baa9cdc10420/WaveLib/LocalNoiseConeRegression.lean).
- [Exact-head proof gate](https://github.com/Svyable/WaveLib/actions/runs/52610814521): 2,535 build jobs, warning-fatal both new modules, 26/26 named audits use only standard Lean axioms, fresh transitive kernel replay passed.
- Independent integer checks: 6,581 exact footprint tests, including all positive N≤80 and 0≤n≤80, and line horizons 0≤n≤100. These corroborate the algebra but are not substitutes for the proof. Replay with `python3 docs/research/check-fault-cone.py`.

The source uses arbitrary finite nonnegative weights, no added donor dependency, only pinned Mathlib. The donor's conditional-noise model and full reliable-memory construction are not imported or claimed. This example has no hardware, empirical failure-rate, or clinical safety promise.
