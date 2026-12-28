# Overlap-save donor audit and candidate verification boundary

**Status: uncompiled candidate, not a verified contribution.** The execution environment reset; no Lean compilation, axiom audit, independent replay or hosted workflow is claimed for this new file. No donor build/replay is claimed either. The candidate changes no existing PR and no main branch; one ordinary draft PR workflow is configured for the exact source and its 13 named declarations.

Candidate source: `WaveLib/FIR/OverlapSave.lean`, exact Git blob `b0c5df9c267f57e7e38909d03dd5c6a330ed97be`.

## Motivation and credited sources

1. [Michael Jancsy, ConjureDSPLib, exact pinned revision 88f8ac18](https://github.com/michaeljancsy/ConjureDSPLib/tree/88f8ac18fc9c5294af2eb39686f107ade7515f47), Apache-2.0 ([license](https://github.com/michaeljancsy/ConjureDSPLib/blob/88f8ac18fc9c5294af2eb39686f107ade7515f47/LICENSE-APACHE)).
   - [Convolution/Exact.lean](https://github.com/michaeljancsy/ConjureDSPLib/blob/88f8ac18fc9c5294af2eb39686f107ade7515f47/proofs/ConjureDSPLib/Convolution/Exact.lean), blob `11afd1322256e42625e2f8f5107c038def5f121a`: `circular_real_partition`, `sum_partitions`, and `filterOut_real_eq_convolution`. The exact partition calculation uses the retained second half of a (2B)-sample frame; the full transform theorem needs an exact trig table, normalization, positive partition count and finite filter support.
   - [Convolution/TwoStageExact.lean](https://github.com/michaeljancsy/ConjureDSPLib/blob/88f8ac18fc9c5294af2eb39686f107ade7515f47/proofs/ConjureDSPLib/Convolution/TwoStageExact.lean), blob `5ecf0aacde43df9b6e7e3f085068f7b79e769055`: `convolution_real_split` and `output_real_eq_convolution`; exact arithmetic and stated transform assumptions.
   - [Convolution/TwoStageF64.lean](https://github.com/michaeljancsy/ConjureDSPLib/blob/88f8ac18fc9c5294af2eb39686f107ade7515f47/proofs/ConjureDSPLib/Convolution/TwoStageF64.lean), blob `4881946ff30935ef65d0dcf5d33bbe582467e831`: `process_two_stage_f64_calls` is a translated state/operation spec, with successful-call, reset and buffer-size assumptions. The repository explicitly does **not** give a rounded two-stage output error bound. Its [proof assumptions](https://github.com/michaeljancsy/ConjureDSPLib/blob/88f8ac18fc9c5294af2eb39686f107ade7515f47/proofs/README.md#what-is-assumed-not-proved) include faithful Charon/Aeneas translation and stated float/libm model boundaries. None are imported or discharged here.
2. [alok/lean-fftw, 9ff6a9f](https://github.com/alok/lean-fftw/tree/9ff6a9f31ac7e5ae17fd988ad45fbc3db1eee283), MIT ([license](https://github.com/alok/lean-fftw/blob/9ff6a9f31ac7e5ae17fd988ad45fbc3db1eee283/LICENSE)). Its [Spec/DFT.lean](https://github.com/alok/lean-fftw/blob/9ff6a9f31ac7e5ae17fd988ad45fbc3db1eee283/LeanFFTW/Spec/DFT.lean) proves agreement with Mathlib ZMod DFT, already the seam of WaveLib #3; its [FloatError.lean](https://github.com/alok/lean-fftw/blob/9ff6a9f31ac7e5ae17fd988ad45fbc3db1eee283/LeanFFTW/Proof/FloatError.lean) `stockhamWith_float_error_dft` and `refTransform_error_depth` require finite intermediate slots and bounds for constants/twiddles (and specified sizes/inputs). These are not unconditional device guarantees. They motivate conditional backend error inputs, not a claim that the new theorem establishes the FFT backend.
3. [flakeman/signal-processing-fir2-bibo, 94fb7372](https://github.com/flakeman/signal-processing-fir2-bibo/tree/94fb7372c0211ad8db4167796fa43399bf1bfebf), [Module/Proof.lean](https://github.com/flakeman/signal-processing-fir2-bibo/blob/94fb7372c0211ad8db4167796fa43399bf1bfebf/Module/Proof.lean) `fir2_bibo_and_linear_e2e`: two-tap linearity, DC gain and BIBO bound. No license file found in the pinned tree. Its peak bound overlaps WaveLib #4 W033, so no code or theorem duplication from this source.

The new original 0BSD candidate is inspired by the first donor's mathematical block alignment, with independent finite-index proof structure and no donor code, assets, external package or required dependency. It imports only `WaveLib.Seed.FIR` and uses native `Sampling.delay` and `FIR.tapOutput`. These are the exact WaveLib main definitions at parent [6c05af77](https://github.com/Svyable/WaveLib/commit/6c05af77b769ebc823289f80aa84c5c7a437b212).

## Proposed native contract

- The second half of the circular block is exactly the zero-padded causal B-tap FIR, for any positive natural B, not just powers of two.
- At output block j, partition p uses input block j−p when p≤j, and contributes zero otherwise.
- Summing P partitions realizes the native P·B-tap FIR at the original output time.
- Conditional implementation error for active circular partitions adds only their provided per-sample bounds. A separate final accumulation allowance is explicit.
- One impulse response and a first-half wrap falsifier are proposed Lean regression witnesses. The first half cannot be treated as retained samples.

No guarantee of FFT correctness, Rust implementation equivalence, IEEE-754 arithmetic, finite results, CPU runtime or actual latency is inferred without further implementation proofs. “Exact at the original output time” describes sample indices, not scheduling or device deadlines.

## Independent arithmetic controls

Using original synthetic signed integer data (no music), B=1…12, P=0…5, 24 deterministic random profiles per pair, output blocks 0…8:

- 1,728 generated filter/input profiles, including 288 empty-filter profiles and 1,152 non-power-of-two-width profiles.
- 101,088 retained assembled samples agreed with direct causal FIR.
- 252,720 active/future partition comparisons, including 37,440 explicitly zero future-partition checks.
- 101,088 active-budget and accumulation-error inequalities checked.
- The first-half counterexample and the two-block impulse are simple exact regression inputs.

These calculations test the mathematical formulas and alignment; they do not replace Lean's kernel, donor replay, or a floating-point error proof.

## Verification remaining

Compile the exact candidate against WaveLib's pinned Lean/Mathlib dependencies, warning-fatal. Audit each new definition/theorem for only standard axioms, replay the target module independently, and then record actual evidence before proposing review or publishing a task-completion receipt. Keep the draft unmerged until actual warning-fatal compilation, 13 named audits and a fresh independent replay pass. No verified task status is generated.
