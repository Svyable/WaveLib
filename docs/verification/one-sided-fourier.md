# Real-input one-sided Fourier energy — local proof receipt

Status: compiled and audited; independent module replay pending. This is a held follow-up, not a hosted CI receipt or a task-closure claim.

- Parent: WaveLib #3 receipt head [00f521b06e70dd052050071ae0476189c2f010b6](https://github.com/Svyable/WaveLib/commit/00f521b06e70dd052050071ae0476189c2f010b6).
- New Lean source: `WaveLib/Seed/OneSidedFourier.lean`, Git blob `b678e62768b998d7e33bb60547a3d178f1b45db4`, SHA-256 `7cb7dbde5b684b0168f2cc290f703314c360f4e4a76b0d71f9a476ef45bbd490`.
- Lean 4.36.0; Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; all six previously compiled native WaveLib dependency source blobs compared exactly against the parent head.
- New source compiled directly with `lean -DwarningAsError=true -o ... -i ... WaveLib/Seed/OneSidedFourier.lean`: exit 0, empty warning/error log.
- A separate importing file used `#print axioms` for all 22 public declarations (16 theorems and 6 definitions). All 22 reports were present and the union of axioms was `{propext, Classical.choice, Quot.sound}`. Audit-log SHA-256: `f8c6a20654940e904e81005253ccb158c42b28a953a61275c84be42838aa279d`.
- No sorry, admit, native_decide, or custom axiom declarations in the new source.
- Independent replay was launched with `leanchecker --verbose WaveLib.Seed.OneSidedFourier` after the audit. The executor disconnected before returning a terminal result; reconnecting found the prior workspace gone. **No replay success is claimed.** No hosted run was requested.

## Mathematical scope

For (N>0), full unnormalized real-input DFT energy is the sum of squared magnitudes at the retained indices (0,ldots,lfloor N/2floor), weighted once at DC and Nyquist when present, and twice elsewhere. The compact readout API accepts precisely `Fin (N / 2 + 1) → ℝ`. Dividing the weighted sum by (N) gives total sample energy. No floating-point or audio hardware claim.

The checked controls distinguish (N=4) and (N=5) impulses, despite both having three retained bins (energies 4 versus 5), verify (N=1), and distinguish two raw unweighted half sums of 4 at (N=4) (weighted totals 4 and 8). The latter vectors also correspond to real signals ((1/2,1/2,1/2,1/2)) and ((1,0,-1,0)), checked independently by exact Gaussian-rational arithmetic; the Lean counterexample itself specifies the squared-spectrum vectors. Independent integer enumeration covered 16,384 mirror-invariant spectra at sizes 1–256; weighted identity passed in all cases and the unweighted sum was wrong in 16,256 cases. These are supplemental arithmetic controls, not kernel proofs or empirical evidence.

## Audited declarations

- `def WaveLib.Spectrum.mirrorBin`
- `theorem WaveLib.Spectrum.dftBin_real_conj`
- `theorem WaveLib.Spectrum.mirrorBin_involutive`
- `theorem WaveLib.Spectrum.mirrorBin_val`
- `theorem WaveLib.Spectrum.mirrorBin_dc`
- `def WaveLib.Spectrum.oneSidedBins`
- `def WaveLib.Spectrum.oneSidedWeight`
- `def WaveLib.Spectrum.oneSidedEnergy`
- `theorem WaveLib.Spectrum.sum_eq_oneSidedEnergy`
- `theorem WaveLib.Spectrum.oneSided_parseval`
- `def WaveLib.Spectrum.storedBin`
- `def WaveLib.Spectrum.readoutEnergy`
- `theorem WaveLib.Spectrum.oneSidedEnergy_eq_readout`
- `theorem WaveLib.Spectrum.readout_parseval`
- `theorem WaveLib.Spectrum.readout_sample_energy`
- `theorem WaveLib.Spectrum.same_stored_count`
- `theorem WaveLib.Spectrum.impulse_dft`
- `theorem WaveLib.Spectrum.oneSided_one`
- `theorem WaveLib.Spectrum.oneSided_four`
- `theorem WaveLib.Spectrum.oneSided_five`
- `theorem WaveLib.Spectrum.impulse_count_ambiguity`
- `theorem WaveLib.Spectrum.raw_half_sum_ambiguity`

## Reproduction after prerequisite integration

Run the normal pinned dependency setup, then `lake build WaveLib.Seed.OneSidedFourier`, `lake env lean -DwarningAsError=true WaveLib/Seed/OneSidedFourier.lean`, and `lake env leanchecker --verbose WaveLib.Seed.OneSidedFourier`. Audit the above names from an importing file. Do not mark the new result hosted-green or update generated proof receipts until actual verification finishes.

AI-assisted proof and code; reuses the existing WaveLib native DFT bridge and Mathlib's bundled DFT. No copyright-protected music or original-mathematics priority claim.
