# One-sided Fourier: narrow import rescue

This held child is based on the original one-sided Fourier research commit [99805eeb](https://github.com/Svyable/WaveLib/tree/99805eeb9f0b018b4e1ddaf330aaf9172163d1b7). It changes **import lines only** in nine existing Lean files. The declarations, proof bodies, examples and comments remain byte-identical. The original `WaveLib.lean` umbrella and `WaveLib/Seed/Regression.lean` are unchanged.

The previously held source had warning-fatal compilation and standard-only named audits, but two target-replay attempts stalled. With explicit native imports the actual same one-sided Fourier proof has now completed an official independent target replay, without changing any mathematical statement or proof.

## Verification

- Lean 4.36.0; Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, the same native package pin. Existing verified shared cache reused. No new dependency.
- All 13 original native modules, the actual public `WaveLib` umbrella, and the original Regression smoke tests (10 examples) compiled in dependency order with `lean -DwarningAsError=true`. This includes the existing OnePole proof and native Fourier inversion/Parseval module.
- The original leaf client and public-umbrella version independently compiled warning-fatal with 22 named standard-only axiom reports each.
- `leanchecker -v WaveLib.Seed.OneSidedFourier` independently exited 0. [Actual replay log](replay.log).
- OneSidedFourier source Git blob b10376b5a4ea6a7bea172f6f97f8092281ee8394, byte SHA256 4665683010b2ff21951ba15e7cd0bcab9a9305192d71ad91dac0f156bb8610b2; its original import-stripped bytes have SHA256 78d34bbdc2182b3bc0b4b848afa8f4efd1e4ff17f8d49d9076f45085b2f63ee4. No proof admission tokens in the native and one-sided Fourier source. [All module hashes, including old/new blob identifiers and import-stripped SHA256](source-blobs.tsv).
- Actual [leaf audit](leaf-axioms.log), [umbrella audit](umbrella-axioms.log), and copyable [leaf](Audit.lean.txt) / [public](PublicAudit.lean.txt) clients.

The key results are the original real DFT conjugate pairing, exact DC/Nyquist weight and compact readout identity, exact Parseval normalization and equal raw half-spectrum counterexamples. No new mathematics is claimed. The isolated import migration is a review candidate, not yet merged. Removing blanket public Mathlib imports can affect downstream clients depending on accidental re-exports; the native umbrella and existing smoke tests passed, but arbitrary external clients and other active branches were not tested. No hosted CI, no Lake-wide dependency resolution, no task-status change, and no modifications to the historical one-sided, native Fourier PR, or separate Metrics import branch.

## Reproduction after dependencies are available

With the pinned toolchain and package cache, build these modules in the recorded dependency order: Sampling, Metrics, FIR, Frequency, Spectrum, NativeFourier, OneSidedFourier; then OnePole, Waveforms, Recurrence, Quantization, Channels, Verification, WaveLib and Regression. Run the two audit clients and independent target replay. The actual verification used direct Lean commands over this exact source snapshot and existing artifacts. Full native Lake/hosted verification is a future gate.
