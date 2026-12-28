<!-- SPDX-License-Identifier: CC0-1.0 -->
# WaveLib roadmap

The initial target is exact rational sample arithmetic. Each next gate should consume existing theorems rather than duplicate DSP toolchains.

| Layer | Planned mechanism | Acceptance test |
|---|---|---|
| One-pole | Invariant interval and peak envelope | Exact Lean proof for all samples; gain certificate and reference regression |
| FIR | Finite convolution | `ℓ∞` gain bounded by sum of absolute taps, exact attaining sign input; empty taps |
| IIR | Cascading and second-order state-space bounds | Compose invariant sets, reject unstable and unrecognized cases |
| Arithmetic | Explicit floating-point error | Stable propagation of local roundoff, overflow and saturation hypotheses |
| Physical output | Sampling and reconstruction | Separate exact sample bound from intersample and analog output guarantees |
| Faust bridge | Translation to exported signal graphs | Recognize a minimal graph and prove semantics correspond to WaveLib's recurrence; match graph revisions and exact represented coefficients |

Faust's [existing experimental formal certification](https://faustlibraries.grame.fr/contributing/#formal-certification-experimental-work-in-progress) already validates recognized constant first-/second-order recursions and table indices in Lean 4. The integration should reuse their exported graph and certification contract, not replace their generator or repeat their Jury criterion. Their proof boundary (exact represented coefficients and graph semantics, not emitted floating-point code) is also ours until an actual bridge is verified.
