<!-- SPDX-License-Identifier: CC0-1.0 -->
# WaveLib

Exact mathematical foundations for discrete digital signal processing in Lean 4.

**First theorem:** the scalar rational recurrence `y[n+1] = a*y[n] + x[n]` with `|a| < 1`, inputs bounded by `M`, and initial state inside the invariant interval has `|y[n]| ≤ M/(1−|a|)` at every natural sample index. For zero initial state, nonnegative gain `g` satisfying `g*M ≤ 1−|a|` keeps the exact output samples in [−1,1].

- [Lean source](WaveLib/OnePole.lean)
- [Silent waveform experiment](docs/index.html)
- [Verification workflow](.github/workflows/lean.yml)
- [Roadmap](ROADMAP.md) · [Contributing](CONTRIBUTING.md)

## Five research programs

[Run the five experiments](https://svyable.github.io/WaveLib/programs/) · [Results, assumptions and replay commands](docs/research/five-programs.md)

| Program | Result |
| --- | --- |
| [Compressed sensing](WaveLib/Seed/SparseRecovery.lean) | The exact minimum is min(N, 2s) real linear readings. Power moments attain it. |
| [Haar wavelets](WaveLib/Seed/Haar.lean) | Perfect reconstruction, sharp depth-dependent threshold loss and global optimality for a weighted penalty. |
| [Adaptive design](WaveLib/Seed/BinaryDesign.lean) | Ordered comparisons attain the sharp exponential gap. [XOR-closed codes](WaveLib/Seed/ConflictAnchors.lean) gain nothing from adapting coordinate reads. |
| [Decision compression](WaveLib/Seed/DecisionCompression.lean) | A deterministic report is sufficient exactly when it preserves the relevant distinctions. The [pinned MathEconLib adapter](integration/DecisionBridge.lean) connects this to garbling and decision value. |
| [Averages in correlated noise](integration/CorrelatedNoise.lean) | When noise correlation decays convexly with lag, the best unit-gain average of a constant level has no negative tap. Correlations 3, 2, 0 show that convexity is needed: the best taps are 1, −1, 1. The adapter imports a pinned MathFinLib theorem about trading costs. |
| [Averages in smooth noise](integration/SmoothNoise.lean) | When noise correlation starts flat, like a Gaussian, adding independent reading error does not help in general: at every error level some reading times make the only best unit-gain average subtract a reading. With evenly spaced readings over a fixed window this happens at every sampling rate above one that grows at most linearly with the error variance, if the correlation falls strictly after lag zero. The adapter imports pinned MathFinLib theorems about transaction costs; the question is Deep and Rachev's ([arXiv 2612.01403](https://arxiv.org/abs/2612.01403)). |
| [Noisy phase unwrapping](WaveLib/Sampling/Unwrap.lean) | Wrapped readings of a signal can be unwrapped with bounded error exactly when twice the largest step plus four times the reading error is less than one period. Below that limit the best error is known at every sample. [Application](WaveLib/Sampling/ToneFrequency.lean): the exact best frequency error for a steady tone. |
| [Lost turns above the limit](WaveLib/Sampling/SlipRate.lean) | At or above that limit no decoder can keep up, and the error of the best one grows at an exact rate: a closed formula gives the fraction of a period lost per sample, within half a period at every sample. |
| [Unwrapping over a network](WaveLib/Sampling/UnwrapNetwork.lean) | In an image, an antenna array or a grid read within an eighth of a period, a difference between two places can be recovered from the wrapped readings exactly when they are joined by links whose step bound meets the noise limit. The other links do not help in the worst case, and the same rule says how far apart sensors may be. [Exact check](integration/check_network_unwrapping.py). |
| [Error between the parts of a network](WaveLib/Sampling/NetworkError.lean) | Where no such links join two places, the best guaranteed error is still known exactly: a shortest path computation in which each link acts by a map instead of adding a length. Several routes together can beat each one alone. [Exact check](integration/check_network_error.py). |
| [Networks with bad links](WaveLib/Sampling/FaultyLinks.lean) | If up to k readings of differences are badly wrong and nobody knows which, the best guaranteed error between two places is the largest distance left after any 2k links are deleted. So not knowing which links are bad costs exactly twice as many lost links. With all pairs among n points compared, k bad readings can be repaired exactly when n is at least 2k + 2. 2k + 1 routes that share no link are always enough. [Exact check](integration/check_faulty_links.py). |
| [Best possible measurement error](WaveLib/Recovery/WeightedSum.lean) | For a linear quantity read through linear measurements with errors, no procedure gives a better worst-case guarantee than a weighted sum of the readings plus a constant, whatever convex set of prior knowledge is used. When each instrument has its own error bound, at most as many readings matter as there are unknowns. The theorem is classical (Smolyak 1965, Micchelli and Rivlin 1977, Sukharev 1986); this is a reusable Lean version of it. [Exact control](integration/check_weighted_sum.py) |
| [Readings that may be badly wrong](WaveLib/Recovery/BadReadings.lean) | If up to k readings of any linear measurement may show anything and nobody knows which, the best guaranteed error for a linear quantity is the largest one left after any 2k readings are deleted, for any convex set of prior knowledge and an error bound per instrument. And while a weighted sum is as good as any procedure when no reading is bad, with a single possibly bad reading every weighted sum that uses a reading at all can be wrong by any amount. [Exact control](integration/check_bad_readings.py) |
| [Smooth-history forecast horizon](WaveLib/Forecasting/SmoothHorizon.lean) | Exact minimax error Lh for every smooth signed continuation of a zero past with global derivative cap L; all boundary jets can agree yet futures approach ±Lh. Without the cap there is no finite uniform error. [Scope and focused replay receipt](docs/research/smooth-horizon.md). |
| [Choosing between two options from readings](WaveLib/Recovery/Decision.lean) | One option is better than another by an unknown amount, seen only through linear readings with errors. If the known states lie symmetrically about one where the options are equally good, the least worst-case regret is exactly half the best measurement error when the whole can be split between them, and all of it when it cannot. A weighted sum of the readings, cut off at 0 and 1, gives the best split. [Exact control](integration/check_decision.py) |
| [Repeat only when readings disagree](WaveLib/Recovery/Repeat.lean) | Quantities are read one at a time, good readings are off by at most ε, and up to k readings of each may show anything. To know each within 2ε, read until k + 1 readings agree: k + 1 readings, plus one for each that was wrong, and no adaptive plan with any finite guarantee does better. For any guarantee below 2ε the saving is gone: 2k + 1 readings each, even when all are good. Below ε no number of readings is enough. When the k wrong readings are shared by m quantities, the exact counts are m(k + 1) + k and m(2k + 1). [Exact control](integration/check_repeat.py) |
| [How many sensors a slowly varying quantity needs](WaveLib/Recovery/SensorSpacing.lean) | A quantity changes by at most L per unit of distance, sensors read it within ε, and up to k of them may show anything. It is known everywhere within C if and only if every point has 2k + 1 sensors within (C − ε)/L. On a line of length T this takes exactly (2k + 1)⌈LT/(2(C − ε))⌉ sensors, so 2k + 1 at each place is as good as any layout. On a closed loop ⌈(2k + 1)LT/(2(C − ε))⌉ evenly spaced ones are enough, which can be fewer. At C = ε no finite number is enough. [Exact control](integration/check_sensor_spacing.py) |
| [How well an instrument with an unknown curve can be calibrated](WaveLib/Recovery/Calibration.lean) | The answer f rises by at least m and at most M per unit, and nothing else is known about its shape. Known standards are read within e, an unknown input in [0, T] within d, and up to k readings of standards may be anything. The input is found within C if and only if every point of [C, T − C] has 2k + 1 standards within ((M + m)C − 2(e + d))/(M − m), provided e + d ≤ mC; below that no standards help. So the fewest standards and the best error with n standards are exact formulas. [Exact control](integration/check_calibration.py) |
| [DSP compilation](WaveLib/Seed/GraphCompiler.lean) | Stack instructions preserve all outputs, register updates and the one-pole bound under exact rational semantics. |

## Quick start

Install Lean with Elan, then run:

```sh
lake update
lake exe cache get
lake build
lake env lean -DwarningAsError=true WaveLib/OnePole.lean
lake env leanchecker --verbose WaveLib.OnePole
node --test docs/model.test.mjs
python3 -m http.server 8000
```

Open http://localhost:8000/docs/ for the silent illustration. Lean is pinned to 4.36.0 and the Mathlib dependency to an immutable Git commit. Numerical checks and the plot are separate from exact proof verification.

## Community seed: 100 definitions and 100 proposed proof tasks

Ten mathematical families are defined under `WaveLib/Seed/`: sampling, original analytic waveforms, finite signal metrics, FIR, IIR, frequency, spectrum/windows, quantization, channels, and cascade verification. The [task catalog](https://svyable.github.io/WaveLib/tasks/) maps W001–W100 to actual definitions, explicit proof goals, prerequisite tasks, domain conditions and acceptance tests. All 100 seed definitions have named axiom audits and independent module replays at the pinned seed snapshot. The raw seed retains all 100 open labels for historical stability; the live catalog overlays verified status only where a mapped theorem has a matching named receipt. Open is receipt status, not availability: search for existing source, open PRs and issues before claiming a task. Start with the [contributor guide](CONTRIBUTING.md) and a suitable starter, intermediate, advanced or no-install practitioner path. Historical mathematical sources are retrieval handles, not claims of new proofs. No audio is generated. See [machine-readable tasks](docs/tasks.json).

## Finite signal recovery

- [Multirate sampling](WaveLib/Seed/Multirate.lean) proves the W001–W010 clock and sequence identities, reconstructs from all phases, and gives a worst-case pointwise error with missing or noisy phases.
- [Energy and estimation](WaveLib/Seed/EnergyBounds.lean) treats W021–W030, including the integer peak gap, exact least-squares loss and the equality cases of Cauchy–Schwarz.
- [Spectral bounds](WaveLib/Seed/SpectralBounds.lean) treats W055, W067, W069 and W070. The centroid of a nonzero spectrum stays in the frequency interval containing its active bins. Equality characterizes support at an endpoint.

- [Window gains](WaveLib/Seed/WindowBounds.lean) covers W061–W066. The gap between energy gain and squared coherent gain equals the mean squared deviation of the weights.
- [Affine pilot fitting](WaveLib/Seed/AffineRecovery.lean) computes the exact gain uncertainty when an unknown constant offset and energy-bounded noise contaminate a known template.
- [Fourier recovery](WaveLib/Seed/SpectralRecovery.lean) and [adaptive queries](WaveLib/Seed/AdaptiveRecovery.lean) give a worst-case design rule for incomplete spectra. See [the derivation and example](docs/research/recovery.md).

The modules use the seed definitions. Import `WaveLib` for the complete interface. The task board shows a solution only after a matching named verification receipt is registered.

## Native Fourier bridge (W068)

The existing finite DFT and inverse definitions are identified with Mathlib's bundled
`ZMod.dft` at the same immutable Mathlib pin. For every positive length,
round-trip reconstruction is exact in both directions, and unnormalized spectral
energy equals N times sample energy (Parseval). Applying the forward sign twice
instead of using the inverse reverses the sample indices, which is false as an
inverse already at N=3. No extra package dependency is introduced.

[Lean source](WaveLib/Seed/NativeFourier.lean) · [Mathlib Fourier source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/ZMod.lean).
These are exact complex finite-array statements, not a guarantee for floating-point FFT
implementations, physical signal reconstruction, or a recording.

## Certification boundary

The one-pole bound covers the exact rational recurrence and its compiled WaveLib bytecode under the specified interpreter. Floating-point roundoff, native code, saturation, analog reconstruction, intersample peaks and Faust graphs remain outside this guarantee. Browser simulations illustrate the mathematics silently.

Faust Libraries already has an experimental [formal certification pipeline](https://faustlibraries.grame.fr/contributing/#formal-certification-experimental-work-in-progress) for exported signal graphs, including exact-rational stability checks for recognized constant linear recursions of order up to two and index bounds. WaveLib studies complementary mathematical specifications and portable proof interfaces. No Faust code is imported here; translation/certification integration is a future task, not completed.

## License

[LibLicense covenant](LIBLICENSE.md): original code under [0BSD](LICENSE); original documentation and data dedicated under [CC0-1.0](https://creativecommons.org/publicdomain/zero/1.0/legalcode.en). Previous MIT grants remain valid.
