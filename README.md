<!-- SPDX-License-Identifier: CC0-1.0 -->
# WaveLib

Exact mathematical foundations for discrete digital signal processing in Lean 4.

**First theorem:** the scalar rational recurrence `y[n+1] = a*y[n] + x[n]` with `|a| < 1`, inputs bounded by `M`, and initial state inside the invariant interval has `|y[n]| ≤ M/(1−|a|)` at every natural sample index. For zero initial state, nonnegative gain `g` satisfying `g*M ≤ 1−|a|` keeps the exact output samples in [−1,1].

- [Lean source](WaveLib/OnePole.lean)
- [Silent waveform experiment](docs/index.html)
- [Verification workflow](.github/workflows/lean.yml)
- [Roadmap](ROADMAP.md) · [Contributing](CONTRIBUTING.md)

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

Ten mathematical families are defined under `WaveLib/Seed/`: sampling, original analytic waveforms, finite signal metrics, FIR, IIR, frequency, spectrum/windows, quantization, channels, and cascade verification. The [task catalog](https://svyable.github.io/WaveLib/tasks/) maps W001–W100 to actual definitions, explicit proof goals, prerequisite tasks, domain conditions and acceptance tests. All 100 seed definitions have named axiom audits and independent module replays at the pinned seed snapshot. These tasks remain open; the definition and its proof goal are distinct. Historical mathematical sources are retrieval handles, not claims of new proofs. No audio is generated. See [machine-readable tasks](docs/tasks.json).

## Certification boundary

WaveLib reasons about exact rational sequences. The one-pole theorem is not a statement about roundoff, emitted DSP code, saturation, analog reconstruction, intersample peaks, or a specific Faust graph. The JavaScript display is an illustrative model, not a certified execution engine. No sound or music is generated.

Faust Libraries already has an experimental [formal certification pipeline](https://faustlibraries.grame.fr/contributing/#formal-certification-experimental-work-in-progress) for exported signal graphs, including exact-rational stability checks for recognized constant linear recursions of order up to two and index bounds. WaveLib studies complementary mathematical specifications and portable proof interfaces. No Faust code is imported here; translation/certification integration is a future task, not completed.

## License

[LibLicense covenant](LIBLICENSE.md): original code under [0BSD](LICENSE); original documentation and data dedicated under [CC0-1.0](https://creativecommons.org/publicdomain/zero/1.0/legalcode.en). Previous MIT grants remain valid.
