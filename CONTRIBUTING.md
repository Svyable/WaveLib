<!-- SPDX-License-Identifier: CC0-1.0 -->
# Contributing

One mathematical mechanism per pull request. Use the shared sequence model and preserve theorem hypotheses. Include an exact statement, a useful downstream example, and a counterexample or documented boundary when a hypothesis is essential.

Verify all proposed Lean changes at their exact commit:
- `lake build` and direct warning-fatal Lean compilation
- no sorrys, admits, unchecked evaluation axioms, or new axioms
- named standard-only axiom audit
- independent `leanchecker` replay

Keep reference arithmetic and display code separate from statements about actual DSP execution. A floating-point test is not a universal theorem. Any compiler, sampling, or roundoff bridge must be stated and proved explicitly before claiming certification. Credit sources and check code licenses before any adaptation.

For the interactive example, run `node --test docs/model.test.mjs`, serve `docs/`, and exercise the default settings, signed coefficient, zero amplitude, and an out-of-bound gain. Keep the waveform silent; audio assets are not required.

Disclose substantial AI assistance. Keep descriptions accurate and reviewable. Follow [LibLicense](LIBLICENSE.md): original code 0BSD, original docs/data CC0-1.0. Third-party rights remain unaffected.
