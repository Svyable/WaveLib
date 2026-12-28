<!-- SPDX-License-Identifier: CC0-1.0 -->
# Start here

1. Read the recurrence and invariant-interval theorem in [OnePole.lean](WaveLib/OnePole.lean).
2. Run `lake update && lake exe cache get && lake build`.
3. Replay the exported theorem module with `lake env leanchecker --verbose WaveLib.OnePole`.
4. Try the silent waveform in [docs](docs/index.html). The slider values are represented as integer hundredths for the exact gain-condition check; the plotted recurrence uses JavaScript numbers.
5. Pick one independent mechanism from the [roadmap](ROADMAP.md). Keep the mathematical scope and verification evidence explicit.
