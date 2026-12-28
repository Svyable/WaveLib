<!-- SPDX-License-Identifier: CC0-1.0 -->
# Cascade Desk

Open docs/cascade/index.html locally. The default filters [1,1] and [1,−1] cancel
the middle coefficient, yielding [1,0,−1]. A dry path and an equally weighted echo
at delay 2 leave [1,0,0,0,−1]. At 200 mV input, −2 master gain and 50 mV peak
output noise, the exact peak is 850 mV. Multiplying stage budgets gives 3250 mV.
Move the echo to delay 3 and the exact peak becomes 1650 mV.

Import WaveLib.Cascade and open WaveLib.Cascade.Stage. Use run_series to expand
any finite series of Stage descriptions into paths. It accounts for causal zero
padding before each stage. fir_echo_iff applies directly to two native FIR.tapOutput
calls, multipathChannel and additiveChannel. The effective coefficient at delay D
is the sum of a[i] b[j] c[k] over i+j+d[k]=D. At sample n, sum the magnitudes of
those coefficients for D ≤ n. Multiply by the peak input and absolute master gain,
then add the peak output noise.

output_attains constructs an input and noise pair reaching that magnitude. The desk
chooses signs for a positive output instead. For negative gain these choices differ
by a simultaneous sign flip. all_safe_iff proves that checking at the final path
arrival covers every sample. Earlier output peaks can require different inputs.

The model assumes arbitrary real samples with nonnegative magnitude bounds, integer
delays, zero initial state, unlimited internal headroom and independently selectable
output noise. The result covers neither analog equipment nor restricted inputs such
as fixed recorded or band-limited signals. The browser implementation uses exact
scaled integer arithmetic for decisions. It is tested independently of Lean.

Run python test_cascade.py with Playwright and Chromium on PATH. The test passes
signed input corners through each stage directly and checks the table's witnesses.
See the Lean workflow for warning-fatal source checks, named audits and kernel replay.

Original work with substantial OpenAI Codex assistance. Based on WaveLib main
e01f709b77a418d2e11d9c5c52b26e1eb16a4468, W081 and W086. Mathlib's finProdFinEquiv
and Fintype.sum_prod_type handle path indexing. No new package dependencies.
