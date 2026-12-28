<!-- SPDX-License-Identifier: CC0-1.0 -->
# Drive Desk · clipping inside a cascade

Use docs/rails/index.html offline. In the default chain the input peak is 200 mV.
A two-tap sum feeds a first difference and two equal paths at delays 0 and 2.
The three unclipped prefixes each need 400 mV at unity drive. Their limits are
300, 800 and 1000 mV. The largest clean drive is 3/4. To retain an overall
multiplier of −2, trim by −8/3. Disturbance of at most 12 mV before that trim
produces at most 32 mV of output error, and this is attained.

## Contract

Import WaveLib.InternalRails and open WaveLib.Cascade.Rail. Supply a fixed
linear prefix p (use Stage.fir ![(1 : ℝ)] for unity) and an ordered list of
stages, each with a nonnegative symmetric rail. For nonnegative input bound B,
drive t and cap C, clean_iff equates two tests.

1. The drive is within the cap and no physical limiter changes any sample
   of any admissible input, including startup.
2. The drive is at most the minimum of C and Lᵢ/Pᵢ over nonzero prefix demands.
   Pᵢ is the exact peak after composing the entire prefix at unit drive. Lᵢ is
   the corresponding rail. A different input may attain each prefix peak.

The induction uses the real clipped trajectory. At each step, transparency
identifies the next input with the unmodified cascade output. This is why
prefix peaks suffice even though later signals change after an overload.
hidden_overload tests the converse failure for a final meter alone. With a
constant unit input, gain 2, a rail of 1 and subsequent attenuation by 1/4,
the final output is only 1/4 even though the first limiter is active.

## Noise and scope

Noise of peak M enters once after the last limiter, before an unrestricted
trim g/t. For t positive, error_eq identifies the deviation from the desired
linear output. error_iff proves that the exact worst error is |g|M/t, and
optimal proves the maximum clean drive minimizes it. If the ceiling is zero,
there is no feasible positive drive. Zero gain or zero noise can give ties.
The model does not cover independent per-stage trims, other noise locations,
finite trim ranges, feedback, quantization, analog overshoot or final clipping.

Original work with substantial OpenAI Codex assistance. Based on WaveLib
315a58083ab8e364ac05edaba52869096c462a38. Uses Stage.series and all_safe_iff
from PR 8 and W075 clip_fixed and clip_enclosure from main 213f508a. No new package dependencies.
Run python test_rails.py with Python Playwright and Chromium on PATH. The
browser uses exact rational decisions and has separate regression checks.
