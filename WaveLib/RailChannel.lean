-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.ClipRound
public import WaveLib.Headroom

/-! # W075 → W081. Exact post-quantizer headroom with signed gain and bounded noise. -/

public section
namespace WaveLib.Channels

open WaveLib.Quantization

variable {s L M : ℝ}

/-- A constant positive rail and noise with the gain's sign attain the budget.
The negative rounded rail need not be the negation of the positive one. -/
theorem clippedChannel_attains (g : ℝ) (hs : 0 < s) (hL : 0 ≤ L) (hM : 0 ≤ M) :
    ∃ noise : ℕ → ℝ, (∀ n, |noise n| ≤ M) ∧
      ∀ n, |additiveChannel g (fun _ => clippedQuantizer s L L) noise n| =
        noiseBudget g (quantizedValue s L) M := by
  have hp : 0 ≤ quantizedValue s L :=
    (abs_nonneg _).trans ((clipped_peak_iff hs hL (quantizedValue s L)).mpr le_rfl L)
  have hr : clippedQuantizer s L L = quantizedValue s L := by
    rw [clippedQuantizer, clip_fixed (abs_of_nonneg hL).le]
  rcases le_total 0 g with hg | hg
  · refine ⟨fun _ => M, fun _ => (abs_of_nonneg hM).le, fun _ => ?_⟩
    simp only [additiveChannel, hr, noiseBudget, abs_of_nonneg hg,
      abs_of_nonneg (add_nonneg (mul_nonneg hg hp) hM)]
  · refine ⟨fun _ => -M, fun _ => by rw [abs_neg, abs_of_nonneg hM], fun _ => ?_⟩
    simp only [additiveChannel, hr, noiseBudget, abs_of_nonpos hg,
      abs_of_nonpos (add_nonpos (mul_nonpos_of_nonpos_of_nonneg hg hp) (neg_nonpos.mpr hM))]
    ring

/-- For arbitrary raw samples the post-channel limit is sufficient and necessary.
No independence, bandwidth, or input envelope assumption is needed. -/
theorem clippedChannel_safe_iff (g B : ℝ) (hs : 0 < s) (hL : 0 ≤ L) (hM : 0 ≤ M) :
    (∀ x noise : ℕ → ℝ, (∀ n, |noise n| ≤ M) →
      ∀ n, |additiveChannel g (fun i => clippedQuantizer s L (x i)) noise n| ≤ B) ↔
      noiseBudget g (quantizedValue s L) M ≤ B := by
  constructor
  · intro h
    obtain ⟨noise, hm, he⟩ := clippedChannel_attains g hs hL hM
    exact (he 0).symm.le.trans (h (fun _ => L) noise hm 0)
  · intro hb x noise hm n
    have hx : ∀ i, |clippedQuantizer s L (x i)| ≤ quantizedValue s L :=
      fun i => (clipped_peak_iff hs hL (quantizedValue s L)).mpr le_rfl (x i)
    exact (additiveChannel_peak (x := fun i => clippedQuantizer s L (x i)) g hx hm n).trans hb

/-- Using the nominal rail yields 11 mV. A negative gain and adverse noise reach 13 mV. -/
theorem clippedChannel_inverted :
    noiseBudget (-2) 5 1 = 11 ∧
    |additiveChannel (-2) (fun _ => clippedQuantizer 2 5 12) (fun _ => -1) 0| = 13 := by
  norm_num [noiseBudget, additiveChannel, asymmetric_rails.2.2.1]

end WaveLib.Channels
