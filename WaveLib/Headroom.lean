-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.Seed.Channels

/-! # Sharp sampled headroom for a scalar gain with output-side interference -/

public section
namespace WaveLib.Channels

/-- W081. A pointwise budget works even when the disturbance depends on the input. -/
theorem additiveChannel_peak {x noise : ℕ → ℝ} {B M : ℝ} (g : ℝ)
    (hx : ∀ n, |x n| ≤ B) (hm : ∀ n, |noise n| ≤ M) (n : ℕ) :
    |additiveChannel g x noise n| ≤ noiseBudget g B M := by
  unfold additiveChannel noiseBudget
  refine (abs_add_le _ _).trans (add_le_add ?_ (hm n))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hx n) (abs_nonneg g)

/-- One constant pair saturates the positive rail at every sample, even for negative gain. -/
theorem additiveChannel_attains (g : ℝ) {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) :
    ∃ x noise : ℕ → ℝ, (∀ n, |x n| ≤ B) ∧ (∀ n, |noise n| ≤ M) ∧
      ∀ n, additiveChannel g x noise n = noiseBudget g B M := by
  rcases le_total 0 g with hg | hg
  · exact ⟨fun _ => B, fun _ => M, fun _ => (abs_of_nonneg hB).le,
      fun _ => (abs_of_nonneg hM).le, fun _ => by
        simp only [additiveChannel, noiseBudget, abs_of_nonneg hg]⟩
  · exact ⟨fun _ => -B, fun _ => M, fun _ => by rw [abs_neg, abs_of_nonneg hB],
      fun _ => (abs_of_nonneg hM).le, fun _ => by
        simp only [additiveChannel, noiseBudget, abs_of_nonpos hg, neg_mul, mul_neg]⟩

/-- The limit holds for every admissible pair exactly when it covers the budget. -/
theorem additiveChannel_safe_iff (g L : ℝ) {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) :
    (∀ x noise : ℕ → ℝ, (∀ n, |x n| ≤ B) → (∀ n, |noise n| ≤ M) →
      ∀ n, |additiveChannel g x noise n| ≤ L) ↔ noiseBudget g B M ≤ L := by
  constructor
  · intro safe
    obtain ⟨x, noise, hx, hm, he⟩ := additiveChannel_attains g hB hM
    exact (he 0).symm.le.trans ((le_abs_self _).trans (safe x noise hx hm 0))
  · exact fun h _ _ hx hm n => (additiveChannel_peak g hx hm n).trans h

/-- Gain control for a positive input envelope. A negative right side rules out every gain. -/
theorem noiseBudget_gain_iff (g L M : ℝ) {B : ℝ} (hB : 0 < B) :
    noiseBudget g B M ≤ L ↔ |g| ≤ (L - M) / B := by
  rw [le_div_iff₀ hB, le_sub_iff_add_le]
  rfl

/-- At zero input only the output disturbance matters. -/
theorem noiseBudget_silent (g M : ℝ) : noiseBudget g 0 M = M := by
  simp [noiseBudget]

/-- An inverted input at −400 mV and a +200 mV disturbance hit 1000 mV exactly. -/
theorem inverted_millivolts :
    additiveChannel (-2) (fun _ => -400) (fun _ => 200) 0 =
      noiseBudget (-2) 400 200 ∧ noiseBudget (-2) 400 200 = 1000 := by
  norm_num [additiveChannel, noiseBudget]

end WaveLib.Channels
