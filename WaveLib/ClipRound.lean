-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.Seed.Quantization

/-! # Deterministic clipping and rounding budgets (W075) -/

public section

namespace WaveLib.Quantization

variable {s L : ℝ}

/-- Halfway cases round upward, including on the negative side. -/
theorem rounding_window (hs : 0 < s) (x : ℝ) :
    -(s / 2) < quantizedValue s x - x ∧ quantizedValue s x - x ≤ s / 2 := by
  unfold quantizedValue quantizerIndex
  have a := (le_div_iff₀ hs).mp (show (⌊x / s + 1 / 2⌋ : ℝ) - 1 / 2 ≤ x / s by
    linarith [Int.floor_le (x / s + 1 / 2)])
  have b := (div_lt_iff₀ hs).mp (show x / s < (⌊x / s + 1 / 2⌋ : ℝ) + 1 / 2 by
    linarith [Int.lt_floor_add_one (x / s + 1 / 2)])
  constructor <;> linarith

theorem clip_enclosure (hL : 0 ≤ L) (x : ℝ) : |saturatingClip L x| ≤ L := by
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clip_fixed (hx : |x| ≤ L) : saturatingClip L x = x := by
  rw [saturatingClip, min_eq_right (abs_le.mp hx).2, max_eq_right (abs_le.mp hx).1]

theorem clip_idempotent (hL : 0 ≤ L) (x : ℝ) :
    saturatingClip L (saturatingClip L x) = saturatingClip L x :=
  clip_fixed (clip_enclosure hL x)

theorem loss_exact (hL : 0 ≤ L) (x : ℝ) :
    saturationLoss L x = max 0 (|x| - L) := by
  unfold saturationLoss saturatingClip
  simp only [abs_eq_max_neg]
  grind

/-- W075. The same units are used for sample, step, rail and error. -/
theorem clipped_error_le (hs : 0 < s) (hL : 0 ≤ L) (x : ℝ) :
    |clippedQuantizer s L x - x| ≤ s / 2 + max 0 (|x| - L) := by
  rw [← loss_exact hL, saturationLoss, abs_sub_comm x]
  refine (abs_sub_le _ (saturatingClip L x) _).trans (add_le_add_left ?_ _)
  obtain ⟨a,b⟩ := rounding_window hs (saturatingClip L x)
  exact abs_le.mpr ⟨a.le,b⟩

/-- A single positive-rail probe decides the output magnitude contract for all inputs. -/
theorem clipped_peak_iff (hs : 0 < s) (hL : 0 ≤ L) (B : ℝ) :
    (∀ x, |clippedQuantizer s L x| ≤ B) ↔ quantizedValue s L ≤ B := by
  constructor
  · intro h
    have a := h L
    rw [clippedQuantizer, clip_fixed (abs_of_nonneg hL).le] at a
    exact (le_abs_self _).trans a
  intro h x
  obtain ⟨lo,hi⟩ := abs_le.mp (clip_enclosure hL x)
  have u := div_le_div_of_nonneg_right hi hs.le
  have v := div_le_div_of_nonneg_right lo hs.le
  rw [neg_div] at v
  have i : quantizerIndex s (saturatingClip L x) ≤ quantizerIndex s L :=
    Int.floor_mono (by linarith)
  have j : -quantizerIndex s L ≤ quantizerIndex s (saturatingClip L x) := by
    unfold quantizerIndex
    rw [Int.le_floor, Int.cast_neg]
    linarith [Int.lt_floor_add_one (L / s + 1 / 2)]
  refine le_trans (abs_le.mpr ⟨?_, ?_⟩) h
  · unfold clippedQuantizer quantizedValue
    rw [← neg_mul, ← Int.cast_neg]
    exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr j) hs.le
  · exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr i) hs.le

/-- A negative overload realizes both losses while the positive rail overshoots. -/
theorem asymmetric_rails :
    clippedQuantizer 2 5 (-12) = -4 ∧
    |clippedQuantizer 2 5 (-12) - (-12)| = 2 / 2 + max 0 (|(-12 : ℝ)| - 5) ∧
    clippedQuantizer 2 5 12 = 6 ∧ clippedQuantizer 2 5 (-1) = 0 ∧
    clippedQuantizer 2 5 1 = 2 := by
  norm_num [clippedQuantizer, saturatingClip, quantizedValue, quantizerIndex]

end WaveLib.Quantization
