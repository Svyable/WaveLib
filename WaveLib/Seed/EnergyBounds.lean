-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.Seed.Metrics
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite energy, sharp integer envelopes and least-squares matching

W021–W030 on the native sample vectors. The gain fit compares an arbitrary
trace with a scaled template, using the same energy and inner product as the
Cauchy bound. The loss identity avoids division, including for silent templates.
-/

@[expose] public section
noncomputable section
namespace WaveLib.Metrics

variable {N : ℕ}

theorem sampleL1_add_le (x y : Fin N → ℝ) :
    sampleL1 (fun i => x i + y i) ≤ sampleL1 x + sampleL1 y := by
  unfold sampleL1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_le (x i) (y i)

theorem sampleEnergy_nonneg (x : Fin N → ℝ) : 0 ≤ sampleEnergy x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sampleEnergy_eq_zero_iff (x : Fin N → ℝ) :
    sampleEnergy x = 0 ↔ ∀ i, x i = 0 := by
  unfold sampleEnergy
  rw [Finset.sum_sq_eq_zero_iff]
  simp

theorem sampleEnergy_scale (x : Fin N → ℝ) (a : ℝ) :
    sampleEnergy (fun i => a * x i) = a ^ 2 * sampleEnergy x := by
  unfold sampleEnergy
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_pow a (x i) 2

theorem meanSquare_scale (x : Fin N → ℝ) (a : ℝ) :
    meanSquare (fun i => a * x i) = a ^ 2 * meanSquare x := by
  unfold meanSquare
  rw [sampleEnergy_scale, mul_div_assoc]

theorem meanSquare_nonneg (x : Fin N → ℝ) : 0 ≤ meanSquare x :=
  div_nonneg (sampleEnergy_nonneg x) (Nat.cast_nonneg _)

theorem rmsAmplitude_nonneg (x : Fin N → ℝ) : 0 ≤ rmsAmplitude x :=
  Real.sqrt_nonneg _

theorem rmsAmplitude_sq (x : Fin N → ℝ) : rmsAmplitude x ^ 2 = meanSquare x :=
  Real.sq_sqrt (meanSquare_nonneg x)

/-- The ceiling peak is the *least* natural-number envelope. -/
theorem ceilingPeak_le_nat_iff (x : Fin N → ℝ) (k : ℕ) :
    ceilingPeak x ≤ (k : ℝ) ↔ peakWithin x k := by
  unfold ceilingPeak peakWithin
  rw [Nat.cast_le, Finset.sup_le_iff]
  simp [Nat.ceil_le]

theorem peakWithin_ceilingPeak (x : Fin N → ℝ) : peakWithin x (ceilingPeak x) :=
  (ceilingPeak_le_nat_iff x (Finset.univ.sup fun i => ⌈|x i|⌉₊)).mp le_rfl

theorem ceilingPeak_zero (N : ℕ) : ceilingPeak (fun _ : Fin N => 0) = 0 := by
  have h := (ceilingPeak_le_nat_iff (fun _ : Fin N => 0) 0).mpr (by simp [peakWithin])
  rw [Nat.cast_zero] at h
  exact h.antisymm (Nat.cast_nonneg _)

theorem ceilingPeak_empty (x : Fin 0 → ℝ) : ceilingPeak x = 0 := by
  rw [show x = fun _ => 0 from funext fun i => Fin.elim0 i]
  exact ceilingPeak_zero 0

theorem ceilingPeak_of_max (x : Fin N → ℝ) (i : Fin N) (hi : ∀ j, |x j| ≤ |x i|) :
    ceilingPeak x = (⌈|x i|⌉₊ : ℝ) := by
  refine le_antisymm ((ceilingPeak_le_nat_iff x _).mpr fun j =>
    (hi j).trans (Nat.le_ceil _)) ?_
  exact Nat.cast_le.mpr (Finset.le_sup (f := fun j => ⌈|x j|⌉₊) (Finset.mem_univ i))

theorem ceilingPeak_gap (x : Fin N → ℝ) (h : 0 < N) :
    ∃ i, (∀ j, |x j| ≤ |x i|) ∧ 0 ≤ ceilingPeak x - |x i| ∧
      ceilingPeak x - |x i| < 1 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |x j|)
    ⟨⟨0, h⟩, Finset.mem_univ _⟩
  have hm : ∀ j, |x j| ≤ |x i| := fun j => hi j (Finset.mem_univ j)
  refine ⟨i, hm, sub_nonneg.mpr (peakWithin_ceilingPeak x i), ?_⟩
  rw [ceilingPeak_of_max x i hm, sub_lt_iff_lt_add, add_comm]
  exact Nat.ceil_lt_add_one (abs_nonneg _)

theorem signedMean_translate (x : Fin N → ℝ) (c : ℝ) (h : 0 < N) :
    signedMean (fun i => x i + c) = signedMean x + c := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.ne'
  unfold signedMean
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, add_div, mul_comm (N : ℝ), mul_div_cancel_right₀ _ hn]

theorem sum_eq_mul_signedMean (x : Fin N → ℝ) : (∑ i, x i) = (N : ℝ) * signedMean x := by
  by_cases h : N = 0
  · subst N
    simp
  unfold signedMean
  rw [mul_comm, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr h)]

theorem sampleEnergy_sub_const (x : Fin N → ℝ) (c : ℝ) :
    sampleEnergy (fun i => x i - c) =
      sampleEnergy x - 2 * c * (∑ i, x i) + (N : ℝ) * c ^ 2 := by
  unfold sampleEnergy
  calc
    _ = ∑ i, (x i ^ 2 - 2 * c * x i + c ^ 2) := Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem centeredEnergy_decomp (x : Fin N → ℝ) :
    sampleEnergy x = centeredEnergy x + (N : ℝ) * signedMean x ^ 2 := by
  change sampleEnergy x = sampleEnergy (fun i => x i - signedMean x) + _
  rw [sampleEnergy_sub_const, sum_eq_mul_signedMean x]
  ring

/-- Exact penalty for subtracting the wrong DC offset, even on the empty trace. -/
theorem offset_loss (x : Fin N → ℝ) (c : ℝ) :
    sampleEnergy (fun i => x i - c) =
      centeredEnergy x + (N : ℝ) * (c - signedMean x) ^ 2 := by
  rw [sampleEnergy_sub_const, sum_eq_mul_signedMean x, centeredEnergy_decomp x]
  ring

theorem optimal_offset_iff (x : Fin N → ℝ) (c : ℝ) (h : 0 < N) :
    sampleEnergy (fun i => x i - c) ≤ centeredEnergy x ↔ c = signedMean x := by
  rw [offset_loss, add_le_iff_nonpos_right]
  constructor
  · intro hc
    by_contra he
    have hn : (0 : ℝ) < N := Nat.cast_pos.mpr h
    exact (not_lt.mpr hc) (mul_pos hn (sq_pos_of_ne_zero (sub_ne_zero.mpr he)))
  · intro he
    simp [he]

theorem meanSquaredError_symm (x y : Fin N → ℝ) :
    meanSquaredError x y = meanSquaredError y x := by
  unfold meanSquaredError meanSquare sampleEnergy
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem meanSquaredError_eq_zero_iff (x y : Fin N → ℝ) :
    meanSquaredError x y = 0 ↔ x = y := by
  by_cases h : N = 0
  · subst N
    exact iff_of_true (by simp [meanSquaredError, meanSquare]) (funext fun i => Fin.elim0 i)
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h
  unfold meanSquaredError meanSquare
  rw [div_eq_zero_iff, or_iff_left hn, sampleEnergy_eq_zero_iff]
  simp only [sub_eq_zero, funext_iff]

theorem peakWithin.energy_le {x : Fin N → ℝ} {B : ℝ} (h : peakWithin x B) :
    sampleEnergy x ≤ (N : ℝ) * B ^ 2 := by
  calc
    _ ≤ ∑ _ : Fin N, B ^ 2 := Finset.sum_le_sum fun i _ =>
      (sq_abs (x i)).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (h i) 2)
    _ = _ := by simp

/-- A sign flip is free. Equality requires saturation at every sample. -/
theorem peakWithin.energy_eq_iff {x : Fin N → ℝ} {B : ℝ} (h : peakWithin x B) :
    sampleEnergy x = (N : ℝ) * B ^ 2 ↔ ∀ i, |x i| = B := by
  have hb : ∀ i ∈ (Finset.univ : Finset (Fin N)), x i ^ 2 ≤ B ^ 2 :=
    fun i _ => (sq_abs (x i)).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (h i) 2)
  unfold sampleEnergy
  rw [show (N : ℝ) * B ^ 2 = ∑ _ : Fin N, B ^ 2 by simp,
    Finset.sum_eq_sum_iff_of_le hb]
  constructor
  · intro he i
    have ha : |x i| ^ 2 = B ^ 2 := (sq_abs (x i)).trans (he i (Finset.mem_univ i))
    nlinarith [abs_nonneg (x i), h i]
  · intro he i _
    exact (sq_abs (x i)).symm.trans (congrArg (fun t : ℝ => t ^ 2) (he i))

theorem crossInner_sq_le (x y : Fin N → ℝ) :
    crossInner x y ^ 2 ≤ sampleEnergy x * sampleEnergy y :=
  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

/-- Separate unexplained energy from incorrect gain without dividing by template energy. -/
theorem weighted_gain_loss (x y : Fin N → ℝ) (g : ℝ) :
    sampleEnergy y * sampleEnergy (fun i => x i - g * y i) =
      sampleEnergy x * sampleEnergy y - crossInner x y ^ 2 +
        (g * sampleEnergy y - crossInner x y) ^ 2 := by
  have e : sampleEnergy (fun i => x i - g * y i) =
      sampleEnergy x - 2 * g * crossInner x y + g ^ 2 * sampleEnergy y := by
    unfold sampleEnergy crossInner
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  ring

/-- A non-silent template uniquely identifies the least-squares gain. -/
theorem optimal_gain_iff (x y : Fin N → ℝ) (g : ℝ) (hy : 0 < sampleEnergy y) :
    (∀ a : ℝ, sampleEnergy (fun i => x i - g * y i) ≤
      sampleEnergy (fun i => x i - a * y i)) ↔ g = crossInner x y / sampleEnergy y := by
  constructor
  · intro h
    have ht := mul_le_mul_of_nonneg_left (h (crossInner x y / sampleEnergy y)) hy.le
    rw [weighted_gain_loss, weighted_gain_loss, div_mul_cancel₀ _ hy.ne', sub_self,
      zero_pow (by decide : 2 ≠ 0), add_zero, add_le_iff_nonpos_right] at ht
    have he := ht.antisymm (sq_nonneg _)
    exact (eq_div_iff hy.ne').mpr (sub_eq_zero.mp (eq_zero_of_pow_eq_zero he))
  · rintro rfl a
    apply (mul_le_mul_iff_right₀ hy).mp
    rw [weighted_gain_loss, weighted_gain_loss, div_mul_cancel₀ _ hy.ne', sub_self,
      zero_pow (by decide : 2 ≠ 0), add_zero]
    exact le_add_of_nonneg_right (sq_nonneg _)

theorem crossInner_sq_eq_iff (x y : Fin N → ℝ) (hy : 0 < sampleEnergy y) :
    crossInner x y ^ 2 = sampleEnergy x * sampleEnergy y ↔
      ∀ i, x i = crossInner x y / sampleEnergy y * y i := by
  have e := weighted_gain_loss x y (crossInner x y / sampleEnergy y)
  rw [div_mul_cancel₀ _ hy.ne', sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] at e
  rw [eq_comm, ← sub_eq_zero, ← e, mul_eq_zero, or_iff_right hy.ne', sampleEnergy_eq_zero_iff]
  simp only [sub_eq_zero]

namespace EnergyRegression

theorem empty (x y : Fin 0 → ℝ) :
    sampleL1 (fun i => x i + y i) = 0 ∧ sampleEnergy x = 0 ∧
    meanSquare (fun i => -2 * x i) = 0 ∧ rmsAmplitude x = 0 ∧
    meanSquaredError x y = 0 ∧ ceilingPeak x = 0 ∧
    signedMean (fun i => x i + 1) ≠ signedMean x + 1 := by
  simp [sampleL1, sampleEnergy, meanSquare, rmsAmplitude, meanSquaredError,
    ceilingPeak_empty, signedMean]

theorem signed_pair :
    sampleL1 (fun i : Fin 2 => if i = 0 then -3 else 4) = 7 ∧
    sampleEnergy (fun i : Fin 2 => if i = 0 then 3 else 4) = 25 ∧
    meanSquare (fun i : Fin 2 => -2 * (if i = 0 then 3 else 4)) = 50 ∧
    centeredEnergy (fun i : Fin 2 => if i = 0 then -3 else 3) = 18 := by
  norm_num [sampleL1, sampleEnergy, meanSquare, centeredEnergy, signedMean, Fin.sum_univ_two]

theorem constant_trace :
    sampleEnergy (fun _ : Fin 2 => 0) = 0 ∧
    centeredEnergy (fun _ : Fin 2 => 3) = 0 ∧ rmsAmplitude (fun _ : Fin 2 => 3) ^ 2 = 9 ∧
    sampleEnergy (fun _ : Fin 2 => -3) = (2 : ℝ) * 3 ^ 2 ∧
    meanSquaredError (fun _ : Fin 1 => 2) (fun _ => 5) = 9 := by
  rw [rmsAmplitude_sq]
  norm_num [sampleEnergy, meanSquare, centeredEnergy, signedMean, meanSquaredError]

theorem rounded_peaks :
    ceilingPeak (fun _ : Fin 1 => 1 / 3) = 1 ∧
    ceilingPeak (fun _ : Fin 1 => -(3 / 2)) = 2 ∧
    ceilingPeak (fun _ : Fin 1 => -4) = 4 := by
  have k (c : ℝ) : ceilingPeak (fun _ : Fin 1 => c) = (⌈|c|⌉₊ : ℝ) :=
    ceilingPeak_of_max _ 0 (fun _ => le_rfl)
  rw [k, k, k]
  have h₁ : ⌈|(1 / 3 : ℝ)|⌉₊ = 1 := (Nat.ceil_eq_iff (by decide : 1 ≠ 0)).mpr (by norm_num)
  have h₂ : ⌈|-(3 / 2 : ℝ)|⌉₊ = 2 := (Nat.ceil_eq_iff (by decide : 2 ≠ 0)).mpr (by norm_num)
  have h₃ : ⌈|(-4 : ℝ)|⌉₊ = 4 := (Nat.ceil_eq_iff (by decide : 4 ≠ 0)).mpr (by norm_num)
  rw [h₁, h₂, h₃]
  norm_num

theorem template_cases :
    crossInner (fun _ : Fin 2 => 1) (fun i => if i = 0 then -1 else 1) = 0 ∧
    crossInner (fun _ : Fin 2 => -2) (fun _ => 3) ^ 2 =
      sampleEnergy (fun _ : Fin 2 => -2) * sampleEnergy (fun _ : Fin 2 => 3) := by
  norm_num [crossInner, sampleEnergy, Fin.sum_univ_two]

end EnergyRegression
end WaveLib.Metrics
