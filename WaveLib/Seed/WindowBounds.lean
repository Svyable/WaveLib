-- SPDX-License-Identifier: 0BSD
module
public import WaveLib.Seed.Spectrum

/-!
# Exact gain, contraction and equality for finite windows

The energy contraction is tested on every input, so a single amplified
coordinate suffices to refute it. DC normalization instead fixes the mean.
Its energy cost is exactly the squared deviation from a flat window.
-/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace WaveLib.Spectrum
open WaveLib.Metrics
variable {N : ℕ}

/-- W061. The constant window has its own amplitude as coherent gain. -/
theorem coherentGain_const (hn : 0 < N) (a : ℝ) :
    coherentGain (fun _ : Fin N => a) = a := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hn
  rw [coherentGain, div_eq_iff hp.ne']
  simp [mul_comm]

theorem rectWindow_gain (hn : 0 < N) :
    coherentGain (rectWindow (N := N)) = 1 := coherentGain_const hn 1

theorem rectWindow_boundary :
    coherentGain (rectWindow (N := 1)) = 1 ∧ coherentGain (rectWindow (N := 0)) = 0 := by
  exact ⟨rectWindow_gain (by decide), by simp [coherentGain]⟩

/-- W062. The trigonometric bound even covers the totalized singleton. -/
theorem hannWindow_range (i : Fin N) : hannWindow i ∈ Set.Icc (0 : ℝ) 1 := by
  let t := 2 * Real.pi * (i.val : ℝ) / ((N : ℝ) - 1)
  change (1 - Real.cos t) / 2 ∈ Set.Icc (0 : ℝ) 1
  constructor
  · linarith [Real.cos_le_one t]
  · linarith [Real.neg_one_le_cos t]

theorem hannWindow_first (i : Fin N) (hi : i.val = 0) : hannWindow i = 0 := by
  simp [hannWindow, hi]

theorem hannWindow_last (hn : 2 ≤ N) (i : Fin N) (hi : i.val + 1 = N) :
    hannWindow i = 0 := by
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast hn
  have hi' : (i.val : ℝ) + 1 = N := by exact_mod_cast hi
  have he : 2 * Real.pi * (i.val : ℝ) / ((N : ℝ) - 1) = 2 * Real.pi := by
    rw [div_eq_iff (by linarith : (N : ℝ) - 1 ≠ 0)]
    rw [show (N : ℝ) - 1 = (i.val : ℝ) by linarith]
  rw [hannWindow, he, Real.cos_two_pi]
  norm_num

theorem hannWindow_two : hannWindow (0 : Fin 2) = 0 ∧ hannWindow (1 : Fin 2) = 0 :=
  ⟨hannWindow_first _ rfl, hannWindow_last (by decide) _ rfl⟩

theorem hannWindow_three_center : hannWindow (1 : Fin 3) = 1 := by
  have he : 2 * Real.pi * ((1 : Fin 3).val : ℝ) / (((3 : ℕ) : ℝ) - 1) = Real.pi := by
    norm_num <;> ring
  rw [hannWindow, he, Real.cos_pi]
  norm_num

/-- W063. Hamming lifts the Hann floor while fixing the peak. -/
theorem hammingWindow_affine (i : Fin N) :
    hammingWindow i = 2 / 25 + (23 / 25) * hannWindow i := by
  unfold hammingWindow hannWindow
  ring

theorem hammingWindow_range (i : Fin N) : hammingWindow i ∈ Set.Icc (2 / 25 : ℝ) 1 := by
  rw [hammingWindow_affine]
  obtain ⟨h₁, h₂⟩ := hannWindow_range i
  constructor <;> linarith

theorem hammingWindow_three :
    hammingWindow (0 : Fin 3) = 2 / 25 ∧ hammingWindow (1 : Fin 3) = 1 ∧
      hammingWindow (2 : Fin 3) = 2 / 25 := by
  have h₀ := hannWindow_first (0 : Fin 3) rfl
  have h₂ := hannWindow_last (by decide) (2 : Fin 3) rfl
  norm_num [hammingWindow_affine, h₀, h₂, hannWindow_three_center]

/-- Exact signed energy loss for arbitrary real weights. -/
theorem applyWindow_loss (w x : Fin N → ℝ) :
    sampleEnergy x - sampleEnergy (applyWindow w x) = ∑ i, (1 - w i ^ 2) * x i ^ 2 := by
  unfold sampleEnergy
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold applyWindow
  ring

/-- W064. Bounded weights contract sample energy. -/
theorem applyWindow_energy_le {w : Fin N → ℝ} (hw : ∀ i, |w i| ≤ 1) (x : Fin N → ℝ) :
    sampleEnergy (applyWindow w x) ≤ sampleEnergy x := by
  rw [← sub_nonneg, applyWindow_loss]
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr (hw i))) (sq_nonneg _)

theorem applyWindow_boundary (x : Fin N → ℝ) :
    sampleEnergy (applyWindow rectWindow x) = sampleEnergy x ∧
      sampleEnergy (applyWindow (fun _ => 0) x) = 0 := by
  simp [sampleEnergy, applyWindow, rectWindow]

/-- Necessity follows from one unit impulse at a time. -/
theorem applyWindow_contraction_iff (w : Fin N → ℝ) :
    (∀ x, sampleEnergy (applyWindow w x) ≤ sampleEnergy x) ↔ ∀ i, |w i| ≤ 1 := by
  refine ⟨?_, applyWindow_energy_le⟩
  intro h i
  apply (sq_le_one_iff_abs_le_one _).mp
  simpa [sampleEnergy, applyWindow, mul_ite, ite_pow] using h (fun j => if j = i then 1 else 0)

/-- W065. The nonzero gain assumption already rules out an empty grid. -/
theorem coherentGain_normalize {w : Fin N → ℝ} (hg : coherentGain w ≠ 0) :
    coherentGain (fun i => w i / coherentGain w) = 1 := by
  change (∑ i, w i / coherentGain w) / (N : ℝ) = 1
  rw [← Finset.sum_div, div_right_comm]
  exact div_self hg

theorem coherentGain_normalize_rect (hn : 0 < N) :
    coherentGain (fun i : Fin N => rectWindow i / coherentGain (rectWindow (N := N))) = 1 :=
  coherentGain_normalize (w := rectWindow (N := N)) (by rw [rectWindow_gain hn]; exact one_ne_zero)

theorem coherentGain_zero : coherentGain (fun _ : Fin N => 0) = 0 := by
  simp [coherentGain]

/-- Exact coherent gain penalty in terms of the native centered energy. -/
theorem windowEnergyGap (hn : 0 < N) (w : Fin N → ℝ) :
    windowEnergyGain w - coherentGain w ^ 2 = centeredEnergy w / (N : ℝ) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast hn
  have hs : (∑ i, w i) = coherentGain w * (N : ℝ) := by
    rw [coherentGain, div_mul_cancel₀ _ hN.ne']
  have hc : centeredEnergy w =
      (∑ i, w i ^ 2) - 2 * coherentGain w * (∑ i, w i) + (N : ℝ) * coherentGain w ^ 2 := by
    change (∑ i, (w i - coherentGain w) ^ 2) = _
    calc
      _ = ∑ i, (w i ^ 2 - 2 * coherentGain w * w i + coherentGain w ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp
  rw [hc, hs, windowEnergyGain, eq_div_iff hN.ne', sub_mul, div_mul_cancel₀ _ hN.ne']
  ring

/-- W066. The energy gain dominates the squared coherent gain. -/
theorem coherentGain_sq_le (hn : 0 < N) (w : Fin N → ℝ) :
    coherentGain w ^ 2 ≤ windowEnergyGain w := by
  rw [← sub_nonneg, windowEnergyGap hn]
  unfold centeredEnergy
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

theorem windowEnergyGain_eq_iff (hn : 0 < N) (w : Fin N → ℝ) :
    windowEnergyGain w = coherentGain w ^ 2 ↔ ∀ i, w i = coherentGain w := by
  have hN : (0 : ℝ) < N := by exact_mod_cast hn
  rw [← sub_eq_zero, windowEnergyGap hn, div_eq_iff hN.ne', zero_mul]
  change (∑ i, (w i - coherentGain w) ^ 2) = 0 ↔ _
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (w i - coherentGain w))]
  simp [sub_eq_zero]

theorem windowEnergyGain_const (hn : 0 < N) (a : ℝ) :
    windowEnergyGain (fun _ : Fin N => a) = coherentGain (fun _ : Fin N => a) ^ 2 := by
  apply (windowEnergyGain_eq_iff hn _).mpr
  exact fun _ => (coherentGain_const hn a).symm

theorem signed_window :
    coherentGain (![1, -1] : Fin 2 → ℝ) = 0 ∧
      windowEnergyGain (![1, -1] : Fin 2 → ℝ) = 1 := by
  norm_num [coherentGain, windowEnergyGain, Fin.sum_univ_two]

end WaveLib.Spectrum
