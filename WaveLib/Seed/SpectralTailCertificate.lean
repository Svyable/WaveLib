-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.Seed.SpectralBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Sharp normalized spectral tail certificate

A classical one-sided first-moment inequality on the existing ordered DFT
bins. Inspired by the detector/order-of-limits question in OpenAI math
family 391, Paper V; no external analytical or physical result is assumed.
No signed-frequency folding, real-signal symmetry or hardware claim.
-/

@[expose] public section
noncomputable section

open scoped BigOperators

namespace WaveLib.Spectrum

variable {N : ℕ}

/-- Fraction of spectral power in bins at or beyond the integer radius. -/
def spectralTailMass (R : ℕ) (X : Fin N → ℂ) : ℝ :=
  (∑ k, if R ≤ k.val then binEnergy (X k) else 0) /
    (∑ k, binEnergy (X k))

theorem spectralTailMass_nonneg (R : ℕ) (X : Fin N → ℂ) :
    0 ≤ spectralTailMass R X := by
  unfold spectralTailMass
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro k _
    by_cases hk : R ≤ k.val
    · simpa [hk] using binEnergy_nonneg (X k)
    · simp [hk]
  · exact Finset.sum_nonneg (fun k _ => binEnergy_nonneg (X k))

theorem spectralTailMass_le_one (R : ℕ) (X : Fin N → ℂ)
    (hE : 0 < ∑ k, binEnergy (X k)) : spectralTailMass R X ≤ 1 := by
  unfold spectralTailMass
  rw [div_le_iff₀ hE, one_mul]
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : R ≤ k.val
  · simp [hk]
  · simpa [hk] using binEnergy_nonneg (X k)

/-- Markov's inequality with the native unit-spacing spectral centroid. -/
theorem spectralTailMass_le_centroid_div {R : ℕ} (hR : 0 < R)
    (X : Fin N → ℂ) (hE : 0 < ∑ k, binEnergy (X k)) :
    spectralTailMass R X ≤ spectralCentroid 1 X / (R : ℝ) := by
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  apply (le_div_iff₀ hR').2
  unfold spectralTailMass spectralCentroid
  simp only [one_mul]
  rw [mul_comm _ (R : ℝ), ← mul_div_assoc]
  apply (div_le_div_iff_of_pos_right hE).2
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : R ≤ k.val
  · simp only [hk, ite_true]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (binEnergy_nonneg _)
  · simp only [hk, ite_false, mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (binEnergy_nonneg _)

/-- Uniform moment budget: the missed normalized power is at most min(1,M/R). -/
theorem spectralTailMass_le_min {R : ℕ} (hR : 0 < R)
    (X : Fin N → ℂ) (hE : 0 < ∑ k, binEnergy (X k))
    {M : ℝ} (hM : spectralCentroid 1 X ≤ M) :
    spectralTailMass R X ≤ min 1 (M / (R : ℝ)) := by
  have hr : 0 ≤ (R : ℝ) := Nat.cast_nonneg _
  exact le_min (spectralTailMass_le_one R X hE)
    ((spectralTailMass_le_centroid_div hR X hE).trans
      (div_le_div_of_nonneg_right hM hr))

/-- A spectrum supported at two designated bins, with power split 1-t,t. -/
def twoBinSpectrum (z r : Fin N) (t : ℝ) (k : Fin N) : ℂ :=
  if k = z then (Real.sqrt (1-t) : ℂ)
  else if k = r then (Real.sqrt t : ℂ) else 0

private theorem ofReal_sqrt_power {a : ℝ} (ha : 0 ≤ a) :
    binEnergy (Real.sqrt a : ℂ) = a := by
  rw [binEnergy, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt ha]

theorem twoBinSpectrum_power (z r : Fin N) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (k : Fin N) :
    binEnergy (twoBinSpectrum z r t k) =
      if k = z then 1-t else if k = r then t else 0 := by
  by_cases hz : k = z
  · simp only [twoBinSpectrum, hz, ite_true]
    exact ofReal_sqrt_power (sub_nonneg.mpr ht')
  · by_cases hr : k = r
    · subst k
      simp [twoBinSpectrum, hz, ofReal_sqrt_power ht]
    · simp [twoBinSpectrum, hz, hr, binEnergy]

/-- Exact native weighted energy, not a new probability carrier. -/
theorem twoBinSpectrum_weighted_power (z r : Fin N) (hzr : z ≠ r)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (w : Fin N → ℝ) :
    (∑ k, w k * binEnergy (twoBinSpectrum z r t k)) =
      w z * (1-t) + w r * t := by
  calc
    _ = ∑ k, ((if k = z then w z * (1-t) else 0) +
                (if k = r then w r * t else 0)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [twoBinSpectrum_power z r ht ht']
      by_cases hkz : k = z
      · subst k
        simp [hzr]
      · by_cases hkr : k = r
        · subst k
          simp [hzr.symm]
        · simp [hkz, hkr]
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp

theorem twoBinSpectrum_total (z r : Fin N) (hzr : z ≠ r)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (∑ k, binEnergy (twoBinSpectrum z r t k)) = 1 := by
  have h := twoBinSpectrum_weighted_power z r hzr ht ht' (fun _ => 1)
  simp only [one_mul] at h
  linarith only [h]

theorem twoBinSpectrum_centroid (z r : Fin N) (hzr : z ≠ r)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    spectralCentroid 1 (twoBinSpectrum z r t) =
      (z.val : ℝ) * (1-t) + (r.val : ℝ) * t := by
  unfold spectralCentroid
  rw [twoBinSpectrum_total z r hzr ht ht', div_one]
  simp only [one_mul]
  exact twoBinSpectrum_weighted_power z r hzr ht ht' (fun k => (k.val : ℝ))

theorem twoBinSpectrum_tail {R : ℕ} (z r : Fin N) (hzr : z ≠ r)
    (hz : z.val < R) (hr : R ≤ r.val)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    spectralTailMass R (twoBinSpectrum z r t) = t := by
  unfold spectralTailMass
  rw [twoBinSpectrum_total z r hzr ht ht', div_one]
  have h : (∑ k, if R ≤ k.val then binEnergy (twoBinSpectrum z r t k) else 0) =
      ∑ k, (if R ≤ k.val then 1 else 0) * binEnergy (twoBinSpectrum z r t k) := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : R ≤ k.val <;> simp [hk]
  rw [h, twoBinSpectrum_weighted_power z r hzr ht ht'
    (fun k => if R ≤ k.val then 1 else 0)]
  simp [not_le_of_gt hz, hr]

/-- The normalized tail bound is attained for every nonnegative budget and
every positive radius inside the grid. The witness is an actual finite signal
obtained by the existing inverse DFT, not a hypothetical distribution. -/
theorem exists_spectralTailMass_sharp {R : ℕ} (hR : 0 < R) (hRN : R < N)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ x : Fin N → ℂ, (∑ k, binEnergy (dftBin x k)) = 1 ∧
      spectralCentroid 1 (dftBin x) ≤ M ∧
      spectralTailMass R (dftBin x) = min 1 (M / (R : ℝ)) := by
  let _ : NeZero N := ⟨by omega⟩
  let z : Fin N := ⟨0, hR.trans hRN⟩
  let r : Fin N := ⟨R, hRN⟩
  have hzr : z ≠ r := by
    intro h
    have he := congrArg Fin.val h
    change 0 = R at he
    omega
  let t : ℝ := min 1 (M / (R : ℝ))
  have hr : 0 < (R : ℝ) := by exact_mod_cast hR
  have ht : 0 ≤ t := le_min zero_le_one (div_nonneg hM hr.le)
  have ht' : t ≤ 1 := min_le_left _ _
  have htM : (R : ℝ) * t ≤ M := by
    calc
      _ ≤ (R : ℝ) * (M / (R : ℝ)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hr.le
      _ = M := by field_simp [hr.ne']
  let X := twoBinSpectrum z r t
  have hx : dftBin (idftBin X) = X := funext (dftBin_idftBin X)
  refine ⟨idftBin X, ?_, ?_, ?_⟩
  · rw [hx]
    exact twoBinSpectrum_total z r hzr ht ht'
  · rw [hx, twoBinSpectrum_centroid z r hzr ht ht']
    have hz0 : z.val = 0 := rfl
    have hrR : r.val = R := rfl
    rw [hz0, hrR, Nat.cast_zero, zero_mul, zero_add]
    exact htM
  · rw [hx]
    exact twoBinSpectrum_tail z r hzr hR (le_refl R) ht ht'

/-- Norm conservation alone cannot control the missed power: on every
positive-radius grid, two spectra of total power one have complementary tails.
Both are realizable by the native DFT via its inverse. -/
theorem exists_equal_power_opposite_tails {R : ℕ} (hR : 0 < R) (hRN : R < N) :
    ∃ x y : Fin N → ℂ,
      (∑ k, binEnergy (dftBin x k)) = 1 ∧
      (∑ k, binEnergy (dftBin y k)) = 1 ∧
      (∑ i, binEnergy (x i)) = (∑ i, binEnergy (y i)) ∧
      spectralTailMass R (dftBin x) = 0 ∧ spectralTailMass R (dftBin y) = 1 := by
  let _ : NeZero N := ⟨by omega⟩
  obtain ⟨x, hx, _, hxt⟩ := exists_spectralTailMass_sharp hR hRN (M := 0) le_rfl
  have hr : 0 < (R : ℝ) := by exact_mod_cast hR
  obtain ⟨y, hy, _, hyt⟩ := exists_spectralTailMass_sharp hR hRN (M := (R : ℝ)) hr.le
  have hxE := dftBin_energy x
  have hyE := dftBin_energy y
  rw [hx] at hxE
  rw [hy] at hyE
  refine ⟨x, y, hx, hy, ?_, ?_, ?_⟩
  · have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
    exact mul_left_cancel₀ hn (hxE.symm.trans hyE)
  · simpa using hxt
  · simpa [hr.ne'] using hyt

/-- Concrete detector fixture: budget 1, radius 3, on a four-bin grid. -/
theorem spectralTailMass_four_bin_fixture :
    ∃ x : Fin 4 → ℂ, (∑ k, binEnergy (dftBin x k)) = 1 ∧
      spectralCentroid 1 (dftBin x) ≤ 1 ∧ spectralTailMass 3 (dftBin x) = 1/3 := by
  obtain ⟨x, hE, hM, ht⟩ := exists_spectralTailMass_sharp (N := 4) (R := 3)
    (by decide) (by decide) (M := 1) (by norm_num)
  have hmin : min (1 : ℝ) (1 / ((3 : ℕ) : ℝ)) = 1/3 := min_eq_right (by norm_num)
  rw [hmin] at ht
  exact ⟨x, hE, hM, ht⟩

end WaveLib.Spectrum
