/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: 0BSD
Authors: Sven Hardy Benson
-/
module

public import WaveLib.Sampling.Unwrap
public import WaveLib.Seed.Frequency

/-! # Frequency from noisy wrapped phase

Phase is read in radians modulo `2 * π`, each reading within `ε` radians. Frequencies are in cycles
per sample, so `1 / 2` is the Nyquist edge.

* `isLeast_frequencyError`: for a steady tone of unknown phase and frequency in `[-F, F]`, if
  `F + ε / π < 1 / 2` then the best worst-case frequency error from samples `0, ..., n` is exactly
  `min F (ε / (π * n))`, and unwrapping reaches it.
* `exists_bounded_cycleError_iff`: for a signal whose frequency may change from sample to sample
  within `[-F, F]`, some decoder counts its phase with bounded error for ever if and only if
  `F + ε / π < 1 / 2`. Reading noise of `ε` radians narrows the usable band by `ε / π`.

For a steady tone the band condition is sufficient only: long records tolerate more.
-/

@[expose] public section

noncomputable section

open Real WaveLib.Sampling

namespace WaveLib.Frequency

/-- The circle of phases in radians has positive length. -/
local instance fact_two_pi_pos : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

variable {F ε C : ℝ} {n : ℕ}

/-- Steady tone with frequency in `[-F, F]`, any starting phase, readings within `ε` radians at the
samples `0, ..., n`: `D` reports the frequency with error at most `C`. Later readings may be
anything, so `D` can only rely on the first `n + 1`. -/
def MeasuresToneWithin (F ε : ℝ) (n : ℕ) (D : (ℕ → AddCircle (2 * π)) → ℝ) (C : ℝ) : Prop :=
  ∀ f φ y, |f| ≤ F → (∀ k ≤ n, ‖y k - (phaseAdvance f φ k : AddCircle (2 * π))‖ ≤ ε) → |D y - f| ≤ C

/-- Unwrapped phase change divided by elapsed time, in cycles per sample. -/
def frequencyEstimate (n : ℕ) (y : ℕ → AddCircle (2 * π)) : ℝ :=
  unwrap y n / (2 * π * n)

theorem slewWithin_phaseAdvance {f : ℝ} (hf : |f| ≤ F) (φ : ℝ) :
    SlewWithin (phaseAdvance f φ) (angularFrequency F) := fun k => by
  have h : difference (phaseAdvance f φ) k = 2 * π * f := by
    simp only [difference, phaseAdvance, angularFrequency]
    push_cast
    ring
  rw [h, abs_mul, abs_of_pos two_pi_pos, angularFrequency]
  exact mul_le_mul_of_nonneg_left hf two_pi_pos.le

/-- The noise limit in radians per sample is a band limit in cycles per sample. -/
theorem band_iff : F + ε / π < 1 / 2 ↔ 2 * angularFrequency F + 4 * ε < 2 * π := by
  have h : 2 * angularFrequency F + 4 * ε = 4 * π * (F + ε / π) := by
    have := pi_ne_zero
    unfold angularFrequency
    field_simp
    ring
  rw [h]
  constructor <;> intro h' <;> nlinarith [pi_pos]

theorem measuresToneWithin_frequencyEstimate (h : F + ε / π < 1 / 2) (hn : 0 < n) :
    MeasuresToneWithin F ε n (frequencyEstimate n) (ε / (π * n)) := fun f φ y hf hy => by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hπn : 0 < 2 * π * n := by positivity
  have key := abs_unwrap_sub_le (band_iff.mp h) (slewWithin_phaseAdvance hf φ) hy
  have hchange : phaseAdvance f φ n - phaseAdvance f φ 0 = f * (2 * π * n) := by
    simp only [phaseAdvance, angularFrequency]
    push_cast
    ring
  rw [hchange] at key
  have h₁ : frequencyEstimate n y - f = (unwrap y n - f * (2 * π * n)) / (2 * π * n) := by
    rw [frequencyEstimate, sub_div, mul_div_cancel_right₀ _ hπn.ne']
  rw [h₁, abs_div, abs_of_pos hπn, div_le_iff₀ hπn]
  refine key.trans_eq ?_
  field_simp

/-- Two tones of opposite frequency, both of whose phases stay within `ε` of zero. -/
theorem min_le_frequencyError (hF : 0 ≤ F) (hε : 0 ≤ ε) (hn : 0 < n)
    {D : (ℕ → AddCircle (2 * π)) → ℝ} (hD : MeasuresToneWithin F ε n D C) :
    min F (ε / (π * n)) ≤ C := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hπn : 0 < π * n := by positivity
  have ht₀ : 0 ≤ min F (ε / (π * n)) := le_min hF (by positivity)
  have htF : min F (ε / (π * n)) ≤ F := min_le_left _ _
  have htε : min F (ε / (π * n)) * (π * n) ≤ ε := (le_div_iff₀ hπn).mp (min_le_right _ _)
  generalize min F (ε / (π * n)) = t at *
  have hread : ∀ s, |s| = t → ∀ k ≤ n,
      ‖((0 : ℝ) : AddCircle (2 * π)) - (phaseAdvance s (-(s * (π * n))) k : AddCircle (2 * π))‖
        ≤ ε := by
    intro s hs k hk
    refine (norm_coe_sub_coe_le _ _).trans ?_
    have h₁ : 0 - phaseAdvance s (-(s * (π * n))) k = s * (π * (n - 2 * k)) := by
      simp only [phaseAdvance, angularFrequency]
      ring
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
    have hk₀ : (0 : ℝ) ≤ k := k.cast_nonneg
    have h₂ : |(n : ℝ) - 2 * k| ≤ n := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [h₁, abs_mul, hs, abs_mul, abs_of_pos pi_pos]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ pi_pos.le) ht₀).trans htε
  have hp := abs_le.mp (hD t _ (fun _ => ((0 : ℝ) : AddCircle (2 * π)))
    (by rwa [abs_of_nonneg ht₀]) (hread t (abs_of_nonneg ht₀)))
  have hm := abs_le.mp (hD (-t) _ (fun _ => ((0 : ℝ) : AddCircle (2 * π)))
    (by rwa [abs_neg, abs_of_nonneg ht₀]) (hread (-t) (by rw [abs_neg, abs_of_nonneg ht₀])))
  linarith

/-- The best worst-case frequency error from `n + 1` noisy wrapped phases of a steady tone. -/
theorem isLeast_frequencyError (hF : 0 ≤ F) (hε : 0 ≤ ε) (h : F + ε / π < 1 / 2) (hn : 0 < n) :
    IsLeast {C | ∃ D, MeasuresToneWithin F ε n D C} (min F (ε / (π * n))) := by
  refine ⟨?_, fun C ⟨D, hD⟩ => min_le_frequencyError hF hε hn hD⟩
  rcases min_choice F (ε / (π * n)) with hm | hm <;> rw [hm]
  · exact ⟨fun _ => 0, fun f _ _ hf _ => by simpa using hf⟩
  · exact ⟨_, measuresToneWithin_frequencyEstimate h hn⟩

/-- Noise of `ε` radians narrows the band in which the phase of a signal of changing frequency can
be followed for ever, by exactly `ε / π` cycles per sample. -/
theorem exists_bounded_cycleError_iff (hF : 0 < F) (hε : 0 ≤ ε) :
    (∃ C, ∀ n, ∃ D, RecoversWithin (2 * π) (angularFrequency F) ε n D C) ↔ F + ε / π < 1 / 2 :=
  (exists_bounded_error_iff (mul_pos two_pi_pos hF) hε).trans band_iff.symm

end WaveLib.Frequency
