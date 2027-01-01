-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.Seed.DriftRecovery
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exact gain recovery limits with a bending baseline

Three equally spaced samples have unknown endpoint baselines. Their midpoint
baseline can depart from the chord by up to δ, independently of read errors ε.
This deterministic curvature budget is in signal units, not a derivative bound.
-/

@[expose] public noncomputable section
namespace WaveLib.Metrics.Drift

/-- The baseline need not be affine at the middle reading. -/
def CurvedFits (x y : Fin 3 → ℝ) (ε δ g : ℝ) : Prop :=
  0 ≤ g ∧ ∃ a b c : ℝ, |c| ≤ δ ∧
    |y 0 - (g * x 0 + a)| ≤ ε ∧
    |y 1 - (g * x 1 + (a + b) / 2 + c)| ≤ ε ∧
    |y 2 - (g * x 2 + b)| ≤ ε

/-- The two error models generate exactly the same observations for each gain. -/
theorem curved_iff (x y : Fin 3 → ℝ) {ε δ : ℝ} (he : 0 ≤ ε) (hd : 0 ≤ δ) (g : ℝ) :
    CurvedFits x y ε δ g ↔
      Fits (fun i : Fin 3 => (i.val : ℝ) / 2) x y (ε + δ / 2) g := by
  constructor
  · rintro ⟨hg, a, b, c, hc, ha, hm, hb⟩
    simp only [abs_le] at hc ha hm hb
    refine ⟨hg, a + c / 2, b + c / 2, ?_⟩
    intro i
    fin_cases i <;> norm_num [abs_le] <;> constructor <;> linarith
  · rintro ⟨hg, a, b, h⟩
    have ha := abs_le.mp (h 0)
    have hm := abs_le.mp (h 1)
    have hb := abs_le.mp (h 2)
    norm_num at ha hm hb
    let z := y 1 - g * x 1 - ((y 0 - g * x 0) + (y 2 - g * x 2)) / 2
    have hz : -(2 * ε + δ) ≤ z ∧ z ≤ 2 * ε + δ := by
      dsimp [z]
      constructor <;> linarith
    obtain ⟨c, hc, hr⟩ : ∃ c : ℝ, |c| ≤ δ ∧ |z - c| ≤ 2 * ε := by
      by_cases up : δ ≤ z
      · exact ⟨δ, by rw [abs_of_nonneg hd], abs_le.mpr ⟨by linarith, by linarith⟩⟩
      by_cases lo : z ≤ -δ
      · exact ⟨-δ, by rw [abs_neg, abs_of_nonneg hd], abs_le.mpr ⟨by linarith, by linarith⟩⟩
      exact ⟨z, abs_le.mpr ⟨by linarith, by linarith⟩, by rw [sub_self, abs_zero]; linarith⟩
    have bound := abs_le.mp hr
    dsimp [z] at bound
    refine ⟨hg, y 0 - g * x 0 + (z - c) / 2, y 2 - g * x 2 + (z - c) / 2, c,
      hc, ?_, ?_, ?_⟩ <;> apply abs_le.mpr <;> dsimp [z] <;> constructor <;> linarith

/-- Exact minimax test for decay gain, including the noiseless curvature floor. -/
theorem curved_decay_iff {q ε δ R : ℝ} (hq : q < 1) (he : 0 ≤ ε) (hd : 0 ≤ δ) :
    (∃ decode : (Fin 3 → ℝ) → ℝ, ∀ y g,
      CurvedFits (fun i => WaveLib.Waveforms.exponentialDecay 1 q i.val) y ε δ g →
      |decode y - g| ≤ R) ↔ 4 * (ε + δ / 2) / (1 - q) ^ 2 ≤ R := by
  simp only [curved_iff _ _ he hd]
  exact exponential_iff hq (by linarith : 0 ≤ ε + δ / 2)

end WaveLib.Metrics.Drift
