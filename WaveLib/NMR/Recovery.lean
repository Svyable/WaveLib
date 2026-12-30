-- SPDX-License-Identifier: 0BSD
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # Matched-time log-echo inversion
The coefficient b includes the squared gradient-frequency scale.
The unknown common log gain includes transverse relaxation. -/
namespace WaveLib.NMR
noncomputable section

def estimate (y₁ y₂ b₁ b₂ : ℝ) := (y₂ - y₁) / (b₁ - b₂)

theorem log_signal (A R T D b : ℝ) (hA : 0 < A) :
    Real.log (A * Real.exp (-R*T-D*b)) = (Real.log A - R*T) - D*b := by
  rw [Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

theorem error_identity (c D b₁ b₂ u v : ℝ) (h : b₂ < b₁) :
    estimate (c-D*b₁+u) (c-D*b₂+v) b₁ b₂ - D = (v-u)/(b₁-b₂) := by
  unfold estimate
  have hn := (sub_pos.mpr h).ne'
  field_simp
  ring

theorem recover (c D b₁ b₂ : ℝ) (h : b₂ < b₁) :
    estimate (c-D*b₁) (c-D*b₂) b₁ b₂ = D := by
  apply sub_eq_zero.mp
  simpa using error_identity c D b₁ b₂ 0 0 h

theorem robust (c D b₁ b₂ u v ε : ℝ) (h : b₂ < b₁)
    (hu : |u| ≤ ε) (hv : |v| ≤ ε) :
    |estimate (c-D*b₁+u) (c-D*b₂+v) b₁ b₂ - D| ≤ 2*ε/(b₁-b₂) := by
  rw [error_identity c D b₁ b₂ u v h, abs_div, abs_of_pos (sub_pos.mpr h)]
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr h).le
  obtain ⟨h₁, h₂⟩ := abs_le.mp hu
  obtain ⟨h₃, h₄⟩ := abs_le.mp hv
  rw [abs_le]
  constructor <;> linarith

theorem attained (c D b₁ b₂ ε : ℝ) (h : b₂ < b₁) (he : 0 ≤ ε) :
    |estimate (c-D*b₁+ -ε) (c-D*b₂+ε) b₁ b₂ - D| = 2*ε/(b₁-b₂) := by
  rw [error_identity c D b₁ b₂ (-ε) ε h, show ε - -ε = 2*ε by ring,
    abs_of_nonneg (div_nonneg (by positivity) (sub_pos.mpr h).le)]

end
end WaveLib.NMR
