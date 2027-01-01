-- SPDX-License-Identifier: 0BSD
module

public import integration.RobustMeasurement

/-!
# Pricing announced dropouts and unlocated errors in sparse sensing

The receiver sees the mask. One measurement design protects against every
admissible split of a redundancy budget between dropouts and arbitrary
errors, with no assumption of independence. Measurements are exact reals.
-/

@[expose] public noncomputable section
namespace WaveLib.SparseRecovery

variable {N M s k r : ℕ}

/-- The trade is valid sensor by sensor, even away from optimal designs. -/
theorem two_erasures_iff_one_error (A : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ)) (s k r : ℕ) :
    JointIdentifies A s k (r + 2) ↔ JointIdentifies A s (k + 1) r := by
  rw [jointIdentifies_iff, jointIdentifies_iff,
    show r + 2 + 2 * k = r + 2 * (k + 1) by omega]

/-- A single coded moment sensor attains every feasible joint budget. -/
theorem coded_moments_joint (hc : min N (2 * s) ≤ M - (r + 2 * k)) :
    JointIdentifies ((evalReadings (min N (2 * s)) M).comp
      (moments N (min N (2 * s)))) s k r := by
  apply (jointIdentifies_iff _ _ _ _).mpr
  intro z hz he
  have hrec := (moments_recover_iff N (min N (2 * s)) s).mpr le_rfl
  exact (recovers_iff_kernel _ _).mp hrec z hz
    (evalReadings_sparse hc (moments N (min N (2 * s)) z) he)

/-- Exactly one extra reading per announced erasure and two per hidden
error are necessary and sufficient when s and N are positive. The natural
subtraction formula also holds for the singleton signal class. -/
theorem joint_measurement_count_iff (N M s k r : ℕ) :
    (∃ A : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ), JointIdentifies A s k r) ↔
      min N (2 * s) ≤ M - (r + 2 * k) := by
  constructor
  · rintro ⟨A, h⟩
    exact support_measurement_lower_bound ((jointIdentifies_iff A s k r).mp h)
  · exact fun h => ⟨_, coded_moments_joint h⟩

/-- Two spikes among eight samples, one dropout and one hidden error.
Seven readings suffice and six fail. Concealing the dropout location as
a second arbitrary error makes even seven insufficient. -/
theorem seven_readings :
    (∃ A : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 7 → ℝ), JointIdentifies A 2 1 1) ∧
    (¬ ∃ A : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ), JointIdentifies A 2 1 1) ∧
    ¬ ∃ A : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 7 → ℝ), FaultIdentifies A 2 2 := by
  rw [joint_measurement_count_iff, joint_measurement_count_iff, fault_measurement_count_iff]
  decide

/-- Smallest nonempty signal dimension where one erasure and one hidden
error have different feasibility, including a one-reading lower control. -/
theorem known_location_matters :
    (∃ A : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ), JointIdentifies A 1 0 1) ∧
    (¬ ∃ A : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ), JointIdentifies A 1 0 1) ∧
    ¬ ∃ A : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ), FaultIdentifies A 1 1 := by
  rw [joint_measurement_count_iff, joint_measurement_count_iff, fault_measurement_count_iff]
  decide

end WaveLib.SparseRecovery
