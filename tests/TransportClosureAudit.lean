/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: 0BSD
Authors: Sven Hardy Benson
-/
import WaveLib.Seed.TransportClosure

open WaveLib.TransportClosure

/-- A nonzero pressure/expansion state can satisfy the current balance while
failing the projected energy balance. -/
theorem transport_balance_counterexample :
    (-1 : ℚ) + 1 * 1 = 0 ∧ (-1 : ℚ) + (1 + 1) * 1 ≠ 0 := by norm_num

/-- A consistent, nonzero mode of the linear balance/constitutive subsystem.
This is a rational algebraic test, not a fluid simulation. The slower wave
has second time derivative 1 and second space derivative 4. -/
theorem transport_wrong_wave_coefficient :
    (1 : ℚ) * 1 + 1 * (2 * (-1 / 2)) = 0 ∧
    (1 + 3 : ℚ) * (1 * (-1 / 2)) + 2 * 1 = 0 ∧
    (1 : ℚ) = 1 * 1 ∧
    (1 : ℚ) * (1 * 1) = (1 / (1 + 3) * 1) * (2 * (2 * 1)) ∧
    (1 : ℚ) * (1 * 1) ≠ 1 * (2 * (2 * 1)) := by norm_num

/-- A typed instantiation of the operator theorem on the rational mode.
Time differentiation is represented by multiplier 1 and spatial
differentiation by multiplier 2; they commute exactly. -/
example :
    let T : ℚ →ₗ[ℚ] ℚ := LinearMap.id
    let X : ℚ →ₗ[ℚ] ℚ := (2 : ℚ) • LinearMap.id
    T (T 1) = (1 / (1 + 3) * 1 : ℚ) • X (X 1) := by
  dsimp only
  apply wave_closure (timeE := LinearMap.id) (timeV := LinearMap.id)
    (div := (2 : ℚ) • LinearMap.id) (grad := (2 : ℚ) • LinearMap.id)
    (comm := fun w => by simp) (rho := 1) (pressure := 3)
    (stiffness := 1) (r := 1) (q := 1) (v := -1 / 2)
  all_goals norm_num [LinearMap.smul_apply, smul_eq_mul]

/-- Pressureless and zero-stiffness limits permit the uncorrected coefficient. -/
example (rho : ℚ) (hn : rho ≠ 0) :
    rho / (rho + 0) * 5 = 5 := by
  apply (coefficient_eq_stiffness_iff rho 0 5 (by simpa using hn)).mpr
  simp

/-- Zero inertia is not excluded by the first-order balance subsystem. The
undivided identity remains meaningful; solving by division is not justified. -/
theorem transport_singular_inertia_control :
    (0 : ℚ) + 1 * 0 = 0 ∧ (1 + (-1) : ℚ) * 2 + 0 = 0 ∧
    (1 + (-1) : ℚ) = 0 := by norm_num

#print axioms WaveLib.TransportClosure.residual_difference
#print axioms WaveLib.TransportClosure.balance_compatibility
#print axioms WaveLib.TransportClosure.pressure_or_expansion_zero
#print axioms WaveLib.TransportClosure.scaled_wave_closure
#print axioms WaveLib.TransportClosure.wave_closure
#print axioms WaveLib.TransportClosure.coefficient_eq_stiffness_iff
#print axioms WaveLib.TransportClosure.spectral_wave_closure
#print axioms transport_balance_counterexample
#print axioms transport_wrong_wave_coefficient
#print axioms transport_singular_inertia_control
