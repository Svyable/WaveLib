/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: 0BSD
Authors: Sven Hardy Benson
-/
module

public import WaveLib.Seed.Spectrum

/-!
# Compatible balance laws and the linear wave coefficient

A conditional algebraic certificate, not a model of a new medium. A common
density appearing in both a current balance and an energy balance needs a
compatibility condition. For constant background coefficients, a commuting
time derivative / divergence pair yields a second-order scalar equation.

Motivated by Roy D. Herbert's *Chronoflux Research Initiative: Dilation Theory
and the Chronoflux Framework as a Covariant Transport System with Gravitational
Closure* (2022), equations (7), (11), and (26)–(30):
https://www.academia.edu/143407849/Chronoflux_Research_Initiative_Dilation_Theory_and_the_Chronoflux_Framework_as_a_Covariant_Transport_System_with_Gravitational_Closure

The statements below are independent mathematical derivations conditional on
those equations, not empirical validation, a tensor-field formalization or a
claim about the entire theory. In particular the two densities must denote
the same scalar for the compatibility result. Commutation and linearity are
explicit hypotheses, not derived differentiability of arbitrary fields.
-/

@[expose] public section

noncomputable section

namespace WaveLib.TransportClosure

variable {K : Type*} [Field K]

/-- The two residuals differ by pressure times expansion. -/
theorem residual_difference (rate rho pressure expansion : K) :
    (rate + (rho + pressure) * expansion) - (rate + rho * expansion) =
      pressure * expansion := by ring

/-- With a common transported scalar, both balances hold exactly when the
current balance holds and pressure times expansion vanishes. -/
theorem balance_compatibility (rate rho pressure expansion : K) :
    (rate + rho * expansion = 0 ∧ rate + (rho + pressure) * expansion = 0) ↔
      (rate + rho * expansion = 0 ∧ pressure * expansion = 0) := by
  have hd := residual_difference rate rho pressure expansion
  constructor
  · rintro ⟨hc, he⟩
    rw [hc, he, sub_zero] at hd
    exact ⟨hc, hd.symm⟩
  · rintro ⟨hc, hp⟩
    rw [hc, hp, sub_zero] at hd
    exact ⟨hc, hd⟩

/-- One cannot have nonzero pressure and nonzero expansion with both
homogeneous balances for the same scalar. -/
theorem pressure_or_expansion_zero (rate rho pressure expansion : K)
    (hc : rate + rho * expansion = 0)
    (he : rate + (rho + pressure) * expansion = 0) :
    pressure = 0 ∨ expansion = 0 :=
  mul_eq_zero.mp ((balance_compatibility rate rho pressure expansion).mp ⟨hc, he⟩).2

section
variable {E V : Type*} [AddCommGroup E] [Module K E]
  [AddCommGroup V] [Module K V]

/-- Elimination without division: for constant coefficients, conservation
of the scalar, momentum balance, and linear pressure closure give a
second-order scalar relation. `div` and `grad` may have different domain
and codomain; time differentiation commutes with divergence. No spatial
differentiability or commutation claim is hidden in the notation. -/
theorem scaled_wave_closure (timeE : E →ₗ[K] E) (timeV : V →ₗ[K] V)
    (div : V →ₗ[K] E) (grad : E →ₗ[K] V)
    (comm : ∀ w, timeE (div w) = div (timeV w))
    (rho pressure stiffness : K) (r q : E) (v : V)
    (hc : timeE r + rho • div v = 0)
    (hm : (rho + pressure) • timeV v + grad q = 0)
    (hq : q = stiffness • r) :
    (rho + pressure) • timeE (timeE r) = (rho * stiffness) • div (grad r) := by
  have hr : timeE r = -(rho • div v) := by
    calc
      timeE r = (timeE r + rho • div v) - rho • div v := by abel
      _ = -(rho • div v) := by rw [hc, zero_sub]
  have hv : (rho + pressure) • timeV v = -(grad q) := by
    calc
      (rho + pressure) • timeV v =
          ((rho + pressure) • timeV v + grad q) - grad q := by abel
      _ = -(grad q) := by rw [hm, zero_sub]
  have hfirst : timeE (timeE r) = -(rho • div (timeV v)) := by
    calc
      timeE (timeE r) = timeE (-(rho • div v)) := congrArg timeE hr
      _ = -(rho • div (timeV v)) := by rw [map_neg, map_smul, comm]
  calc
    (rho + pressure) • timeE (timeE r) =
        -(rho • div ((rho + pressure) • timeV v)) := by
      rw [hfirst]
      simp only [smul_neg, map_smul, smul_smul, mul_comm (rho + pressure) rho]
    _ = rho • div (grad q) := by rw [hv, map_neg, smul_neg, neg_neg]
    _ = (rho * stiffness) • div (grad r) := by
      rw [hq, map_smul, map_smul, smul_smul]

/-- Dividing the scaled identity is justified only when inertial density is
nonzero. The coefficient multiplying the spatial operator is
`rho / (rho + pressure) * stiffness`, rather than stiffness in general. -/
theorem wave_closure (timeE : E →ₗ[K] E) (timeV : V →ₗ[K] V)
    (div : V →ₗ[K] E) (grad : E →ₗ[K] V)
    (comm : ∀ w, timeE (div w) = div (timeV w))
    (rho pressure stiffness : K) (r q : E) (v : V)
    (hc : timeE r + rho • div v = 0)
    (hm : (rho + pressure) • timeV v + grad q = 0)
    (hq : q = stiffness • r) (hn : rho + pressure ≠ 0) :
    timeE (timeE r) = (rho / (rho + pressure) * stiffness) • div (grad r) := by
  have h := congrArg (fun w : E => (rho + pressure)⁻¹ • w)
    (scaled_wave_closure timeE timeV div grad comm rho pressure stiffness r q v hc hm hq)
  simp only [smul_smul, inv_mul_cancel₀ hn, one_smul] at h
  have hk : (rho + pressure)⁻¹ * (rho * stiffness) =
      rho / (rho + pressure) * stiffness := by
    rw [div_eq_mul_inv]
    ring
  rwa [hk] at h

end

/-- Exact criterion for replacing the corrected coefficient by the
constitutive coefficient. The nonzero inertia assumption rules out the
totalized-division singular case. -/
theorem coefficient_eq_stiffness_iff (rho pressure stiffness : K)
    (hn : rho + pressure ≠ 0) :
    rho / (rho + pressure) * stiffness = stiffness ↔ pressure * stiffness = 0 := by
  rw [div_mul_eq_mul_div, div_eq_iff hn]
  constructor
  · intro h
    linear_combination -h
  · intro h
    linear_combination -h

/-- Native finite-signal spectral coefficients preserve the corrected
second-order relation. This is a client of the existing DFT convention,
not a claim that a particular discrete derivative represents continuum
physics. -/
theorem spectral_wave_closure {N : ℕ} {U : Type*} [AddCommGroup U] [Module ℂ U]
    (timeE : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ)) (timeV : U →ₗ[ℂ] U)
    (div : U →ₗ[ℂ] (Fin N → ℂ)) (grad : (Fin N → ℂ) →ₗ[ℂ] U)
    (comm : ∀ w, timeE (div w) = div (timeV w))
    (rho pressure stiffness : ℂ) (r q : Fin N → ℂ) (v : U)
    (hc : timeE r + rho • div v = 0)
    (hm : (rho + pressure) • timeV v + grad q = 0)
    (hq : q = stiffness • r) (hn : rho + pressure ≠ 0) (k : Fin N) :
    WaveLib.Spectrum.dftBin (timeE (timeE r)) k =
      (rho / (rho + pressure) * stiffness) *
        WaveLib.Spectrum.dftBin (div (grad r)) k := by
  rw [wave_closure timeE timeV div grad comm rho pressure stiffness r q v hc hm hq hn]
  simp only [WaveLib.Spectrum.dftBin, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

end WaveLib.TransportClosure
