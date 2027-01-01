/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: 0BSD
Authors: Sven Hardy Benson
-/
module

import WaveLib.ATC.JetCancellation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# Independent direct-import controls for the cancellation interface
-/

noncomputable section

open scoped BigOperators
open Polynomial
open WaveLib.ATC.JetCancellation

namespace WaveLib.ATC.JetCancellationTest

/-- The second finite difference has exact cancellation order two. -/
theorem second_difference_exact :
    let h : Fin 3 → ℝ := fun i ↦ if i = 1 then -2 else 1
    (X - C (1 : ℝ)) ^ 2 ∣ tapPolynomial h ∧
      ¬ (X - C (1 : ℝ)) ^ 3 ∣ tapPolynomial h := by
  let h : Fin 3 → ℝ := fun i ↦ if i = 1 then -2 else 1
  change (X - C (1 : ℝ)) ^ 2 ∣ tapPolynomial h ∧
    ¬ (X - C (1 : ℝ)) ^ 3 ∣ tapPolynomial h
  have h0 : tapJet h 0 = 0 := by
    rw [zeroth_jet_eq_dc]
    norm_num [h, WaveLib.FIR.tapDCGain, Fin.sum_univ_three]
  have h1 : tapJet h 1 = 0 := by
    rw [first_jet_eq_weighted]
    norm_num [h, Fin.sum_univ_three]
  have h2 : tapJet h 2 = 2 := by
    have ha : Nat.descFactorial 0 2 = 0 := by decide
    have hb : Nat.descFactorial 1 2 = 0 := by decide
    have hc : Nat.descFactorial 2 2 = 2 := by decide
    norm_num [tapJet, h, Fin.sum_univ_three, ha, hb, hc]
  refine ⟨(tap_pow_dvd_iff h 2).2 ?_, ?_⟩
  · intro k hk
    interval_cases k <;> assumption
  · intro hd
    have hz := (tap_pow_dvd_iff h 3).1 hd 2 (by decide)
    rw [h2] at hz
    norm_num at hz

/-- Empty FIR tables have every finite cancellation factor. -/
theorem empty_tap_boundary (r : ℕ) (h : Fin 0 → ℝ) :
    (X - C (1 : ℝ)) ^ r ∣ tapPolynomial h := by
  simp [tapPolynomial]

/-- No constraints arise at requested order zero, even for a nonzero filter. -/
theorem order_zero_boundary {K : ℕ} (h : Fin K → ℝ) :
    (X - C (1 : ℝ)) ^ 0 ∣ tapPolynomial h := by simp

/-- The rational version is available independently of real-valued FIR hardware. -/
theorem rational_high_jet_boundary (p : ℚ[X]) (r : ℕ) (hr : p.natDegree < r)
    (h : ∀ k < r, coefficientJet p k = 0) : p = 0 :=
  eq_zero_of_high_jets p r hr h

end WaveLib.ATC.JetCancellationTest
