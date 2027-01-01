/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: 0BSD
Authors: Sven Hardy Benson
-/
module

public import WaveLib.Seed.FIR
public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# FIR cancellation jets at unit response

A finite tap sequence gives a polynomial in the formal delay variable X.
Vanishing of its first r falling-factorial moments is precisely divisibility
by (X - 1)^r. This is finite algebra: it does not assert a continuous-time
frequency domain or a physical filter guarantee.

The root-multiplicity implication is the existing Mathlib result
`Polynomial.lt_rootMultiplicity_iff_isRoot_iterate_derivative`.
We adapt it to actual coefficient sums and the native FIR tap/DC API.
The arithmetic-tensor research ledger ATC-W001 supplies thematic inspiration,
not an arithmetic conjecture or donor proof.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Polynomial

namespace WaveLib.ATC.JetCancellation

section PolynomialJets

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

/-- A derivative at one, expressed directly as a falling-factorial coefficient jet. -/
def coefficientJet (p : R[X]) (k : ℕ) : R :=
  ∑ i ∈ p.support, p.coeff i * (Nat.descFactorial i k : R)

private theorem eval_sum_jet {ι : Type*} (s : Finset ι) (a : ι → R)
    (n : ι → ℕ) (k : ℕ) :
    (derivative^[k] (∑ i ∈ s, C (a i) * X ^ n i)).eval (1 : R) =
      ∑ i ∈ s, a i * (Nat.descFactorial (n i) k : R) := by
  simp only [iterate_derivative_sum, iterate_derivative_C_mul,
    iterate_derivative_X_pow_eq_C_mul, eval_finsetSum, eval_mul, eval_C,
    eval_pow, eval_X, one_pow, mul_one]

/-- The falling-factorial formula includes all orders, even orders above degree. -/
theorem eval_derivative_eq_jet (p : R[X]) (k : ℕ) :
    (derivative^[k] p).eval (1 : R) = coefficientJet p k := by
  calc
    _ = (derivative^[k] (∑ i ∈ p.support, C (p.coeff i) * X ^ i)).eval (1 : R) :=
      congrArg (fun q : R[X] ↦ (derivative^[k] q).eval (1 : R))
        p.as_sum_support_C_mul_X_pow
    _ = _ := eval_sum_jet p.support p.coeff id k

/-- Divisibility by a unit-response cancellation factor iff its lower derivatives vanish.
This covers the zero polynomial and order zero without assigning a finite order to zero. -/
theorem pow_dvd_iff_derivatives (p : R[X]) (r : ℕ) :
    (X - C (1 : R)) ^ r ∣ p ↔ ∀ k < r, (derivative^[k] p).eval (1 : R) = 0 := by
  by_cases hp : p = 0
  · subst p
    simp [iterate_derivative_zero]
  cases r with
  | zero => simp
  | succ n =>
    have hm := Polynomial.lt_rootMultiplicity_iff_isRoot_iterate_derivative
      (t := (1 : R)) (n := n) hp
    constructor
    · intro hd k hk
      have hr : n + 1 ≤ p.rootMultiplicity (1 : R) :=
        (Polynomial.le_rootMultiplicity_iff hp).2 hd
      exact hm.mp (Nat.lt_of_succ_le hr) k (Nat.le_of_lt_succ hk)
    · intro hj
      have hr : n < p.rootMultiplicity (1 : R) :=
        hm.mpr fun k hk ↦ hj k (Nat.lt_succ_of_le hk)
      exact (Polynomial.le_rootMultiplicity_iff hp).1 (Nat.succ_le_of_lt hr)

/-- Exact finite coefficient test for all powers of the unit-response factor. -/
theorem pow_dvd_iff_coefficientJet (p : R[X]) (r : ℕ) :
    (X - C (1 : R)) ^ r ∣ p ↔ ∀ k < r, coefficientJet p k = 0 := by
  rw [pow_dvd_iff_derivatives]
  simp only [eval_derivative_eq_jet]

/-- Cancellation order greater than the polynomial degree forces the zero polynomial. -/
theorem eq_zero_of_high_jets (p : R[X]) (r : ℕ) (hr : p.natDegree < r)
    (h : ∀ k < r, coefficientJet p k = 0) : p = 0 := by
  by_contra hp
  have hd := (pow_dvd_iff_coefficientJet p r).2 h
  have hdeg := Polynomial.natDegree_le_of_dvd hd hp
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hdeg
  exact (not_le_of_gt hr) hdeg

/-- Zero has every finite cancellation factor; no finite multiplicity is asserted. -/
theorem zero_all_jets (k : ℕ) : coefficientJet (0 : R[X]) k = 0 := by
  simp [coefficientJet]

end PolynomialJets

section NativeTaps

variable {K : ℕ}

/-- The finite native FIR tap table, as a polynomial in a formal delay coordinate. -/
def tapPolynomial (h : Fin K → ℝ) : ℝ[X] :=
  ∑ i, C (h i) * X ^ i.val

/-- The kth falling-factorial moment of the existing real FIR taps. -/
def tapJet (h : Fin K → ℝ) (k : ℕ) : ℝ :=
  ∑ i, h i * (Nat.descFactorial i.val k : ℝ)

/-- The native coefficient sequence can be used directly, without a new filter carrier. -/
theorem tap_derivative_eq_jet (h : Fin K → ℝ) (k : ℕ) :
    (derivative^[k] (tapPolynomial h)).eval 1 = tapJet h k :=
  eval_sum_jet Finset.univ h Fin.val k

/-- The actual finite FIR tap table has cancellation order at least r exactly
when its first r falling-factorial moments vanish. -/
theorem tap_pow_dvd_iff (h : Fin K → ℝ) (r : ℕ) :
    (X - C (1 : ℝ)) ^ r ∣ tapPolynomial h ↔ ∀ k < r, tapJet h k = 0 := by
  rw [pow_dvd_iff_derivatives]
  simp only [tap_derivative_eq_jet]

/-- Order zero is the native DC gain, not a separately defined gain function. -/
theorem zeroth_jet_eq_dc (h : Fin K → ℝ) : tapJet h 0 = WaveLib.FIR.tapDCGain h := by
  simp [tapJet, WaveLib.FIR.tapDCGain, Nat.descFactorial_zero]

/-- First jet is the native delay-index-weighted sum. -/
theorem first_jet_eq_weighted (h : Fin K → ℝ) :
    tapJet h 1 = ∑ i, h i * (i.val : ℝ) := by
  simp [tapJet, Nat.descFactorial_one]

/-- A first-order factor is exactly a DC-null native filter. -/
theorem tap_first_factor_iff_dc (h : Fin K → ℝ) :
    X - C (1 : ℝ) ∣ tapPolynomial h ↔ WaveLib.FIR.tapDCGain h = 0 := by
  rw [← pow_one (X - C (1 : ℝ)), tap_pow_dvd_iff, ← zeroth_jet_eq_dc]
  constructor
  · intro hj
    exact hj 0 (by decide)
  · intro hz k hk
    have he : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
    simpa [he] using hz

/-- Zero taps satisfy every finite cancellation order, including an empty tap table. -/
theorem zero_taps_all_orders (r : ℕ) :
    (X - C (1 : ℝ)) ^ r ∣ tapPolynomial (fun _ : Fin K ↦ 0) := by
  simp [tapPolynomial]

/-- A standard first difference has zero DC but nonzero first jet;
DC cancellation alone does not certify second-order cancellation. -/
theorem first_difference_not_second_order :
    let h : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
    WaveLib.FIR.tapDCGain h = 0 ∧ tapJet h 1 = -1 ∧
      ¬ (X - C (1 : ℝ)) ^ 2 ∣ tapPolynomial h := by
  let h : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  change WaveLib.FIR.tapDCGain h = 0 ∧ tapJet h 1 = -1 ∧
    ¬ (X - C (1 : ℝ)) ^ 2 ∣ tapPolynomial h
  have h0 : WaveLib.FIR.tapDCGain h = 0 := by
    norm_num [h, WaveLib.FIR.tapDCGain, Fin.sum_univ_two]
  have h1 : tapJet h 1 = -1 := by
    rw [first_jet_eq_weighted]
    norm_num [h, Fin.sum_univ_two]
  exact ⟨h0, h1, fun hd ↦ by
    have hz := (tap_pow_dvd_iff h 2).1 hd 1 (by decide)
    rw [h1] at hz
    norm_num at hz⟩

end NativeTaps
end WaveLib.ATC.JetCancellation
