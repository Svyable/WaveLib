-- SPDX-License-Identifier: 0BSD
module
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Positive finite unit-circle moment identifiability

Classical Carathéodory–Fejér finite positive moment uniqueness, using the
annihilator and its squared modulus. Motivation: the finite FID phasor sum
in FormalChem SpinEcho.fidEnsemble_eq_phasorSum. See accompanying provenance.
This concerns phases on the circle, not unwrapped frequencies or noisy data.
-/

@[expose] public noncomputable section
open scoped BigOperators ComplexConjugate
open Polynomial
namespace WaveLib.PositivePhaseMoments

/-- The nonnegative-frequency moment of a finite mass function. -/
def moment (t : Finset ℂ) (w : ℂ → ℝ) (j : ℕ) : ℂ :=
  ∑ z ∈ t, (w z : ℂ) * z ^ j

private theorem unit_mul_conj {z : ℂ} (h : Complex.normSq z = 1) :
    z * conj z = 1 := by
  rw [Complex.mul_conj, h, Complex.ofReal_one]

theorem cross_reduce {z : ℂ} (h : Complex.normSq z = 1) (a b : ℕ) :
    z ^ a * (conj z) ^ b =
      if b ≤ a then z ^ (a-b) else (conj z) ^ (b-a) := by
  split
  next hab =>
    have hpow : z ^ b * (conj z) ^ b = 1 := by
      rw [← mul_pow, unit_mul_conj h, one_pow]
    calc
      z ^ a * (conj z) ^ b = (z ^ (a-b) * z ^ b) * (conj z) ^ b := by
        rw [← pow_add, Nat.sub_add_cancel hab]
      _ = z ^ (a-b) := by rw [mul_assoc, hpow, mul_one]
  next hab =>
    have hba : a ≤ b := by omega
    have hpow : z ^ a * (conj z) ^ a = 1 := by
      rw [← mul_pow, unit_mul_conj h, one_pow]
    calc
      z ^ a * (conj z) ^ b = z ^ a * ((conj z) ^ a * (conj z) ^ (b-a)) := by
        rw [← pow_add, show a + (b-a) = b by omega]
      _ = (conj z) ^ (b-a) := by rw [← mul_assoc, hpow, one_mul]

/-- Equality of the first k+1 moments includes all mixed powers with indices ≤ k. -/
theorem mixed_eq {t : Finset ℂ} {w v : ℂ → ℝ} {k a b : ℕ}
    (hu : ∀ z ∈ t, Complex.normSq z = 1)
    (h : ∀ j ≤ k, moment t w j = moment t v j)
    (ha : a ≤ k) (hb : b ≤ k) :
    (∑ z ∈ t, (w z : ℂ) * (z ^ a * (conj z) ^ b)) =
      ∑ z ∈ t, (v z : ℂ) * (z ^ a * (conj z) ^ b) := by
  by_cases hab : b ≤ a
  · calc
      _ = moment t w (a-b) := by
        apply Finset.sum_congr rfl
        intro z hz
        rw [cross_reduce (hu z hz), if_pos hab]
      _ = moment t v (a-b) := h _ (by omega)
      _ = _ := by
        symm
        apply Finset.sum_congr rfl
        intro z hz
        rw [cross_reduce (hu z hz), if_pos hab]
  · calc
      _ = conj (moment t w (b-a)) := by
        unfold moment
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro z hz
        rw [cross_reduce (hu z hz), if_neg hab, map_mul, map_pow, Complex.conj_ofReal]
      _ = conj (moment t v (b-a)) := congrArg _ (h _ (by omega))
      _ = _ := by
        symm
        unfold moment
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro z hz
        rw [cross_reduce (hu z hz), if_neg hab, map_mul, map_pow, Complex.conj_ofReal]

/-- All polynomial tests of degree at most k have the same weighted expectation. -/
theorem polynomial_eq {t : Finset ℂ} {w v : ℂ → ℝ} {k : ℕ}
    (h : ∀ j ≤ k, moment t w j = moment t v j)
    (p : ℂ[X]) (hp : p.natDegree ≤ k) :
    (∑ z ∈ t, (w z : ℂ) * p.eval z) =
      ∑ z ∈ t, (v z : ℂ) * p.eval z := by
  have expansion (f : ℂ → ℝ) :
      (∑ z ∈ t, (f z : ℂ) * p.eval z) =
        ∑ j ∈ Finset.range (k+1), p.coeff j * moment t f j := by
    simp_rw [Polynomial.eval_eq_sum_range' (n:=k+1) (by omega : p.natDegree < k+1),
      Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    unfold moment
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z hz
    ring
  rw [expansion w, expansion v]
  apply Finset.sum_congr rfl
  intro j hj
  rw [h j (by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hj)]

/-- Squared modulus of every degree-k polynomial is determined by moments 0..k,
not moments through degree 2k. The unit circle is essential. -/
theorem normSq_eq {t : Finset ℂ} {w v : ℂ → ℝ} {k : ℕ}
    (hu : ∀ z ∈ t, Complex.normSq z = 1)
    (h : ∀ j ≤ k, moment t w j = moment t v j)
    (p : ℂ[X]) (hp : p.natDegree ≤ k) :
    (∑ z ∈ t, w z * Complex.normSq (p.eval z)) =
      ∑ z ∈ t, v z * Complex.normSq (p.eval z) := by
  let r := Finset.range (k+1)
  have step (f : ℂ → ℝ) :
      (∑ z ∈ t, (f z : ℂ) * ((p.eval z) * conj (p.eval z))) =
        ∑ a ∈ r, ∑ b ∈ r, (p.coeff a * conj (p.coeff b)) *
          (∑ z ∈ t, (f z : ℂ) * (z ^ a * (conj z) ^ b)) := by
    simp_rw [show ∀ z : ℂ, p.eval z = ∑ a ∈ r, p.coeff a * z ^ a from
      fun z => Polynomial.eval_eq_sum_range' (by omega : p.natDegree < k+1) z,
      map_sum, map_mul, map_pow, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b hb
    apply Finset.sum_congr rfl
    intro z hz
    ring
  have hc :
      (∑ z ∈ t, (w z : ℂ) * ((p.eval z) * conj (p.eval z))) =
        ∑ z ∈ t, (v z : ℂ) * ((p.eval z) * conj (p.eval z)) := by
    rw [step w, step v]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    rw [mixed_eq hu h (by simpa [r, Nat.lt_succ_iff] using Finset.mem_range.mp ha)
      (by simpa [r, Nat.lt_succ_iff] using Finset.mem_range.mp hb)]
  simp only [Complex.mul_conj, ← Complex.ofReal_mul, ← Complex.ofReal_sum] at hc
  exact_mod_cast hc

/-- An annihilator vanishing precisely on the designated set. -/
def annihilator (s : Finset ℂ) : ℂ[X] := ∏ a ∈ s, (X - C a)

theorem annihilator_degree (s : Finset ℂ) : (annihilator s).natDegree ≤ s.card := by
  unfold annihilator
  calc
    _ ≤ ∑ a ∈ s, (X - C a).natDegree := Polynomial.natDegree_prod_le
    _ = _ := by simp [Polynomial.natDegree_X_sub_C]

theorem annihilator_eval_eq_zero (s : Finset ℂ) (z : ℂ) :
    (annihilator s).eval z = 0 ↔ z ∈ s := by
  classical
  rw [annihilator, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨a,ha,he⟩
    have hza : z = a := sub_eq_zero.mp (by simpa using he)
    simpa [hza] using ha
  · intro hz
    exact ⟨z,hz,by simp⟩

/-- Sparse positive measure identification against an arbitrary finite competitor.
No upper bound on the competitor's support is assumed. The ambient finite set
may be the union of both supports. Identified masses are on the circle. -/
theorem identifiable {t s : Finset ℂ} {w v : ℂ → ℝ} {k : ℕ}
    (hst : s ⊆ t) (hs : s.card ≤ k)
    (hu : ∀ z ∈ t, Complex.normSq z = 1)
    (hv : ∀ z ∈ t, 0 ≤ v z)
    (hw : ∀ z ∈ t, z ∉ s → w z = 0)
    (h : ∀ j ≤ k, moment t w j = moment t v j) :
    ∀ z ∈ t, w z = v z := by
  classical
  have hzero : (∑ z ∈ t, w z * Complex.normSq ((annihilator s).eval z)) = 0 := by
    apply Finset.sum_eq_zero
    intro z hz
    by_cases hzs : z ∈ s
    · rw [(annihilator_eval_eq_zero s z).2 hzs, Complex.normSq_zero, mul_zero]
    · rw [hw z hz hzs, zero_mul]
  have hvzero : (∑ z ∈ t, v z * Complex.normSq ((annihilator s).eval z)) = 0 := by
    rw [← normSq_eq hu h (annihilator s) ((annihilator_degree s).trans hs), hzero]
  have hvout (z : ℂ) (hz : z ∈ t) (hzs : z ∉ s) : v z = 0 := by
    have hn (x : ℂ) (hx : x ∈ t) :
        0 ≤ v x * Complex.normSq ((annihilator s).eval x) :=
      mul_nonneg (hv x hx) (Complex.normSq_nonneg _)
    have hle := Finset.single_le_sum hn hz
    rw [hvzero] at hle
    have hpos : 0 < Complex.normSq ((annihilator s).eval z) :=
      Complex.normSq_pos.2 (fun he => hzs ((annihilator_eval_eq_zero s z).1 he))
    apply le_antisymm _ (hv z hz)
    by_contra! hpositive
    exact (not_lt_of_ge hle) (mul_pos hpositive hpos)
  intro z hz
  by_cases hzs : z ∈ s
  · have hzt : z ∈ t := hst hzs
    let p := annihilator (s.erase z)
    have hp : p.natDegree ≤ k := (annihilator_degree _).trans
      ((Finset.card_le_card (Finset.erase_subset z s)).trans hs)
    have hznon : p.eval z ≠ 0 := fun he =>
      (Finset.mem_erase.mp ((annihilator_eval_eq_zero _ _).1 he)).1 rfl
    have collapse (f : ℂ → ℝ) (hf : ∀ x ∈ t, x ∉ s → f x = 0) :
        (∑ x ∈ t, (f x : ℂ) * p.eval x) = (f z : ℂ) * p.eval z := by
      apply Finset.sum_eq_single z
      · intro x hx hxz
        by_cases hxs : x ∈ s
        · rw [show p.eval x = 0 from (annihilator_eval_eq_zero _ _).2
            (Finset.mem_erase.mpr ⟨hxz,hxs⟩), mul_zero]
        · rw [hf x hx hxs, Complex.ofReal_zero, zero_mul]
      · exact fun hn => (hn hzt).elim
    have he := polynomial_eq h p hp
    rw [collapse w hw, collapse v hvout] at he
    exact Complex.ofReal_inj.mp (mul_right_cancel₀ hznon he)
  · rw [hw z hz hzs, hvout z hz hzs]

/-- Sampled FID with a known nonzero common envelope (including initial phase
and common relaxation). Division by that envelope leaves the circle moments. -/
theorem fid_identifiable {t s : Finset ℂ} {w v : ℂ → ℝ} {k : ℕ}
    (hst : s ⊆ t) (hs : s.card ≤ k)
    (hu : ∀ z ∈ t, Complex.normSq z = 1)
    (hv : ∀ z ∈ t, 0 ≤ v z)
    (hw : ∀ z ∈ t, z ∉ s → w z = 0)
    (g : ℕ → ℂ) (hg : ∀ j ≤ k, g j ≠ 0)
    (h : ∀ j ≤ k, g j * moment t w j = g j * moment t v j) :
    ∀ z ∈ t, w z = v z :=
  identifiable hst hs hu hv hw (fun j hj => mul_left_cancel₀ (hg j hj) (h j hj))

end WaveLib.PositivePhaseMoments
