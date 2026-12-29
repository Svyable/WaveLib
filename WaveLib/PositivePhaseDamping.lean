-- SPDX-License-Identifier: 0BSD
module
public import WaveLib.PositivePhaseMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
open scoped BigOperators ComplexConjugate
open Polynomial
namespace WaveLib.PositivePhaseMoments

/-- Lower triangular coordinates for the finite AR(1) kernel. The first
innovation has weight 1 and later innovations have weight 1-q². -/
def tri (q : ℝ) (i a : ℕ) := if a ≤ i then q ^ (i-a) else 0

def innovation (q : ℝ) (a : ℕ) : ℝ := if a = 0 then 1 else 1-q^2

private theorem diagonal (q : ℝ) (i : ℕ) :
    ∑ a ∈ Finset.range (i+1), innovation q a * tri q i a ^ 2 = 1 := by
  induction i with
  | zero => simp [tri, innovation]
  | succ i ih =>
    rw [Finset.sum_range_succ]
    have hsum :
        (∑ a ∈ Finset.range (i+1), innovation q a * tri q (i+1) a ^ 2) =
          q^2 * ∑ a ∈ Finset.range (i+1), innovation q a * tri q i a ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      have hai : a ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
      have hsub : i+1-a = i-a+1 := by omega
      simp only [tri, ite_eq_left hai, ite_eq_left (show a ≤ i+1 by omega), hsub, pow_succ]
      ring
    rw [hsum, ih]
    simp [tri, innovation]

private theorem kernel_of_le (q : ℝ) {i j n : ℕ} (hij : i ≤ j) (hin : i < n) :
    (∑ a ∈ Finset.range n, innovation q a * tri q i a * tri q j a) =
      q ^ (j-i) := by
  have htrunc :
      (∑ a ∈ Finset.range (i+1), innovation q a * tri q i a * tri q j a) =
        ∑ a ∈ Finset.range n, innovation q a * tri q i a * tri q j a := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro a ha hn
    have hia : ¬ a ≤ i := by
      simp only [Finset.mem_range] at hn
      omega
    simp [tri, hia]
  rw [← htrunc, ← mul_one (q ^ (j-i)), ← diagonal q i, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have hai : a ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
  have haj : a ≤ j := by omega
  have hd : j-a = (j-i)+(i-a) := by omega
  simp only [tri, ite_eq_left hai, ite_eq_left haj, hd, pow_add]
  ring

/-- The AR(1) kernel equals the innovation Gram matrix entrywise. -/
theorem triangular_kernel (q : ℝ) {i j n : ℕ} (hi : i < n) (hj : j < n) :
    (∑ a ∈ Finset.range n, innovation q a * tri q i a * tri q j a) =
      q ^ (if i ≤ j then j-i else i-j) := by
  by_cases h : i ≤ j
  · rw [ite_eq_left h]
    exact kernel_of_le q h hi
  · rw [ite_eq_right h, ← kernel_of_le q (show j ≤ i by omega) hj]
    apply Finset.sum_congr rfl
    intro a ha
    ring

/-- Finite complex Hermitian AR(1) quadratic form. -/
def arForm (q : ℝ) (n : ℕ) (c : ℕ → ℂ) : ℂ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
    (q ^ (if i ≤ j then j-i else i-j) : ℝ) * c i * conj (c j)

/-- Factor the quadratic form into nonnegative innovation energies. -/
theorem arForm_eq (q : ℝ) (n : ℕ) (c : ℕ → ℂ) :
    arForm q n c =
      ∑ a ∈ Finset.range n, (innovation q a *
        Complex.normSq (∑ i ∈ Finset.range n, (tri q i a : ℂ) * c i) : ℝ) := by
  unfold arForm
  calc
    _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ a ∈ Finset.range n,
      ((innovation q a * tri q i a * tri q j a : ℝ) : ℂ) * c i * conj (c j) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        rw [← triangular_kernel q (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)]
        simp only [Complex.ofReal_sum, Finset.sum_mul]
    _ = ∑ a ∈ Finset.range n, ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      ((innovation q a * tri q i a * tri q j a : ℝ) : ℂ) * c i * conj (c j) := by
        calc
          _ = ∑ i ∈ Finset.range n, ∑ a ∈ Finset.range n, ∑ j ∈ Finset.range n,
            ((innovation q a * tri q i a * tri q j a : ℝ) : ℂ) * c i * conj (c j) := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [Finset.sum_comm]
          _ = _ := Finset.sum_comm
    _ = _ := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro a ha
      simp only [Complex.ofReal_mul, ← Complex.mul_conj, map_sum, map_mul,
        Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      simp only [Complex.ofReal_mul, map_mul, Complex.conj_ofReal]
      ring

/-- The kernel is strictly positive when q lies inside the unit interval and
the last coefficient is nonzero. This suffices for nonzero polynomials. -/
theorem arForm_pos {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (d : ℕ) (c : ℕ → ℂ) (hc : c d ≠ 0) :
    0 < (arForm q (d+1) c).re := by
  rw [arForm_eq, Complex.ofReal_re]
  have hweighted (a : ℕ) : 0 < innovation q a := by
    unfold innovation
    split
    · norm_num
    · nlinarith [mul_pos (sub_pos.mpr hq1) (show 0 < 1+q by linarith)]
  have hn (a : ℕ) (ha : a ∈ Finset.range (d+1)) :
      0 ≤ innovation q a *
        Complex.normSq (∑ i ∈ Finset.range (d+1), (tri q i a : ℂ) * c i) :=
    mul_nonneg (hweighted a).le (Complex.normSq_nonneg _)
  have htop : (∑ i ∈ Finset.range (d+1), (tri q i d : ℂ) * c i) = c d := by
    rw [Finset.sum_range_succ]
    have hzero : (∑ i ∈ Finset.range d, (tri q i d : ℂ) * c i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp [tri, not_le.mpr (Finset.mem_range.mp hi)]
    rw [hzero]
    simp [tri]
  have hd : d ∈ Finset.range (d+1) := by simp
  have hle := Finset.single_le_sum hn hd
  rw [htop] at hle
  exact (mul_pos (hweighted d) (Complex.normSq_pos.2 hc)).trans_le hle

/-- A damped moment law determines mixed tests through the AR(1) kernel. -/
theorem damped_mixed_eq {t : Finset ℂ} {w v : ℂ → ℝ} {q : ℝ} {k a b : ℕ}
    (hu : ∀ z ∈ t, Complex.normSq z = 1)
    (h : ∀ j ≤ k, moment t v j = (q : ℂ)^j * moment t w j)
    (ha : a ≤ k) (hb : b ≤ k) :
    (∑ z ∈ t, (v z : ℂ) * (z ^ a * (conj z)^b)) =
      ∑ z ∈ t, (w z : ℂ) * (((q : ℂ) ^ (if a ≤ b then b-a else a-b)) *
        (z ^ a * (conj z)^b)) := by
  have factor :
      (∑ z ∈ t, (w z : ℂ) * (((q : ℂ) ^ (if a ≤ b then b-a else a-b)) *
        (z ^ a * (conj z)^b))) =
      (q : ℂ) ^ (if a ≤ b then b-a else a-b) *
        ∑ z ∈ t, (w z : ℂ) * (z ^ a * (conj z)^b) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z hz
    ring
  rw [factor]
  have reduce (f : ℂ → ℝ) :
      (∑ z ∈ t, (f z : ℂ) * (z ^ a * (conj z)^b)) =
        if b ≤ a then moment t f (a-b) else conj (moment t f (b-a)) := by
    by_cases hab : b ≤ a
    · rw [ite_eq_left hab]
      apply Finset.sum_congr rfl
      intro z hz
      rw [cross_reduce (hu z hz), ite_eq_left hab]
    · rw [ite_eq_right hab]
      unfold moment
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro z hz
      rw [cross_reduce (hu z hz), ite_eq_right hab, map_mul, map_pow, Complex.conj_ofReal]
  rw [reduce v, reduce w]
  by_cases hba : b ≤ a
  · rw [ite_eq_left hba, ite_eq_left hba, h _ (by omega)]
    have hd : (if a ≤ b then b-a else a-b) = a-b := by
      split <;> omega
    rw [hd]
  · rw [ite_eq_right hba, ite_eq_right hba, ite_eq_left (show a ≤ b by omega), h _ (by omega),
      map_mul, map_pow, Complex.conj_ofReal]

/-- Transfer a nonnegative polynomial test on the outer circle to the inner
circle's strictly positive AR(1) form. -/
theorem damped_polynomial_eq {t : Finset ℂ} {w v : ℂ → ℝ} {q : ℝ} {k : ℕ}
    (hu : ∀ z ∈ t, Complex.normSq z = 1)
    (h : ∀ j ≤ k, moment t v j = (q : ℂ)^j * moment t w j)
    (p : ℂ[X]) (hp : p.natDegree ≤ k) :
    (∑ z ∈ t, (v z : ℂ) * ((p.eval z) * conj (p.eval z))) =
      ∑ z ∈ t, (w z : ℂ) * arForm q (p.natDegree+1) (fun a => p.coeff a * z^a) := by
  let r := Finset.range (p.natDegree+1)
  have expand :
      (∑ z ∈ t, (v z : ℂ) * ((p.eval z) * conj (p.eval z))) =
        ∑ a ∈ r, ∑ b ∈ r, (p.coeff a * conj (p.coeff b)) *
          (∑ z ∈ t, (v z : ℂ) * (z^a * (conj z)^b)) := by
    simp_rw [show ∀ z : ℂ, p.eval z = ∑ a ∈ r, p.coeff a * z^a from
      fun z => Polynomial.eval_eq_sum_range' (Nat.lt_succ_self _) z,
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
  rw [expand]
  have rearrange :
      (∑ z ∈ t, (w z : ℂ) * arForm q (p.natDegree+1) (fun a => p.coeff a * z^a)) =
        ∑ a ∈ r, ∑ b ∈ r, (p.coeff a * conj (p.coeff b)) *
          (∑ z ∈ t, (w z : ℂ) *
            (((q : ℂ) ^ (if a ≤ b then b-a else a-b)) * (z^a * (conj z)^b))) := by
    unfold arForm
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b hb
    apply Finset.sum_congr rfl
    intro z hz
    simp only [map_mul, map_pow]
    push_cast
    ring
  rw [rearrange]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [damped_mixed_eq hu h
    ((Nat.le_of_lt_succ (Finset.mem_range.mp ha)).trans hp)
    ((Nat.le_of_lt_succ (Finset.mem_range.mp hb)).trans hp)]

/-- A nonzero positive distribution at strictly smaller radius cannot have
the same normalized samples through k as a positive measure supported on at
most k phases at the larger radius. -/
theorem no_strict_damping {t s : Finset ℂ} {w v : ℂ → ℝ} {q : ℝ} {k : ℕ}
    (hq : 0 ≤ q) (hq1 : q < 1)
    (hs : s.card ≤ k)
    (hu : ∀ z ∈ t, Complex.normSq z = 1)
    (hw : ∀ z ∈ t, 0 ≤ w z)
    (hmass : ∃ z ∈ t, 0 < w z)
    (hv : ∀ z ∈ t, z ∉ s → v z = 0)
    (h : ∀ j ≤ k, moment t v j = (q : ℂ)^j * moment t w j) : False := by
  classical
  let p := annihilator s
  have hp : p.natDegree ≤ k := (annihilator_degree s).trans hs
  have hmonic : p.Monic := by
    unfold p annihilator
    exact Polynomial.monic_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C a)
  have hcoeff : p.coeff p.natDegree ≠ 0 := by
    rw [← Polynomial.leadingCoeff, hmonic.leadingCoeff]
    exact one_ne_zero
  have hgzero :
      (∑ z ∈ t, (v z : ℂ) * (p.eval z * conj (p.eval z))) = 0 := by
    apply Finset.sum_eq_zero
    intro z hz
    by_cases hzs : z ∈ s
    · rw [show p.eval z = 0 from (annihilator_eval_eq_zero s z).2 hzs]
      simp
    · rw [hv z hz hzs]
      simp
  have he := damped_polynomial_eq hu h p hp
  rw [hgzero] at he
  have hpos (z : ℂ) (hz : z ∈ t) :
      0 < (arForm q (p.natDegree+1) (fun a => p.coeff a * z^a)).re := by
    have hzne : z ≠ 0 := by
      intro e
      have hh := hu z hz
      rw [e, Complex.normSq_zero] at hh
      norm_num at hh
    exact arForm_pos hq hq1 p.natDegree _ (mul_ne_zero hcoeff (pow_ne_zero _ hzne))
  have hreal := congrArg Complex.re he
  simp only [Complex.zero_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hreal
  have hn (z : ℂ) (hz : z ∈ t) :
      0 ≤ w z * (arForm q (p.natDegree+1) (fun a => p.coeff a * z^a)).re :=
    mul_nonneg (hw z hz) (hpos z hz).le
  obtain ⟨z,hz,hwz⟩ := hmass
  have hle := Finset.single_le_sum hn hz
  rw [← hreal] at hle
  exact (not_lt_of_ge hle) (mul_pos hwz (hpos z hz))

/-- Equal exact samples with an unknown shared positive damping radius
identify that radius when both candidate supports have at most k atoms.
Each candidate is nonzero; the larger-radius annihilator excludes a mismatch. -/
theorem radius_identified {t s u : Finset ℂ} {w v : ℂ → ℝ}
    {r R : ℝ} {k : ℕ}
    (hr : 0 < r) (hR : 0 < R)
    (hs : s.card ≤ k) (hu : u.card ≤ k)
    (hunit : ∀ z ∈ t, Complex.normSq z = 1)
    (hw : ∀ z ∈ t, 0 ≤ w z) (hv : ∀ z ∈ t, 0 ≤ v z)
    (hmw : ∃ z ∈ t, 0 < w z) (hmv : ∃ z ∈ t, 0 < v z)
    (hws : ∀ z ∈ t, z ∉ s → w z = 0)
    (hvu : ∀ z ∈ t, z ∉ u → v z = 0)
    (h : ∀ j ≤ k, (r : ℂ)^j * moment t w j = (R : ℂ)^j * moment t v j) :
    r = R := by
  have normalize (a b : ℝ) (f g : ℂ → ℝ) (hb : 0 < b)
      (he : ∀ j ≤ k, (a : ℂ)^j * moment t f j = (b : ℂ)^j * moment t g j) :
      ∀ j ≤ k, moment t g j = ((a/b : ℝ) : ℂ)^j * moment t f j := by
    intro j hj
    apply mul_left_cancel₀ (pow_ne_zero j (by exact_mod_cast hb.ne' : (b : ℂ) ≠ 0))
    rw [← he j hj, Complex.ofReal_div, div_pow]
    have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    rw [← mul_assoc, mul_comm ((b : ℂ)^j), div_mul_cancel₀ _ (pow_ne_zero j hbC)]
  by_contra! hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact no_strict_damping (div_nonneg hr.le hR.le) ((div_lt_one hR).2 hlt)
      hu hunit hw hmw hvu (normalize r R w v hR h)
  · exact no_strict_damping (div_nonneg hR.le hr.le) ((div_lt_one hr).2 hgt)
      hs hunit hv hmv hws (normalize R r v w hr (fun j hj => (h j hj).symm))

/-- Full joint radius and phase-mass uniqueness. The support bound is required
on both competing radii; once the radius is known, positivity suffices for
comparison against arbitrary finite competitors at that radius. -/
theorem damped_fid_identified {t s u : Finset ℂ} {w v : ℂ → ℝ}
    {r R : ℝ} {k : ℕ}
    (hr : 0 < r) (hR : 0 < R)
    (hst : s ⊆ t) (hs : s.card ≤ k) (hu : u.card ≤ k)
    (hunit : ∀ z ∈ t, Complex.normSq z = 1)
    (hw : ∀ z ∈ t, 0 ≤ w z) (hv : ∀ z ∈ t, 0 ≤ v z)
    (hmw : ∃ z ∈ t, 0 < w z) (hmv : ∃ z ∈ t, 0 < v z)
    (hws : ∀ z ∈ t, z ∉ s → w z = 0)
    (hvu : ∀ z ∈ t, z ∉ u → v z = 0)
    (h : ∀ j ≤ k, (r : ℂ)^j * moment t w j = (R : ℂ)^j * moment t v j) :
    r = R ∧ ∀ z ∈ t, w z = v z := by
  have he := radius_identified hr hR hs hu hunit hw hv hmw hmv hws hvu h
  refine ⟨he, identifiable hst hs hunit hv hws ?_⟩
  intro j hj
  have hh := h j hj
  rw [← he] at hh
  exact mul_left_cancel₀ (pow_ne_zero _ (by exact_mod_cast hr.ne' : (r : ℂ) ≠ 0)) hh

end WaveLib.PositivePhaseMoments
