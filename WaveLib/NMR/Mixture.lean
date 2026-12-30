-- SPDX-License-Identifier: 0BSD
import Mathlib.Tactic

/-! # Sharp sample count for finite relaxation mixtures

At equal spacings each component contributes amplitude times pole to the
sample index. Index zero is the initial amplitude. Poles are decay factors
per step. The exact data identify the total amplitude at each factor,
including when multiple components have the same factor.

For a budget of m components, 2m consecutive samples starting at zero
suffice. For every positive budget the first 2m - 1 samples can coincide
for two positive mixtures on disjoint geometric grids in the open unit
interval. No noise stability or separation estimate is assumed.
-/

namespace WaveLib.NMR.Mixture
noncomputable section
open Finset
open scoped Classical

/-- Measured signal at sample k. -/
def sample {ι : Type} (s : Finset ι) (p w : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ s, w i * p i ^ k

/-- Aggregate amplitude at a pole, invariant to splitting labels. -/
def mass {ι : Type} (s : Finset ι) (p w : ι → ℝ) (z : ℝ) : ℝ :=
  ∑ i ∈ s, if p i = z then w i else 0

/-- Summing over a common ambient set of poles preserves each reading. -/
theorem regroup {ι : Type} (s : Finset ι) (p w : ι → ℝ) (u : Finset ℝ)
    (hu : s.image p ⊆ u) (k : ℕ) :
    (∑ z ∈ u, mass s p w z * z ^ k) = sample s p w k := by
  simp only [mass, sample, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i hi
  have hp : p i ∈ u := hu (mem_image_of_mem p hi)
  simp [ite_mul, hp]

/-- Cancel one pole a by subtracting a times the previous reading.
The remaining weights are multiplied by nonzero factors. -/
theorem vanish (s : Finset ℝ) (w : ℝ → ℝ)
    (h : ∀ k : ℕ, k < s.card → (∑ x ∈ s, w x * x ^ k) = 0) :
    ∀ x ∈ s, w x = 0 := by
  induction s using Finset.induction_on generalizing w with
  | empty => simp
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha] at h
    have hd : ∀ k : ℕ, k < s.card → (∑ x ∈ s, w x * (x-a) * x ^ k) = 0 := by
      intro k hk
      calc
        _ = ∑ x ∈ insert a s, w x * (x-a) * x ^ k := by
          rw [sum_insert ha]
          ring
        _ = (∑ x ∈ insert a s, w x * x ^ (k+1)) -
            a * (∑ x ∈ insert a s, w x * x ^ k) := by
          rw [mul_sum, ← sum_sub_distrib]
          apply sum_congr rfl
          intro x _
          ring
        _ = 0 := by rw [h (k+1) (by omega), h k (by omega)]; ring
    have hs : ∀ x ∈ s, w x = 0 := by
      intro x hx
      have hn : x ≠ a := by rintro rfl; contradiction
      exact (mul_eq_zero.mp (ih (fun y => w y * (y-a)) hd x hx)).resolve_right
        (sub_ne_zero.mpr hn)
    intro x hx
    rcases mem_insert.mp hx with rfl | hy
    · have h0 := h 0 (by omega)
      rw [sum_insert ha, sum_eq_zero (fun y hy => by rw [hs y hy, zero_mul])] at h0
      simpa using h0
    · exact hs x hy

/-- The observations need only cover the number of distinct poles in the union. -/
theorem identify_union {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (p w : ι → ℝ) (q v : κ → ℝ)
    (h : ∀ k : ℕ, k < (s.image p ∪ t.image q).card → sample s p w k = sample t q v k) :
    mass s p w = mass t q v := by
  let u := s.image p ∪ t.image q
  have hs : s.image p ⊆ u := subset_union_left
  have ht : t.image q ⊆ u := subset_union_right
  have hz : ∀ z ∈ u, mass s p w z - mass t q v z = 0 := by
    apply vanish u (fun z => mass s p w z - mass t q v z)
    intro k hk
    simp only [sub_mul, sum_sub_distrib]
    rw [regroup s p w u hs, regroup t q v u ht, h k hk, sub_self]
  funext z
  by_cases hu : z ∈ u
  · exact sub_eq_zero.mp (hz z hu)
  · have hp : ∀ i ∈ s, p i ≠ z := by
      intro i hi he
      exact hu (he ▸ hs (mem_image_of_mem p hi))
    have hq : ∀ j ∈ t, q j ≠ z := by
      intro j hj he
      exact hu (he ▸ ht (mem_image_of_mem q hj))
    unfold mass
    exact (sum_eq_zero (fun i hi => ite_eq_right (hp i hi))).trans
      (sum_eq_zero (fun j hj => ite_eq_right (hq j hj))).symm

/-- Uniform finite-mixture identifiability for at most m components per model. -/
theorem identify {ι κ : Type} (m : ℕ) (s : Finset ι) (t : Finset κ)
    (p w : ι → ℝ) (q v : κ → ℝ) (hs : s.card ≤ m) (ht : t.card ≤ m)
    (h : ∀ k : ℕ, k < 2*m → sample s p w k = sample t q v k) :
    mass s p w = mass t q v := by
  apply identify_union s t p w q v
  intro k hk
  have hp : (s.image p).card ≤ m := card_image_le.trans hs
  have hq : (t.image q).card ≤ m := card_image_le.trans ht
  have hu := card_union_le (s.image p) (t.image q)
  apply h
  omega

/-! ## Positive witnesses from alternating polynomial coefficients -/

/-- Coefficient vector evaluated at u. -/
def evalVec (m : ℕ) (f : ℕ → ℝ) (u : ℝ) := ∑ i ∈ range m, f i * u ^ i

/-- Add a length-m coefficient vector to another shifted by one position. -/
def extend (m : ℕ) (f g : ℕ → ℝ) (i : ℕ) :=
  (if i < m then f i else 0) + (if i = 0 then 0 else g (i-1))

lemma extend_pos (m : ℕ) (hm : 0 < m) (f g : ℕ → ℝ)
    (hf : ∀ i < m, 0 < f i) (hg : ∀ i < m, 0 < g i) :
    ∀ i < m+1, 0 < extend m f g i := by
  intro i hi
  unfold extend
  by_cases h : i = 0
  · subst i
    simpa [hm] using hf 0 hm
  · rw [ite_eq_right h]
    have hp := hg (i-1) (by omega)
    split
    · exact add_pos (hf i (by assumption)) hp
    · simpa using hp

lemma extend_eval (m : ℕ) (f g : ℕ → ℝ) (u : ℝ) :
    evalVec (m+1) (extend m f g) u = evalVec m f u + u * evalVec m g u := by
  unfold evalVec extend
  simp only [add_mul, sum_add_distrib]
  congr 1
  · rw [sum_range_succ]
    simp only [lt_self_iff_false, ite_false, zero_mul, add_zero]
    apply sum_congr rfl
    intro i hi
    rw [ite_eq_left (mem_range.mp hi)]
  · rw [sum_range_succ', mul_sum]
    simp only [ite_true, zero_mul, add_zero]
    apply sum_congr rfl
    intro i _
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, pow_succ]
    ring

/-- The even coefficients and the magnitudes of the odd coefficients
after multiplying by (a-x)(b-x). -/
def evenStep (m : ℕ) (a b : ℝ) (f g : ℕ → ℝ) :=
  extend m (fun i => a*b*f i) (fun i => f i + (a+b)*g i)

def oddStep (m : ℕ) (a b : ℝ) (f g : ℕ → ℝ) :=
  extend m (fun i => a*b*g i + (a+b)*f i) g

def difference (m : ℕ) (f g : ℕ → ℝ) (x : ℝ) :=
  evalVec m f (x^2) - x * evalVec m g (x^2)

lemma step_identity (m : ℕ) (a b : ℝ) (f g : ℕ → ℝ) (x : ℝ) :
    difference (m+1) (evenStep m a b f g) (oddStep m a b f g) x =
      (a-x)*(b-x)*difference m f g x := by
  unfold difference evenStep oddStep
  rw [extend_eval, extend_eval]
  simp only [evalVec, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  ring

/-- A nonzero alternating polynomial with all prescribed geometric roots.
The case m=1 uses the factor (1-x). Each induction step adds two roots. -/
theorem alternating_roots (r : ℝ) (hr : 0 < r) (m : ℕ) (hm : 0 < m) :
    ∃ f g : ℕ → ℝ, (∀ i < m, 0 < f i) ∧ (∀ i < m, 0 < g i) ∧
      ∀ k : ℕ, k+1 < 2*m → difference m f g (r^k) = 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hz : m = 0
    · subst m
      refine ⟨fun _ => 1, fun _ => 1, fun _ _ => zero_lt_one, fun _ _ => zero_lt_one, ?_⟩
      intro k hk
      have hk0 : k = 0 := by omega
      simp [hk0, difference, evalVec]
    have hp : 0 < m := Nat.pos_of_ne_zero hz
    obtain ⟨f,g,hf,hg,hroot⟩ := ih hp
    let a := r^(2*m-1)
    let b := r^(2*m)
    have ha : 0 < a := pow_pos hr _
    have hb : 0 < b := pow_pos hr _
    refine ⟨evenStep m a b f g, oddStep m a b f g, ?_, ?_, ?_⟩
    · unfold evenStep
      apply extend_pos m hp
      · intro i hi
        exact mul_pos (mul_pos ha hb) (hf i hi)
      · intro i hi
        exact add_pos (hf i hi) (mul_pos (add_pos ha hb) (hg i hi))
    · unfold oddStep
      apply extend_pos m hp
      · intro i hi
        exact add_pos (mul_pos (mul_pos ha hb) (hg i hi)) (mul_pos (add_pos ha hb) (hf i hi))
      · exact hg
    · intro k hk
      rw [step_identity]
      by_cases h : k+1 < 2*m
      · rw [hroot k h, mul_zero]
      · have he : k = 2*m-1 ∨ k = 2*m := by omega
        rcases he with he | he
        · rw [he]
          simp [a]
        · rw [he]
          simp [b]

/-- Odd and even exponents on the same geometric grid. -/
def grid (r : ℝ) (d i : ℕ) := r ^ (2*i+d)

lemma grid_sample (r : ℝ) (d k m : ℕ) (f : ℕ → ℝ) :
    sample (range m) (grid r d) f k = (r^k)^d * evalVec m f ((r^k)^2) := by
  unfold sample grid evalVec
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← pow_mul, Nat.mul_comm (2*i+d) k, pow_mul, pow_add, pow_mul]
  ring

/-- The lower bound holds at every resolution. The two mixtures have
strictly positive amplitudes and no shared pole, yet the first 2m-1
readings coincide. Their mass functions differ at the first odd pole. -/
theorem sharp (m : ℕ) (hm : 0 < m) (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    ∃ f g : ℕ → ℝ,
      (∀ i < m, 0 < f i ∧ 0 < g i) ∧
      (∀ i, grid r 1 i ∈ Set.Ioo (0 : ℝ) 1 ∧ grid r 2 i ∈ Set.Ioo (0 : ℝ) 1) ∧
      Function.Injective (grid r 1) ∧ Function.Injective (grid r 2) ∧
      (∀ i j, grid r 1 i ≠ grid r 2 j) ∧
      mass (range m) (grid r 1) f ≠ mass (range m) (grid r 2) g ∧
      ∀ k : ℕ, k+1 < 2*m →
        sample (range m) (grid r 1) f k = sample (range m) (grid r 2) g k := by
  obtain ⟨f,g,hf,hg,hroot⟩ := alternating_roots r hr m hm
  have hanti : StrictAnti (fun n : ℕ => r ^ n) := by
    apply strictAnti_nat_of_succ_lt
    intro n
    change r^(n+1) < r^n
    rw [pow_succ]
    simpa using mul_lt_mul_of_pos_left hr1 (pow_pos hr n)
  have hinj (d : ℕ) : Function.Injective (grid r d) := by
    intro i j he
    have h : 2*i+d = 2*j+d := hanti.injective he
    omega
  have hdis (i j : ℕ) : grid r 1 i ≠ grid r 2 j := by
    intro he
    have h : 2*i+1 = 2*j+2 := hanti.injective he
    omega
  refine ⟨f,g,fun i hi => ⟨hf i hi,hg i hi⟩,?_,hinj 1,hinj 2,hdis,?_,?_⟩
  · intro i
    exact ⟨⟨pow_pos hr _, by simpa [grid] using hanti (show 0 < 2*i+1 by omega)⟩,
      ⟨pow_pos hr _, by simpa [grid] using hanti (show 0 < 2*i+2 by omega)⟩⟩
  · intro he
    have hv := congrFun he (grid r 1 0)
    have hne (j : ℕ) : grid r 2 j ≠ grid r 1 0 := Ne.symm (hdis 0 j)
    simp only [mass, (hinj 1).eq_iff, hne, ite_false, sum_const_zero] at hv
    have hz : f 0 = 0 := by simpa [hm] using hv
    exact (hf 0 hm).ne' hz
  · intro k hk
    rw [grid_sample, grid_sample, pow_one]
    have he := sub_eq_zero.mp (hroot k hk)
    rw [he]
    ring

end
end WaveLib.NMR.Mixture
