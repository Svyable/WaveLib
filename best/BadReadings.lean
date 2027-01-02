/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: 0BSD
Authors: Sven Hardy Benson
-/
module

public import WaveLib.Recovery.WeightedSum
public import WaveLib.Sampling.FaultyLinks

/-! # Measurements when some readings are badly wrong

An unknown `x` lies in a set `K`. The instrument `i` reads `a i x` within `ε i`, except that up to
`k` readings may show anything, and nothing says which ones. A linear quantity `ℓ x` is wanted.

* `exists_recoversDespite_iff_pairs`: some procedure is right within `C` if and only if, whichever
  `2 * k` readings are left out, two states that the others cannot tell apart never differ by more
  than `2 * C` in `ℓ`. Nothing is assumed about `K`.
* `exists_recoversDespite_iff_deleted`: for convex `K` this says that `ℓ` is known within `C` from
  the other readings alone, whichever `2 * k` are left out. So not knowing which `k` readings are
  bad costs exactly as much as losing twice as many readings and knowing which.
* `exists_recoversDespite_iff_weighted`: each of these reduced problems is solved by a weighted sum
  of at most `dim E` readings.
* `weights_eq_zero`: but one weighted sum for the whole problem never works. If a single reading may
  be bad, a weighted sum with a finite error gives every reading the weight zero. Without bad
  readings a weighted sum is as good as any procedure (`exists_recovers_iff_affine`), so this is
  where more than a weighted sum is needed.

`WaveLib.Sampling.FaultyLinks` is the case of differences over a network, where the error is a
distance. The doubling is the usual one for errors against erasures in coding theory. For linear
readings that are otherwise exact it is in E. J. Candès and T. Tao, *Decoding by linear
programming*, IEEE Trans. Inform. Theory 51 (2005), and H. Fawzi, P. Tabuada and S. Diggavi, IEEE
Trans. Automat. Control 59 (2014), and what stays recoverable for any such system is described in
arXiv 2510.24215. Optimal error bounds with noise are in S. Mishra, Y. Shoukry, N. Karamchandani,
S. Diggavi and P. Tabuada, *Secure state estimation against sensor attacks in the presence of
noise*, IEEE Trans. Control Netw. Syst. 4 (2017), for random noise in a dynamical system. This file
has the exact error for one linear quantity, error bounds per instrument and any convex prior
knowledge. -/

@[expose] public section

namespace WaveLib.Recovery

open Finset Module WaveLib.Sampling

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E]

/-- The procedure `D` gives `ℓ x` within `C` for every state in `K`, although up to `k` readings may
be anything. The others are within the bound of their instrument. -/
def RecoversDespite (K : Set E) (a : ι → E →ₗ[ℝ] ℝ) (ε : ι → ℝ) (ℓ : E →ₗ[ℝ] ℝ) (k : ℕ) (C : ℝ)
    (D : (ι → ℝ) → ℝ) : Prop :=
  ∀ x ∈ K, ∀ (S : Finset ι) (y : ι → ℝ), #S ≤ k → (∀ i ∉ S, |y i - a i x| ≤ ε i) →
    |D y - ℓ x| ≤ C

variable {K : Set E} {a : ι → E →ₗ[ℝ] ℝ} {ε : ι → ℝ} {ℓ : E →ₗ[ℝ] ℝ} {k : ℕ} {C : ℝ}

/-- A set of at most `2 * k` readings is the union of two sets of at most `k`. -/
theorem exists_union_eq_of_card_le [DecidableEq ι] {S : Finset ι} (hS : #S ≤ 2 * k) :
    ∃ A B : Finset ι, #A ≤ k ∧ #B ≤ k ∧ A ∪ B = S := by
  rcases le_total #S k with h | h
  · exact ⟨S, ∅, h, by rw [card_empty]; exact Nat.zero_le k, union_empty S⟩
  · obtain ⟨A, hA, hAk⟩ := exists_subset_card_eq h
    refine ⟨A, S \ A, hAk.le, ?_, union_sdiff_of_subset hA⟩
    rw [card_sdiff_of_subset hA]
    lia

/-- **Bad readings count twice.** Some procedure is right within `C` if and only if, whichever
`2 * k` readings are left out, states that the others cannot tell apart differ by at most `2 * C`
in `ℓ`. -/
theorem exists_recoversDespite_iff_pairs (hε : ∀ i, 0 ≤ ε i) :
    (∃ D, RecoversDespite K a ε ℓ k C D) ↔ ∀ S : Finset ι, #S ≤ 2 * k → ∀ x ∈ K, ∀ x' ∈ K,
      (∀ i ∉ S, |a i x - a i x'| ≤ 2 * ε i) → ℓ x - ℓ x' ≤ 2 * C := by
  classical
  have hR : (∃ D, RecoversDespite K a ε ℓ k C D) ↔ ∃ D : (ι → ℝ) → ℝ, ∀ x y,
      (x ∈ K ∧ ∃ S : Finset ι, #S ≤ k ∧ ∀ i ∉ S, |y i - a i x| ≤ ε i) → |D y - ℓ x| ≤ C :=
    exists_congr fun D => ⟨fun h x y ⟨hx, S, hS, hy⟩ => h x hx S y hS hy,
      fun h x hx S y hS hy => h x y ⟨hx, S, hS, hy⟩⟩
  rw [hR, exists_decoder_iff _ fun x => ℓ x]
  constructor
  · intro h S hS x hx x' hx' hxx'
    obtain ⟨A, B, hA, hB, rfl⟩ := exists_union_eq_of_card_le hS
    -- the readings in `A` are bad for `x` and the others in `B` are bad for `x'`
    let y : ι → ℝ := fun i =>
      if i ∈ A then a i x' else if i ∈ B then a i x else (a i x + a i x') / 2
    refine h x x' y ⟨hx, A, hA, fun i hi => ?_⟩ ⟨hx', B, hB, fun i hi => ?_⟩
    · by_cases hiB : i ∈ B
      · have hy : y i = a i x := by simp only [y, hi, hiB, ite_true, ite_false]
        rw [hy, sub_self, abs_zero]
        exact hε i
      · have hy : y i = (a i x + a i x') / 2 := by simp only [y, hi, hiB, ite_false]
        have := abs_le.mp (hxx' i (by rw [mem_union, not_or]; exact ⟨hi, hiB⟩))
        rw [hy, abs_le]
        constructor <;> linarith only [this.1, this.2]
    · by_cases hiA : i ∈ A
      · have hy : y i = a i x' := by simp only [y, hiA, ite_true]
        rw [hy, sub_self, abs_zero]
        exact hε i
      · have hy : y i = (a i x + a i x') / 2 := by simp only [y, hi, hiA, ite_false]
        have := abs_le.mp (hxx' i (by rw [mem_union, not_or]; exact ⟨hiA, hi⟩))
        rw [hy, abs_le]
        constructor <;> linarith only [this.1, this.2]
  · rintro h x x' y ⟨hx, A, hA, hy⟩ ⟨hx', B, hB, hy'⟩
    refine h (A ∪ B) ((card_union_le A B).trans (by lia)) x hx x' hx' fun i hi => ?_
    rw [mem_union, not_or] at hi
    have h1 := abs_le.mp (hy i hi.1)
    have h2 := abs_le.mp (hy' i hi.2)
    rw [abs_le]
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]

/-- **The price of not knowing which readings are bad** is exactly twice as many lost readings. -/
theorem exists_recoversDespite_iff_deleted (hε : ∀ i, 0 ≤ ε i) (hK : Convex ℝ K) :
    (∃ D, RecoversDespite K a ε ℓ k C D) ↔ ∀ S : Finset ι, #S ≤ 2 * k →
      ∃ D, RecoversWithin K (LinearMap.pi fun i : {i // i ∉ S} => a i)
        (box fun i : {i // i ∉ S} => ε i) ℓ C D := by
  rw [exists_recoversDespite_iff_pairs hε]
  refine forall₂_congr fun S _ => ?_
  rw [exists_recovers_iff_pairs hK _ (convex_box _)]
  constructor
  · intro h t ht
    obtain ⟨x, hx, x', hx', hxx', rfl⟩ := (mem_confusion_box_iff _ _).mp ht
    exact h x hx x' hx' fun i hi => hxx' ⟨i, hi⟩
  · intro h x hx x' hx' hxx'
    exact h _ ((mem_confusion_box_iff _ _).mpr ⟨x, hx, x', hx', fun i => hxx' i i.2, rfl⟩)

/-- Each of the reduced problems is solved by a weighted sum of at most `dim E` readings. -/
theorem exists_recoversDespite_iff_weighted [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]
    (hε : ∀ i, 0 ≤ ε i) (hK : Convex ℝ K) :
    (∃ D, RecoversDespite K a ε ℓ k C D) ↔ ∀ S : Finset ι, #S ≤ 2 * k →
      ∃ (w : {i // i ∉ S} → ℝ) (c : ℝ), #{i | w i ≠ 0} ≤ finrank ℝ E ∧
        RecoversWithin K (LinearMap.pi fun i : {i // i ∉ S} => a i)
          (box fun i : {i // i ∉ S} => ε i) ℓ C fun y => ∑ i, w i * y i + c := by
  rw [exists_recoversDespite_iff_deleted hε hK]
  exact forall₂_congr fun S _ =>
    ⟨fun ⟨_, hD⟩ => exists_few_readings_card (fun i : {i // i ∉ S} => a i)
      (ε := fun i : {i // i ∉ S} => ε i) (fun i => hε i) hK hD, fun ⟨_, _, _, h⟩ => ⟨_, h⟩⟩

/-- **A weighted sum is not enough when a reading may be bad.** If it has a finite error although
one reading may be anything, then all its weights are zero. -/
theorem weights_eq_zero [Fintype ι] (hε : ∀ i, 0 ≤ ε i) (hK : K.Nonempty) (hk : 1 ≤ k) {w : ι → ℝ}
    {c : ℝ} (h : RecoversDespite K a ε ℓ k C fun y => ∑ i, w i * y i + c) : w = 0 := by
  classical
  obtain ⟨x, hx⟩ := hK
  funext j
  by_contra hj
  change w j ≠ 0 at hj
  have key : ∀ z : ℝ, |∑ i, w i * a i x + w j * z + c - ℓ x| ≤ C := by
    intro z
    have h1 := h x hx {j} (fun i => a i x + if i = j then z else 0)
      (by rw [card_singleton]; exact hk) fun i hi => by
        rw [mem_singleton] at hi
        rw [ite_eq_right hi, add_zero, sub_self, abs_zero]
        exact hε i
    have h2 : ∑ i, w i * (a i x + if i = j then z else 0) = ∑ i, w i * a i x + w j * z := by
      simp only [mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
    change |∑ i, w i * (a i x + if i = j then z else 0) + c - ℓ x| ≤ C at h1
    rwa [h2] at h1
  have h0 := abs_le.mp (key 0)
  have h1 := abs_le.mp (key ((2 * |C| + 1) / w j))
  rw [mul_div_cancel₀ _ hj] at h1
  rw [mul_zero] at h0
  have h3 := le_abs_self C
  linarith only [h0.1, h1.2, h3]

/-- So such a weighted sum is a constant, and is right only if no reading was needed. -/
theorem abs_const_sub_le [Fintype ι] (hε : ∀ i, 0 ≤ ε i) (hk : 1 ≤ k) {w : ι → ℝ} {c : ℝ}
    (h : RecoversDespite K a ε ℓ k C fun y => ∑ i, w i * y i + c) {x : E} (hx : x ∈ K) :
    |c - ℓ x| ≤ C := by
  have hw := weights_eq_zero hε ⟨x, hx⟩ hk h
  subst hw
  have h1 := h x hx ∅ (fun i => a i x) (by rw [card_empty]; exact Nat.zero_le k) fun i _ => by
    rw [sub_self, abs_zero]
    exact hε i
  simpa only [Pi.zero_apply, zero_mul, sum_const_zero, zero_add] using h1

end WaveLib.Recovery
