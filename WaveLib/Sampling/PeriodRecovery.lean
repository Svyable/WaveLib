-- SPDX-License-Identifier: 0BSD
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Field

/-!
# Recovering a mean with an unknown integer period

For distinct p and q form the mean of the p by q array with entry z(i+j).
For p = q use just one block. The true period has a whole row of accurate
means. By symmetry it also has a whole column of accurate means. The maximum
of the row minima needs neither the true period nor a noise estimate.

Motivation: OpenAI, Vacuum gravitational collapse V, “Eliminating the unknown
echo period”. A bounded integer period is an extra assumption on sampled data.
-/

@[expose] public noncomputable section
namespace WaveLib.Period
open Finset

/-- An observed prefix has a latent trace within ε with mean a on every p-block. -/
def Fits (z : ℕ → ℝ) (N p : ℕ) (a ε : ℝ) : Prop :=
  ∃ x : ℕ → ℝ, (∀ i, i < N → |z i - x i| ≤ ε) ∧
    ∀ j, j + p ≤ N → (∑ i ∈ range p, x (j + i)) = (p : ℝ) * a

/-- Average a block of p consecutive readings starting at j. -/
def block (z : ℕ → ℝ) (p j : ℕ) : ℝ :=
  (∑ i ∈ range p, z (j + i)) / p

/-- An average of q overlapping p-blocks. -/
def rectangle (z : ℕ → ℝ) (p q : ℕ) : ℝ :=
  (∑ j ∈ range q, block z p j) / q

private theorem mean_bound {z : ℕ → ℝ} {p : ℕ} {a ε : ℝ}
    (hp : 0 < p) (h : ∀ i, i < p → |z i - a| ≤ ε) :
    |(∑ i ∈ range p, z i) / p - a| ≤ ε := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [div_sub' hp'.ne', abs_div, abs_of_pos hp', div_le_iff₀ hp']
  have hsum := (abs_sum_le_sum_abs (fun i => z i - a) (range p)).trans
    (sum_le_sum (fun i hi => h i (mem_range.mp hi)))
  simpa [sum_sub_distrib, mul_comm] using hsum

theorem Fits.block_bound {z : ℕ → ℝ} {N p j : ℕ} {a ε : ℝ}
    (h : Fits z N p a ε) (hp : 0 < p) (hj : j + p ≤ N) :
    |block z p j - a| ≤ ε := by
  obtain ⟨x, hx, hs⟩ := h
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hsum := (abs_sum_le_sum_abs (fun i => z (j+i) - x (j+i)) (range p)).trans
    (sum_le_sum (fun i hi => hx (j+i) (by have := mem_range.mp hi; omega)))
  unfold block
  rw [div_sub' hp'.ne', abs_div, abs_of_pos hp', div_le_iff₀ hp']
  simpa [sum_sub_distrib, hs j hj, mul_comm] using hsum

/-- Either dimension can be the unknown period. -/
theorem rectangle_comm (z : ℕ → ℝ) (p q : ℕ) :
    rectangle z p q = rectangle z q p := by
  unfold rectangle block
  rw [← sum_div, ← sum_div, div_div, div_div, sum_comm, mul_comm (p : ℝ)]
  simp only [Nat.add_comm]

/-- On the diagonal only the first block is needed. -/
def score (z : ℕ → ℝ) (p q : ℕ) : ℝ :=
  if p = q then block z p 0 else rectangle z p q

theorem score_comm (z : ℕ → ℝ) (p q : ℕ) : score z p q = score z q p := by
  by_cases h : p = q
  · rw [h]
  · simp only [score, ite_eq_right h, ite_eq_right (Ne.symm h), rectangle_comm z p q]

/-- Candidate periods for K = k + 2, including the smallest nontrivial cap. -/
def periods (k : ℕ) : Finset ℕ := Icc 1 (k+2)

theorem periods_nonempty (k : ℕ) : (periods k).Nonempty :=
  ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩

/-- Upper error control needs only bounds on observed block averages. -/
theorem score_bound {z : ℕ → ℝ} {k p q : ℕ} {a ε : ℝ}
    (hp : p ∈ periods k) (hq : q ∈ periods k)
    (h : ∀ j, j + p ≤ 2*k+2 → |block z p j - a| ≤ ε) :
    |score z p q - a| ≤ ε := by
  obtain ⟨hp₁, hp₂⟩ := mem_Icc.mp hp
  obtain ⟨hq₁, hq₂⟩ := mem_Icc.mp hq
  unfold score
  split
  · exact h 0 (by omega)
  · exact mean_bound (z := block z p) hq₁ (fun j hj => h j (by omega))

/-- A finite max-min estimator, using a prefix of length 2*k+2. -/
def recover (k : ℕ) (z : ℕ → ℝ) : ℝ :=
  (periods k).sup' (periods_nonempty k) fun p =>
    (periods k).inf' (periods_nonempty k) (score z p)

/-- The estimator inherits the error of every admissible block length. -/
theorem recover_of_blocks {z : ℕ → ℝ} {k p : ℕ} {a ε : ℝ}
    (hp : p ∈ periods k)
    (h : ∀ j, j + p ≤ 2*k+2 → |block z p j - a| ≤ ε) :
    |recover k z - a| ≤ ε := by
  unfold recover
  rw [abs_sub_le_iff]
  constructor
  · apply sub_le_iff_le_add.mpr
    apply sup'_le
    intro q hq
    refine (inf'_le (score z q) hp).trans ?_
    rw [score_comm]
    exact sub_le_iff_le_add.mp (abs_sub_le_iff.mp (score_bound hp hq h)).1
  · apply sub_le_comm.mpr
    refine le_trans ?_ (le_sup' (fun p => (periods k).inf' (periods_nonempty k) (score z p)) hp)
    apply le_inf'
    intro q hq
    exact sub_le_comm.mp (abs_sub_le_iff.mp (score_bound hp hq h)).2

/-- Uniform recovery from noisy observations, without supplying ε to the estimator. -/
theorem Fits.recover_bound {z : ℕ → ℝ} {k N p : ℕ} {a ε : ℝ}
    (h : Fits z N p a ε) (hp : p ∈ periods k) (hN : 2*k+2 ≤ N) :
    |recover k z - a| ≤ ε :=
  recover_of_blocks hp fun _ hj => h.block_bound (mem_Icc.mp hp).1 (hj.trans hN)

end WaveLib.Period
