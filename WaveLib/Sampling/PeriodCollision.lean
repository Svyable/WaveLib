-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.Sampling.PeriodRecovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Indistinguishable periodic records one sample below the recovery threshold

For period cap `K = k + 2`, place the same pulse at index `k` in two periodic
trains of periods `k + 2` and `k + 1`. Their first `2*k + 1` entries coincide,
and the difference of their means scales freely with the pulse amplitude.
The witnesses are periodic on all natural indices, even if the record is short.
-/

@[expose] public noncomputable section

namespace WaveLib.Period

open Finset

/-- A train with a single pulse of height `A` at residue `k` modulo `p`. -/
def pulseTrain (p k : ℕ) (A : ℝ) (i : ℕ) : ℝ :=
  if i % p = k then A else 0

theorem pulseTrain_periodic (p k : ℕ) (A : ℝ) (i : ℕ) :
    pulseTrain p k A (i + p) = pulseTrain p k A i := by
  simp [pulseTrain, Nat.add_mod_right]

/-- Each complete window contains exactly one pulse. -/
theorem pulseTrain_sum {k p : ℕ} (h : k < p) (A : ℝ) (j : ℕ) :
    (∑ i ∈ range p, pulseTrain p k A (j + i)) = A := by
  induction j with
  | zero =>
    simp only [Nat.zero_add]
    rw [sum_eq_single_of_mem k (mem_range.mpr h)]
    · simp [pulseTrain, Nat.mod_eq_of_lt h]
    · intro i hi hne
      simp [pulseTrain, Nat.mod_eq_of_lt (mem_range.mp hi), hne]
  | succ j ih =>
    have hw := sum_range_succ (fun i => pulseTrain p k A (j + i)) p
    rw [sum_range_succ', ih, pulseTrain_periodic] at hw
    have shift (i : ℕ) : j.succ + i = j + (i + 1) := by omega
    simpa only [shift] using add_right_cancel hw

/-- Before the second pulse, the period cannot be read from the data. -/
theorem pulseTrain_prefix {i k p : ℕ} (h : k < p) (hi : i < k + p) (A : ℝ) :
    pulseTrain p k A i = if i = k then A else 0 := by
  by_cases h' : i < p
  · simp [pulseTrain, Nat.mod_eq_of_lt h']
  · have hle : p ≤ i := by omega
    have hlt : i - p < p := by omega
    have hne : i - p ≠ k := by omega
    have hnk : i ≠ k := by omega
    unfold pulseTrain
    rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hlt, ite_eq_right hne, ite_eq_right hnk]

/-- A prescribed mean gap is already possible with zero noise. -/
theorem period_collision (k : ℕ) {N : ℕ} (hN : N ≤ 2*k+1) (d : ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) :
    ∃ z a b, Fits z N (k+2) a ε ∧ Fits z N (k+1) b ε ∧ b - a = d := by
  let A := ((k : ℝ) + 1) * (k + 2) * d
  let z : ℕ → ℝ := fun i => if i = k then A else 0
  have fit (p : ℕ) (hp : k < p) (a : ℝ) (ha : A = (p : ℝ) * a) :
      Fits z N p a ε := by
    refine ⟨pulseTrain p k A, ?_, fun j _ => (pulseTrain_sum hp A j).trans ha⟩
    intro i hi
    rw [pulseTrain_prefix (i := i) hp (by omega)]
    simpa [z] using hε
  refine ⟨z, ((k : ℝ) + 1) * d, ((k : ℝ) + 2) * d, ?_, ?_, ?_⟩
  · apply fit (k+2) (by omega)
    unfold A
    push_cast
    ring
  · apply fit (k+1) (by omega)
    unfold A
    push_cast
    ring
  · ring

/-- No real-valued decoder has a finite uniform error bound on this prefix. -/
theorem short_record_impossible (k : ℕ) {N : ℕ} (hN : N ≤ 2*k+1) {ε : ℝ}
    (hε : 0 ≤ ε) (decode : (ℕ → ℝ) → ℝ) (R : ℝ) :
    ∃ z p a, 0 < p ∧ p ≤ k+2 ∧ Fits z N p a ε ∧ R < |decode z - a| := by
  obtain ⟨z, a, b, ha, hb, hd⟩ := period_collision k hN (2*R+1) hε
  by_cases h : R < |decode z - a|
  · exact ⟨z, k+2, a, by omega, le_rfl, ha, h⟩
  · refine ⟨z, k+1, b, by omega, by omega, hb, ?_⟩
    by_contra h'
    linarith [(abs_le.mp (le_of_not_gt h)).2, (abs_le.mp (le_of_not_gt h')).1]

end WaveLib.Period
