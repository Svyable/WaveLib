-- SPDX-License-Identifier: 0BSD
module
public import WaveLib.LocalNoiseCone
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Fault-cone controls: exact finite witness, wrapping and missing closure -/
@[expose] public noncomputable section
namespace WaveLib.LocalNoiseCone.Regression
open scoped BigOperators

/-- Four disjoint one-fault histories on the depth-two line cone. -/
def fault (a : Fin 4) (t : ℕ) (x : ℤ) : Prop :=
  (a.val = 0 ∧ t = 1 ∧ x = 0) ∨
  (a.val ≠ 0 ∧ t = 0 ∧ x = (a.val:ℤ)-2)

/-- A persistent failure propagates one cell per update. -/
def bad (a : Fin 4) : ℕ → ℤ → Prop
  | 0, _ => False
  | t+1,x => fault a t x ∨ bad a t (x-1) ∨ bad a t x ∨ bad a t (x+1)

theorem closed : ClosedNoise bad fault := by
  intro a t x h₀ h₁ h₂ h₃
  simp only [bad, not_or]
  exact ⟨h₀,h₁,h₂,h₃⟩

/-- Four equiprobable scenarios, each with only one fault. -/
def weight (_ : Fin 4) : ℝ := 1/4

theorem weight_total : ∑ a, weight a = 1 := by
  norm_num [Fin.sum_univ_four, weight]

theorem marginal (t : ℕ) (x : ℤ) :
    mass weight (fun a => fault a t x) ≤ 1/4 := by
  classical
  unfold mass
  rw [Fin.sum_univ_four]
  simp only [fault, weight]
  norm_num <;> split_ifs <;> norm_num <;> omega

theorem all_bad (a : Fin 4) : bad a 2 0 := by
  fin_cases a <;> norm_num [bad, fault]

/-- The four disjoint marginal events attain the depth-two line bound. -/
theorem line_sharp : mass weight (fun a => bad a 2 0) = 1 := by
  classical
  unfold mass
  simp only [ite_eq_left (all_bad _), weight]
  norm_num [Fin.sum_univ_four]

/-- The bound is also certified through the general native cone theorem. -/
theorem line_certified : mass weight (fun a => bad a 2 0) ≤ 1 := by
  have h := cone_line closed (fun _ _ => by simp [bad]) weight
    (fun _ => by norm_num [weight]) (1/4) marginal 2 0
  norm_num at h
  exact h

/-- Five cells, three update depths: exact count 1+3+5. -/
theorem ring_five_three : (footprint 3 (0 : ZMod 5)).card = 9 := by
  rw [ring_footprint_card]
  norm_num [Finset.sum_range_succ]

/-- Two cells and three depths: 1+2+2=5, strictly below both coarse caps. -/
theorem ring_two_three : (footprint 3 (0 : ZMod 2)).card = 5 := by
  rw [ring_footprint_card]
  norm_num [Finset.sum_range_succ]

/-- On a one-cell ring the two update times can be disjoint bad events. -/
def ringFault (a : Fin 2) (t : ℕ) (_ : ZMod 1) : Prop := a.val = t

def ringBad (a : Fin 2) (t : ℕ) (_ : ZMod 1) : Prop := a.val < t

def ringWeight (_ : Fin 2) : ℝ := 1/2

theorem ring_closed : ClosedNoise ringBad ringFault := by
  intro a t x hf _ hp _
  simp only [ringBad, ringFault] at *
  omega

theorem ring_marginal (t : ℕ) (x : ZMod 1) :
    mass ringWeight (fun a => ringFault a t x) ≤ 1/2 := by
  classical
  unfold mass
  rw [Fin.sum_univ_two]
  norm_num [ringFault, ringWeight] <;> split_ifs <;> norm_num <;> omega

/-- Sharpness even when the line cone would overcount wrapped sites. -/
theorem ring_sharp : mass ringWeight (fun a => ringBad a 2 0) = 1 := by
  classical
  norm_num [mass, Fin.sum_univ_two, ringBad, ringWeight]

theorem ring_certified : mass ringWeight (fun a => ringBad a 2 0) ≤ 1 := by
  have h := cone_ring_exact ring_closed (fun _ _ => by simp [ringBad]) ringWeight
    (fun _ => by norm_num [ringWeight]) (1/2) ring_marginal 2 0
  norm_num [Finset.sum_range_succ] at h
  exact h

/-- The initial condition alone does not suffice: the noiseless system can
intrinsically leave its good set if the closure premise is omitted. -/
theorem closure_needed :
    (∀ x : ℤ, ¬((fun (_ : Unit) (t : ℕ) (_ : ℤ) => 0 < t) () 0 x)) ∧
    (∀ t x, ¬((fun (_ : Unit) (_ : ℕ) (_ : ℤ) => False) () t x)) ∧
    ((fun (_ : Unit) (t : ℕ) (_ : ℤ) => 0 < t) () 1 0) ∧
    ¬ ClosedNoise (fun (_ : Unit) (t : ℕ) (_ : ℤ) => 0 < t)
      (fun (_ : Unit) (_ : ℕ) (_ : ℤ) => False) := by
  refine ⟨by simp, by simp, by decide, ?_⟩
  intro h
  have bad := h () 0 0 (by simp) (by simp) (by simp) (by simp)
  simp at bad

end WaveLib.LocalNoiseCone.Regression
