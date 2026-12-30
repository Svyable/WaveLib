-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.Seed.DecisionCompression
public import MathEconLib.Decision.BlackwellGarbling
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Deterministic signal compression in MathEconLib's Blackwell order

This integration module consumes the pinned MathEconLib definitions and
value monotonicity theorem. The converse below concerns deterministic
reports. The separating task assigns weight one to each state and rewards
exact prediction of the target report.
-/
@[expose] public noncomputable section
namespace WaveLib.Blackwell
open MathEconLib.Decision WaveLib.Experiment
open scoped Classical

variable {Θ X Y A : Type*} [Fintype X] [Fintype Y]

def channel (r : Θ → X) : FiniteExperiment Θ X where
  kernel θ x := if r θ = x then 1 else 0
  kernel_nonneg θ x := by split <;> simp
  kernel_sum_one θ := by simp

theorem refines_iff_garbling [Nonempty Y] (r : Θ → X) (s : Θ → Y) :
    Refines r s ↔ IsGarbling (channel r) (channel s) := by
  constructor
  · intro h
    obtain ⟨d,hd⟩ := (refines_iff r s).mp h
    refine ⟨fun x y => if d x = y then 1 else 0, ?_, ?_, ?_⟩
    · intro x y
      change (0 : ℝ) ≤ if d x = y then 1 else 0
      split <;> simp
    · intro x
      simp
    · intro θ y
      simp only [channel, ite_mul, one_mul, zero_mul]
      simp [hd]
  · rintro ⟨M,_,_,h⟩ x _ y _ he
    have e := (h x (s x)).trans (by
      rw [h y (s x)]
      simp only [channel, he] :
        (∑ a, (channel r).kernel x a * M a (s x)) = (channel s).kernel y (s x))
    by_contra ne
    simp [channel, Ne.symm ne] at e

variable [Fintype Θ] [Fintype A] [Nonempty A]

theorem value_mono [Nonempty Y] {r : Θ → X} {s : Θ → Y} (h : Refines r s)
    (p : Θ → ℝ) (u : Θ → A → ℝ) :
    experimentValue p (channel s) u ≤ experimentValue p (channel r) u :=
  experimentValue_le_of_isGarbling p u ((refines_iff_garbling _ _).mp h)

omit [Fintype A] [Nonempty A] in
/-- A policy on observed reports earns its direct state-by-state payoff. -/
theorem payoff_sum (r : Θ → X) (p : Θ → ℝ) (u : Θ → A → ℝ) (d : X → A) :
    (∑ x, signalPayoff p (channel r) u x (d x)) = ∑ θ, p θ * u θ (d (r θ)) := by
  unfold signalPayoff
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro θ _
  simp [channel, mul_ite, ite_mul]

theorem optimal_rule (r : Θ → X) (p : Θ → ℝ) (u : Θ → A → ℝ) :
    ∃ d : X → A, experimentValue p (channel r) u = ∑ θ, p θ * u θ (d (r θ)) := by
  have pick (x : X) := Finset.exists_max_image Finset.univ
    (signalPayoff p (channel r) u x) Finset.univ_nonempty
  let d : X → A := fun x => (pick x).choose
  refine ⟨d,?_⟩
  rw [← payoff_sum r p u d, experimentValue]
  apply Finset.sum_congr rfl
  intro x _
  apply le_antisymm
  · apply Finset.sup'_le
    exact (pick x).choose_spec.2
  · exact signalPayoff_le_sup _ _ _ _ _

/-- One task suffices to test deterministic dominance. -/
def prediction (s : Θ → Y) (θ : Θ) (a : Y) : ℝ := if s θ = a then 1 else 0

theorem prediction_iff [Nonempty Y] (r : Θ → X) (s : Θ → Y) :
    (∑ _ : Θ, (1 : ℝ)) ≤ experimentValue (fun _ => 1) (channel r) (prediction s) ↔
      Refines r s := by
  constructor
  · intro h
    obtain ⟨d,e⟩ := optimal_rule r (fun _ => 1) (prediction s)
    rw [e] at h
    have ub : ∀ θ ∈ Finset.univ, (1 : ℝ) * prediction s θ (d (r θ)) ≤ 1 := by
      intro θ _
      unfold prediction
      split <;> simp
    have eq := (Finset.sum_eq_sum_iff_of_le ub).mp
      (le_antisymm (Finset.sum_le_sum ub) h)
    apply (refines_iff r s).mpr
    refine ⟨d, fun θ => ?_⟩
    by_contra ne
    have t := eq θ (Finset.mem_univ θ)
    simp [prediction,Ne.symm ne] at t
  · intro h
    obtain ⟨d,hd⟩ := (refines_iff r s).mp h
    have hl := Finset.sum_le_sum (s := Finset.univ) (fun x _ =>
      signalPayoff_le_sup (fun _ => 1) (channel r) (prediction s) x (d x))
    rw [payoff_sum] at hl
    simpa [prediction, hd, experimentValue] using hl

/-- For deterministic reports, the entire finite decision order is
equivalent to simulation. Testing just the target's own alphabet suffices. -/
theorem blackwell_iff [Nonempty Y] (r : Θ → X) (s : Θ → Y) :
    (∀ (p : Θ → ℝ) (u : Θ → Y → ℝ),
      experimentValue p (channel s) u ≤ experimentValue p (channel r) u) ↔
    IsGarbling (channel r) (channel s) := by
  rw [← refines_iff_garbling]
  constructor
  · intro h
    have hs := (prediction_iff s s).mpr (fun _ _ _ _ e => e)
    exact (prediction_iff r s).mp (hs.trans (h _ _))
  · exact fun hr p u => value_mono hr p u

theorem compression_iff [Nonempty X] (r : Θ → X) (encode : X → Y) :
    (∀ (p : Θ → ℝ) (u : Θ → X → ℝ),
      experimentValue p (channel (encode ∘ r)) u = experimentValue p (channel r) u) ↔
      Refines (encode ∘ r) r := by
  constructor
  · intro h
    exact (refines_iff_garbling _ _).mpr ((blackwell_iff _ _).mp (fun p u => (h p u).ge))
  · intro h p u
    have : Nonempty Y := Nonempty.map encode inferInstance
    have forward : Refines r (encode ∘ r) := fun _ _ _ _ e => congrArg encode e
    exact le_antisymm (value_mono forward p u) (value_mono h p u)

/-- An operational mask condition equivalent to all target-alphabet decision tests. -/
theorem mask_iff [Nonempty Y] {Q : Type*} (test : Θ → Q → Bool)
    (s : Finset Q) (target : Θ → Y) :
    Covers (fun _ => True) test target s ↔
      ∀ (p : Θ → ℝ) (u : Θ → Y → ℝ),
        experimentValue p (channel target) u ≤ experimentValue p (channel (observe test s)) u :=
  (covers_iff _ _ _ _).trans ((refines_iff_garbling _ _).trans (blackwell_iff _ _).symm)

end WaveLib.Blackwell
