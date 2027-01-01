-- SPDX-License-Identifier: 0BSD
module
public import WaveLib.Seed.DriftRecovery
import Mathlib.Tactic.Linarith

/-! # Three instruments with one arbitrary trace failure -/
@[expose] public noncomputable section
namespace WaveLib.Metrics.Drift

variable {N : ℕ} {t x : Fin N → ℝ} {l r m : Fin N} {ε R : ℝ}

/-- Two traces have the same gain. Their affine backgrounds and errors can differ. -/
def Redundant (t x : Fin N → ℝ) (ε R : ℝ)
    (d : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ) → ℝ) : Prop :=
  ∀ a b c g, ((Fits t x a ε g ∧ Fits t x b ε g) ∨
    (Fits t x a ε g ∧ Fits t x c ε g) ∨ (Fits t x b ε g ∧ Fits t x c ε g)) →
    |d a b c - g| ≤ R

/-- Median aggregation tolerates a failed instrument at the single-trace minimax radius.
Identical inputs show no three-trace rule can do better. -/
theorem redundant_iff (he : 0 ≤ ε) (hl : t l = 0) (hr : t r = 1)
    (hm : 0 ≤ t m ∧ t m ≤ 1) (hg : 0 < gap t x l r m)
    (hmax : ∀ i, 0 ≤ gap t x l r i ∧ gap t x l r i ≤ gap t x l r m) :
    (∃ d, Redundant t x ε R d) ↔ 2 * ε / gap t x l r m ≤ R := by
  rw [← attainable_iff he hl hr hm hg hmax]
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨fun y => d y y y, fun y g h => hd y y y g (.inl ⟨h, h⟩)⟩
  · rintro ⟨d, hd⟩
    refine ⟨fun a b c => max (min (d a) (d b)) (min (max (d a) (d b)) (d c)), ?_⟩
    intro a b c g h
    rw [abs_le]
    rcases h with ⟨u,v⟩ | ⟨u,v⟩ | ⟨u,v⟩ <;>
      have hu := abs_le.mp (hd _ _ u) <;>
      have hv := abs_le.mp (hd _ _ v) <;> grind

end WaveLib.Metrics.Drift
