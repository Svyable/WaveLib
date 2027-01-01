-- SPDX-License-Identifier: 0BSD
module
public import WaveLib.Seed.DriftRecovery
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# ATC-W061 variation: adversarial failure of whole drift instruments

An allowed reliable set can depend on the observation. Good instruments
share a gain but have independent affine baselines and bounded errors.
Others may emit arbitrary traces. The feasible gain set need not be convex.
-/
@[expose] public noncomputable section
namespace WaveLib.Metrics.Drift
variable {J : Type*} {N : ℕ}

/-- A reliable set is hidden from the decoder. -/
def PanelFits (A : Set (Set J)) (t x : Fin N → ℝ) (y : J → Fin N → ℝ)
    (ε g : ℝ) : Prop :=
  ∃ S ∈ A, ∀ j ∈ S, Fits t x (y j) ε g

/-- Two possible worlds share one accurate chord estimate. -/
theorem panel_span {A : Set (Set J)} {t x : Fin N → ℝ} {ε a b : ℝ}
    {l r m : Fin N} {y : J → Fin N → ℝ}
    (meet : ∀ S ∈ A, ∀ T ∈ A, ∃ j ∈ S, j ∈ T)
    (hl : t l = 0) (hr : t r = 1) (hm : 0 ≤ t m ∧ t m ≤ 1)
    (hg : 0 < gap t x l r m)
    (ha : PanelFits A t x y ε a) (hb : PanelFits A t x y ε b) :
    a - 2 * ε / gap t x l r m ≤ b + 2 * ε / gap t x l r m := by
  obtain ⟨S, hS, h⟩ := ha
  obtain ⟨T, hT, k⟩ := hb
  obtain ⟨j, hj, hj'⟩ := meet S hS T hT
  have p := recover_guarantees hl hr hm hg (y j) a (h j hj)
  have q := recover_guarantees hl hr hm hg (y j) b (k j hj')
  linarith only [(abs_le.mp p).1, (abs_le.mp q).2]

/-- Exact minimax radius for an arbitrary nonempty family of failure patterns.
No finite guarantee survives disjoint possible reliable sets. -/
theorem panel_radius_iff (A : Set (Set J)) (hA : A.Nonempty)
    {t x : Fin N → ℝ} {ε R : ℝ} {l r m : Fin N}
    (he : 0 ≤ ε) (hl : t l = 0) (hr : t r = 1) (hm : 0 ≤ t m ∧ t m ≤ 1)
    (hg : 0 < gap t x l r m)
    (hmax : ∀ i, 0 ≤ gap t x l r i ∧ gap t x l r i ≤ gap t x l r m) :
    (∃ D : (J → Fin N → ℝ) → ℝ, ∀ y g, PanelFits A t x y ε g → |D y - g| ≤ R) ↔
      (∀ S ∈ A, ∀ T ∈ A, ∃ j ∈ S, j ∈ T) ∧ 2 * ε / gap t x l r m ≤ R := by
  classical
  constructor
  · rintro ⟨D, hD⟩
    obtain ⟨U, hU⟩ := hA
    have hR := (attainable_iff (R := R) he hl hr hm hg hmax).mp
      ⟨fun y => D (fun _ => y), fun y g hy => hD _ g ⟨U, hU, fun _ _ => hy⟩⟩
    refine ⟨?_, hR⟩
    intro S hS T hT
    by_contra bad
    have hn := (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) he) hg.le).trans hR
    let y := fun (j : J) (i : Fin N) => if j ∈ S then (0 : ℝ) else (2 * R + 1) * x i
    have a : PanelFits A t x y ε 0 := by
      refine ⟨S, hS, fun j hj => ⟨le_rfl, 0, 0, fun i => ?_⟩⟩
      simpa [y, hj] using he
    have b : PanelFits A t x y ε (2 * R + 1) := by
      refine ⟨T, hT, fun j hj => ⟨by linarith, 0, 0, fun i => ?_⟩⟩
      have hj' : j ∉ S := fun h => bad ⟨j, h, hj⟩
      simpa [y, hj'] using he
    linarith only [(abs_le.mp (hD y _ a)).2, (abs_le.mp (hD y _ b)).1]
  · rintro ⟨meet, hR⟩
    let L := fun y => {z : ℝ | ∃ a, PanelFits A t x y ε a ∧ z = a - R}
    refine ⟨fun y => sSup (L y), fun y g hy => ?_⟩
    have mem : g - R ∈ L y := ⟨g, hy, rfl⟩
    have ub : ∀ z ∈ L y, z ≤ g + R := by
      rintro z ⟨a, ha, rfl⟩
      linarith only [panel_span meet hl hr hm hg ha hy, hR]
    have lo := le_csSup (show BddAbove (L y) from ⟨g + R, ub⟩) mem
    have hi := csSup_le (show (L y).Nonempty from ⟨_, mem⟩) ub
    exact abs_le.mpr ⟨by linarith, by linarith⟩
end WaveLib.Metrics.Drift
