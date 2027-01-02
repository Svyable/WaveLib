-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Foundations.Transmission
public import WaveLib.Sampling.UnwrapNetwork
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# How far apart can phasor units be?

Phasor units at some buses of a connected grid report the voltage angle modulo `2 * π`, with error
at most `ε` radians. Across each line `e` the angle differs by at most `limit e`. One snapshot is
taken, with no history. The question is when it determines the true angle differences between the
units, including whole turns.

* `exists_angles_iff`: one reconstruction gets all of them right within `2 * ε` exactly when the
  units are connected by steps from unit to unit of total limit less than `π - 2 * ε`, each step
  along the best route through the grid. Buses without a unit do not have to be known.
* `hops_iff`: with one limit `L` for all lines a step of `k` lines is allowed when
  `k * L + 2 * ε < π`.
* `five_lines_iff`: at 30 degrees a line and angles read within one degree, that is five lines.
* `not_exists_angles_of_six_lines`: two units six lines apart are already too far.
* `exists_flows`: with such a placement the flow on every line between two units, in the linearized
  lossless proxy `dcLineFlow`, is known within `2 * |b| * ε`.

The unwrapping theorem is `WaveLib.Sampling.UnwrapNetwork`. The limits are assumptions about the
state of the grid. Nothing here is a statement about AC power flow, a particular instrument, the
time alignment of the reports or the safety of a grid.
-/

@[expose] public noncomputable section

open Real SimpleGraph WaveLib.Sampling EnergyLib.Foundations.Transmission

namespace EnergyLib.PhasorPlacement

variable {V : Type*} {G : SimpleGraph V} {limit : Sym2 V → ℝ} {ε L : ℝ} {M : Set V}

/-- Two buses with units are within reach if the limits along the best route between them leave room
for the reading errors. -/
def reach (G : SimpleGraph V) (limit : Sym2 V → ℝ) (ε : ℝ) (M : Set V) : SimpleGraph M :=
  reliable ⊤ (distOn G limit M) (2 * π) ε

theorem reach_adj {a b : M} :
    (reach G limit ε M).Adj a b ↔ a ≠ b ∧ stepDist G limit a b + 2 * ε < π := by
  change (a ≠ b ∧ 2 * stepDist G limit a b + 4 * ε < 2 * π) ↔ _
  exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩

/-- From the reports of the units at `M`, `X` gives angles whose differences are all right within
`2 * ε`, for every state of the grid within its limits and every reading error up to `ε`. -/
def Recovers (G : SimpleGraph V) (limit : Sym2 V → ℝ) (ε : ℝ) (M : Set V)
    (X : (M → AddCircle (2 * π)) → M → ℝ) : Prop :=
  ∀ θ y, StepsWithin G limit θ → ReadsWithin (2 * π) (fun a : M => θ a) y ε →
    ∀ u v : M, |X y u - X y v - (θ u - θ v)| ≤ 2 * ε

/-- **Which placements of phasor units determine the angles between them.** -/
theorem exists_angles_iff (hlimit : ∀ e, 0 ≤ limit e) (hε : 0 ≤ ε) (h : 4 * ε < π)
    (hG : G.Preconnected) (M : Set V) :
    (∃ X, Recovers G limit ε M X) ↔ (reach G limit ε M).Preconnected :=
  exists_recover_readAt_iff two_pi_pos hlimit hε (by linarith) hG M

/-- With one limit for all lines, only the number of lines between two units counts. -/
theorem hops_iff (hL : 0 ≤ L) (hG : G.Preconnected) {a b : M} :
    (reach G (fun _ => L) ε M).Adj a b ↔ a ≠ b ∧ G.dist (a : V) b * L + 2 * ε < π := by
  rw [reach_adj, stepDist_const hL (hG a b)]

/-- At most 30 degrees across any line and angles read within one degree: units are within reach of
each other when at most five lines apart. -/
theorem five_lines_iff (hG : G.Preconnected) {a b : M} :
    (reach G (fun _ => π / 6) (π / 180) M).Adj a b ↔ a ≠ b ∧ G.dist (a : V) b ≤ 5 := by
  rw [hops_iff (by positivity) hG]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hn
    have : (6 : ℝ) ≤ G.dist (a : V) b := by exact_mod_cast not_le.mp hn
    nlinarith [pi_pos]
  · have : (G.dist (a : V) b : ℝ) ≤ 5 := by exact_mod_cast h
    nlinarith [pi_pos]

/-- Under the same numbers, units at two buses six lines apart and nowhere else are not enough. -/
theorem not_exists_angles_of_six_lines (hG : G.Preconnected) {p q : V} (hpq : G.dist p q = 6) :
    ¬∃ X, Recovers G (fun _ => π / 6) (π / 180) {p, q} X := by
  rw [exists_angles_iff (fun _ => by positivity) (by positivity) (by linarith [pi_pos]) hG]
  intro hc
  have hne : p ≠ q := by
    rintro rfl
    simp at hpq
  let a : ({p, q} : Set V) := ⟨p, by simp⟩
  let b : ({p, q} : Set V) := ⟨q, by simp⟩
  have hab : a ≠ b := fun h => hne (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (hc a b).nonempty_neighborSet_left hab
  have h₁ := (five_lines_iff hG).mp hc
  obtain hp | hq := c.2
  · exact h₁.1 (Subtype.ext hp.symm)
  · have h₂ : G.dist p c ≤ 5 := h₁.2
    rw [hq, hpq] at h₂
    omega

/-- With a good placement, one computation gives the flow on every line between two units. -/
theorem exists_flows (hlimit : ∀ e, 0 ≤ limit e) (hε : 0 ≤ ε) (h : 4 * ε < π)
    (hG : G.Preconnected) (hM : (reach G limit ε M).Preconnected) :
    ∃ X : (M → AddCircle (2 * π)) → M → ℝ, ∀ θ y, StepsWithin G limit θ →
      ReadsWithin (2 * π) (fun a : M => θ a) y ε → ∀ (b : ℝ) (u v : M),
        |dcLineFlow b (X y u) (X y v) - dcLineFlow b (θ u) (θ v)| ≤ 2 * |b| * ε := by
  obtain ⟨X, hX⟩ := (exists_angles_iff hlimit hε h hG M).mpr hM
  refine ⟨X, fun θ y hθ hy b u v => ?_⟩
  have key := mul_le_mul_of_nonneg_left (hX θ y hθ hy u v) (abs_nonneg b)
  have h₁ : dcLineFlow b (X y u) (X y v) - dcLineFlow b (θ u) (θ v)
      = b * (X y u - X y v - (θ u - θ v)) := by
    unfold dcLineFlow
    ring
  rw [h₁, abs_mul]
  linarith

end EnergyLib.PhasorPlacement
