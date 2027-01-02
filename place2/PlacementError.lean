-- SPDX-License-Identifier: 0BSD
module

public import PhasorPlacement
public import WaveLib.Sampling.NetworkError

/-!
# How wrong can an angle be when phasor units are too far apart?

`PhasorPlacement` says which placements of phasor units determine the angles between them from one
snapshot. This file gives the exact price of any other placement.

* `isLeast_pairError`: for every placement and every two units, the best error that any method can
  guarantee for the angle between them is `networkError` of `WaveLib.Sampling.NetworkError`.
* `isLeast_pairError_of_reach`: when steps within reach join the two units, it is the smaller of
  `2 * ε` and the total limit along the best route.
* `isLeast_pairError_of_near_pi`: when there are only two units and the total limit between them is
  within `2 * ε` of `π`, it is that total limit. Ignoring both reports does as well.
* `isLeast_pairError_five_lines`, `isLeast_pairError_six_lines`: at 30 degrees a line and angles
  read within one degree the error is 2 degrees at five lines and 180 degrees at six.
* `isLeast_pairError_relay`: one more unit within five lines of both brings it back to 2 degrees.

The limits are assumptions about the state of the grid. Nothing here is a statement about AC power
flow, a particular instrument, the time alignment of the reports or the safety of a grid.
-/

@[expose] public noncomputable section

open Real SimpleGraph WaveLib.Sampling

namespace EnergyLib.PhasorPlacement

variable {V : Type*} {G : SimpleGraph V} {limit : Sym2 V → ℝ} {ε C : ℝ} {M : Set V} {u v : M}

/-- From the reports of the units at `M`, `D` gives the angle from `v` to `u` within `C`, for every
state of the grid within its limits and every reading error up to `ε`. -/
def RecoversPair (G : SimpleGraph V) (limit : Sym2 V → ℝ) (ε : ℝ) (M : Set V) (u v : M)
    (D : (M → AddCircle (2 * π)) → ℝ) (C : ℝ) : Prop :=
  ∀ θ y, StepsWithin G limit θ → ReadsWithin (2 * π) (fun a : M => θ a) y ε →
    |D y - (θ u - θ v)| ≤ C

theorem distOn_nonneg (hlimit : ∀ e, 0 ≤ limit e) : ∀ e, 0 ≤ distOn G limit M e :=
  Sym2.ind fun a b => stepDist_nonneg hlimit (a : V) b

/-- Only the total limits between the units count, whatever lies between them. -/
theorem recoversPair_iff (hlimit : ∀ e, 0 ≤ limit e) (hG : G.Preconnected)
    {D : (M → AddCircle (2 * π)) → ℝ} : RecoversPair G limit ε M u v D C ↔
      RecoversDifference ⊤ (distOn G limit M) (2 * π) ε u v D C := by
  refine ⟨fun H x y hx hy => ?_, fun H θ y hθ hy =>
    H (fun a => θ a) y (fun a b _ => hθ.abs_sub_le (hG a b)) hy⟩
  obtain ⟨z, hz, hzx⟩ := exists_extension (x := x) hlimit hG fun a b => by
    by_cases hab : a = b
    · subst hab
      simpa using stepDist_nonneg hlimit (a : V) a
    · exact hx a b hab
  obtain rfl : (fun a : M => z a) = x := funext hzx
  exact H z y hz hy

/-- **The exact error of a placement.** The best error that any method can guarantee for the angle
between two units, from one snapshot of all of them. -/
theorem isLeast_pairError (hlimit : ∀ e, 0 ≤ limit e) (hε : 0 ≤ ε) (hG : G.Preconnected)
    (u v : M) : IsLeast {C | ∃ D, RecoversPair G limit ε M u v D C}
      (networkError ⊤ (distOn G limit M) (2 * π) ε u v) := by
  simp only [recoversPair_iff hlimit hG]
  exact isLeast_networkError two_pi_pos (distOn_nonneg hlimit) hε (preconnected_top u v)

/-- A detour over other units is never shorter than the best route through the grid. -/
theorem stepDist_distOn (hlimit : ∀ e, 0 ≤ limit e) (hG : G.Preconnected) (u v : M) :
    stepDist ⊤ (distOn G limit M) u v = stepDist G limit u v := by
  refine le_antisymm ?_ ?_
  · by_cases h : u = v
    · rw [h, stepDist_self (distOn_nonneg hlimit), stepDist_self hlimit]
    · refine (stepDist_le (distOn_nonneg hlimit) ((top_adj u v).mpr h).toWalk).trans_eq ?_
      simp [distOn]
  · have h := StepsWithin.abs_sub_le (G := ⊤) (s := distOn G limit M)
      (x := fun a : M => stepDist G limit a v)
      (fun a b _ => (stepsWithin_stepDist hlimit (v : V)).abs_sub_le (hG a b))
      (preconnected_top u v)
    rw [stepDist_self hlimit, sub_zero] at h
    exact (le_abs_self _).trans h

/-- Units joined by steps within reach: the angle is known within `2 * ε`. -/
theorem isLeast_pairError_of_reach (hlimit : ∀ e, 0 ≤ limit e) (hε : 0 ≤ ε) (hG : G.Preconnected)
    (h : (reach G limit ε M).Reachable u v) :
    IsLeast {C | ∃ D, RecoversPair G limit ε M u v D C} (min (2 * ε) (stepDist G limit u v)) := by
  have h₁ := isLeast_pairError hlimit hε hG u v
  rwa [networkError_eq_min two_pi_pos (distOn_nonneg hlimit) hε h, stepDist_distOn hlimit hG] at h₁

/-- **Two units just out of reach tell nothing.** If the total limit between them is within `2 * ε`
of half a turn, no method guarantees more than that limit does by itself. -/
theorem isLeast_pairError_of_near_pi (hlimit : ∀ e, 0 ≤ limit e) (hG : G.Preconnected) {p q : V}
    (hpq : p ≠ q) (h : |stepDist G limit p q - π| ≤ 2 * ε) :
    IsLeast {C | ∃ D, RecoversPair G limit ε {p, q} ⟨p, by simp⟩ ⟨q, by simp⟩ D C}
      (stepDist G limit p q) := by
  refine ⟨⟨fun _ => 0, fun θ y hθ _ => ?_⟩, ?_⟩
  · simpa [abs_sub_comm] using hθ.abs_sub_le (hG p q)
  rintro C ⟨D, hD⟩
  classical
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = stepDist G limit p q / π := ⟨_, rfl⟩
  have hσ₀ : 0 ≤ σ := hσ ▸ div_nonneg (stepDist_nonneg hlimit p q) pi_pos.le
  have hσπ : π * σ = stepDist G limit p q := by rw [hσ]; field_simp
  have hnear : |σ - 1| ≤ 2 * (2 * ε / (2 * π)) := by
    have h₁ : σ - 1 = (stepDist G limit p q - π) / π := by rw [hσ]; field_simp
    rw [h₁, abs_div, abs_of_pos pi_pos, div_le_iff₀ pi_pos]
    exact h.trans_eq (by field_simp)
  have h₁ := abs_le.mp hnear
  have key := ((recoversPair_iff hlimit hG).mp hD).mul_sub_le two_pi_pos
    (d := fun b : ({p, q} : Set V) => if (b : V) = p then (1 + σ) / 2 else (1 - σ) / 2)
    (fun b c hbc => ?_) fun b => ?_
  · simp only [ite_true, hpq.symm, ite_false] at key
    linarith
  · have h₂ : 2 * stepDist G limit p q / (2 * π) = σ := by rw [hσ]; field_simp
    have h₃ : 2 * stepDist G limit q p / (2 * π) = σ := by rw [stepDist_comm, h₂]
    have h₄ : |(1 + σ) / 2 - (1 - σ) / 2| ≤ σ := by
      rw [show (1 + σ) / 2 - (1 - σ) / 2 = σ by ring, abs_of_nonneg hσ₀]
    obtain ⟨b, rfl | rfl⟩ := b <;> obtain ⟨c, rfl | rfl⟩ := c
    · exact absurd rfl hbc.ne
    · change |(if _ then _ else _) - (if _ then _ else _)| ≤ 2 * stepDist G limit _ _ / (2 * π)
      simp only [hpq.symm, ite_true, ite_false, h₂]
      exact h₄
    · change |(if _ then _ else _) - (if _ then _ else _)| ≤ 2 * stepDist G limit _ _ / (2 * π)
      simp only [hpq.symm, ite_true, ite_false, h₃]
      exact (abs_sub_comm _ _).trans_le h₄
    · exact absurd rfl hbc.ne
  · obtain ⟨b, rfl | rfl⟩ := b
    · exact ⟨1, by simp only [ite_true]; push_cast; exact abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · exact ⟨0, by
        simp only [hpq.symm, ite_false]; push_cast; exact abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-! ### At 30 degrees a line and angles read within one degree -/

/-- Units joined by steps of at most five lines: the error is exactly 2 degrees. -/
theorem isLeast_pairError_of_steps (hG : G.Preconnected) (huv : u ≠ v)
    (h : (reach G (fun _ => π / 6) (π / 180) M).Reachable u v) :
    IsLeast {C | ∃ D, RecoversPair G (fun _ => π / 6) (π / 180) M u v D C} (π / 90) := by
  have h₁ := isLeast_pairError_of_reach (fun _ => by positivity) (by positivity) hG h
  have h₂ : (1 : ℝ) ≤ G.dist (u : V) v := by
    exact_mod_cast (hG u v).pos_dist_of_ne fun h => huv (Subtype.ext h)
  rw [stepDist_const (by positivity) (hG u v), min_eq_left (by nlinarith [pi_pos])] at h₁
  convert h₁ using 1
  ring

/-- Two units five lines apart: the error is exactly 2 degrees. -/
theorem isLeast_pairError_five_lines (hG : G.Preconnected) {p q : V} (hpq : G.dist p q = 5) :
    IsLeast {C | ∃ D, RecoversPair G (fun _ => π / 6) (π / 180) {p, q} ⟨p, by simp⟩ ⟨q, by simp⟩
      D C} (π / 90) := by
  have hne : p ≠ q := by rintro rfl; simp at hpq
  have h : (⟨p, by simp⟩ : ({p, q} : Set V)) ≠ ⟨q, by simp⟩ := fun h => hne (congrArg Subtype.val h)
  exact isLeast_pairError_of_steps hG h ((five_lines_iff hG).mpr ⟨h, hpq.le⟩).reachable

/-- **One more line.** Two units six lines apart: the error is exactly 180 degrees, as large as
with no units at all. -/
theorem isLeast_pairError_six_lines (hG : G.Preconnected) {p q : V} (hpq : G.dist p q = 6) :
    IsLeast {C | ∃ D, RecoversPair G (fun _ => π / 6) (π / 180) {p, q} ⟨p, by simp⟩ ⟨q, by simp⟩
      D C} π := by
  have hne : p ≠ q := by rintro rfl; simp at hpq
  have h : stepDist G (fun _ => π / 6) p q = π := by
    rw [stepDist_const (by positivity) (hG p q), hpq]
    push_cast
    ring
  have h₁ := isLeast_pairError_of_near_pi (limit := fun _ => π / 6) (ε := π / 180)
    (fun _ => by positivity) hG hne (by rw [h, sub_self, abs_zero]; positivity)
  rwa [h] at h₁

/-- **One more unit.** A unit within five lines of both brings the error back to 2 degrees, however
far apart the two are. -/
theorem isLeast_pairError_relay (hG : G.Preconnected) (huv : u ≠ v) {m : M}
    (hu : G.dist (u : V) m ≤ 5) (hv : G.dist (m : V) v ≤ 5) :
    IsLeast {C | ∃ D, RecoversPair G (fun _ => π / 6) (π / 180) M u v D C} (π / 90) := by
  have step : ∀ a b : M, G.dist (a : V) b ≤ 5 →
      (reach G (fun _ => π / 6) (π / 180) M).Reachable a b := fun a b hab => by
    by_cases h : a = b
    · rw [h]
    · exact ((five_lines_iff hG).mpr ⟨h, hab⟩).reachable
  exact isLeast_pairError_of_steps hG huv ((step u m hu).trans (step m v hv))

end EnergyLib.PhasorPlacement
