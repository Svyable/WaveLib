-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Foundations.Transmission
public import WaveLib.Sampling.Unwrap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Line flow from two wrapped bus angles

A phasor unit at each end of a line reports the bus voltage angle modulo `2 * π`, with error at most
`ε` radians. Between reports each angle moves by at most `S` radians. In the linearized lossless
proxy `dcLineFlow b` the transfer is `b` times the angle difference, so following its change means
counting whole turns correctly at both ends.

* `exists_bounded_flowError_iff`: some decoder of the two records follows the change in flow with
  bounded error for ever if and only if `2 * S + 4 * ε < 2 * π`.
* `isLeast_flowError`: below that limit the best worst-case error at report `n` is exactly
  `2 * |b| * min (2 * ε) (n * S)`.
* `exists_bounded_flowError_of_difference_iff`: a decoder that is only given the difference of the
  two raw readings has half the limit, `4 * S + 8 * ε < 2 * π`.

So each angle should be unwrapped before the two are subtracted. This is for ends whose movement is
bounded separately. If the two angles are known to move together, their difference may move far less
than `2 * S`, and subtracting first can then be the better choice.

The turn counting is `WaveLib.Sampling.Unwrap`. Nothing here is a statement about AC power flow,
a particular instrument or the safety of a grid.
-/

@[expose] public noncomputable section

open Real WaveLib.Sampling EnergyLib.Foundations.Transmission

namespace EnergyLib.PhasorAngle

/-- A voltage angle as a phasor unit reports it, in radians modulo one turn. -/
abbrev Phase := AddCircle (2 * π)

local instance fact_two_pi_pos : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

variable {b S ε C Δ R : ℝ} {n : ℕ}

/-- From the records `y` and `z` of the two ends, `D` gives the change in line flow between reports
`0` and `n` with error at most `C`, for all angles of step at most `S` read within `ε`. -/
def TracksFlowWithin (b S ε : ℝ) (n : ℕ) (D : (ℕ → Phase) → (ℕ → Phase) → ℝ) (C : ℝ) : Prop :=
  ∀ θ φ y z, SlewWithin θ S → SlewWithin φ S → ReadsWithin (2 * π) θ y ε →
    ReadsWithin (2 * π) φ z ε →
      |D y z - (dcLineFlow b (θ n) (φ n) - dcLineFlow b (θ 0) (φ 0))| ≤ C

/-- Unwrap each end, then subtract. -/
theorem tracksFlowWithin_unwrap (h : 2 * S + 4 * ε < 2 * π) (n : ℕ) :
    TracksFlowWithin b S ε n (fun y z => dcLineFlow b (unwrap y n) (unwrap z n))
      (2 * |b| * (2 * ε)) := by
  intro θ φ y z hθ hφ hy hz
  have h₁ := abs_le.mp (abs_unwrap_sub_le h hθ fun k (_ : k ≤ n) => hy k)
  have h₂ := abs_le.mp (abs_unwrap_sub_le h hφ fun k (_ : k ≤ n) => hz k)
  have h₃ : dcLineFlow b (unwrap y n) (unwrap z n)
        - (dcLineFlow b (θ n) (φ n) - dcLineFlow b (θ 0) (φ 0))
      = b * (unwrap y n - (θ n - θ 0) - (unwrap z n - (φ n - φ 0))) := by
    unfold dcLineFlow
    ring
  have h₄ : |unwrap y n - (θ n - θ 0) - (unwrap z n - (φ n - φ 0))| ≤ 4 * ε :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  change |dcLineFlow b (unwrap y n) (unwrap z n)
    - (dcLineFlow b (θ n) (φ n) - dcLineFlow b (θ 0) (φ 0))| ≤ _
  rw [h₃, abs_mul]
  linarith [mul_le_mul_of_nonneg_left h₄ (abs_nonneg b)]

/-- Let the two ends swing in opposition. A decoder for the line then recovers a single angle. -/
theorem TracksFlowWithin.opposed (hb : b ≠ 0) {D : (ℕ → Phase) → (ℕ → Phase) → ℝ}
    (h : TracksFlowWithin b S ε n D C) :
    RecoversWithin (2 * π) S ε n (fun y => D y (-y) / (2 * b)) (C / (2 * |b|)) := by
  intro x y hx hy
  have hx' : SlewWithin (fun k => -x k) S := fun k => by
    have h₁ : |x (k + 1) - x k| ≤ S := hx k
    change |-x (k + 1) - -x k| ≤ S
    rwa [neg_sub_neg, abs_sub_comm]
  have hy' : ReadsWithin (2 * π) (fun k => -x k) (-y) ε := fun k => by
    rw [Pi.neg_apply, AddCircle.coe_neg, neg_sub_neg, norm_sub_rev]
    exact hy k
  have key := h x _ y _ hx hx' hy hy'
  have h₂ : D y (-y) / (2 * b) - (x n - x 0)
      = (D y (-y) - (dcLineFlow b (x n) (-x n) - dcLineFlow b (x 0) (-x 0))) / (2 * b) := by
    unfold dcLineFlow
    field_simp
    ring
  change |D y (-y) / (2 * b) - (x n - x 0)| ≤ _
  rw [h₂, abs_div, abs_mul, abs_two]
  exact div_le_div_of_nonneg_right key (by positivity)

/-- With or without the limit, no decoder of the two records has a smaller worst-case error. -/
theorem min_le_flowError (hb : b ≠ 0) (hS : 0 ≤ S) (hε : 0 ≤ ε)
    {D : (ℕ → Phase) → (ℕ → Phase) → ℝ} (h : TracksFlowWithin b S ε n D C) :
    2 * |b| * min (2 * ε) (n * S) ≤ C := by
  have hb' : 0 < 2 * |b| := by positivity
  have := (le_div_iff₀ hb').mp (min_le_error hS hε (h.opposed hb))
  rwa [mul_comm]

/-- The best worst-case error in the change of line flow at report `n`. -/
theorem isLeast_flowError (hb : b ≠ 0) (hS : 0 ≤ S) (hε : 0 ≤ ε) (h : 2 * S + 4 * ε < 2 * π)
    (n : ℕ) :
    IsLeast {C | ∃ D, TracksFlowWithin b S ε n D C} (2 * |b| * min (2 * ε) (n * S)) := by
  refine ⟨?_, fun C ⟨D, hD⟩ => min_le_flowError hb hS hε hD⟩
  rcases min_choice (2 * ε) (n * S) with hm | hm <;> rw [hm]
  · exact ⟨_, tracksFlowWithin_unwrap h n⟩
  · refine ⟨fun _ _ => 0, fun θ φ _ _ hθ hφ _ _ => ?_⟩
    have h₁ : |θ n - θ 0| ≤ n * S := by simpa [abs_sub_comm] using abs_sub_steps hθ 0 n
    have h₂ : |φ n - φ 0| ≤ n * S := by simpa [abs_sub_comm] using abs_sub_steps hφ 0 n
    have h₃ : 0 - (dcLineFlow b (θ n) (φ n) - dcLineFlow b (θ 0) (φ 0))
        = b * (φ n - φ 0 - (θ n - θ 0)) := by
      unfold dcLineFlow
      ring
    have h₄ : |φ n - φ 0 - (θ n - θ 0)| ≤ 2 * (n * S) := by
      have h₅ := abs_le.mp h₁
      have h₆ := abs_le.mp h₂
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    change |0 - (dcLineFlow b (θ n) (φ n) - dcLineFlow b (θ 0) (φ 0))| ≤ _
    rw [h₃, abs_mul]
    linarith [mul_le_mul_of_nonneg_left h₄ (abs_nonneg b)]

/-- **When line flow can be followed for ever from two wrapped angles.** -/
theorem exists_bounded_flowError_iff (hb : b ≠ 0) (hS : 0 < S) (hε : 0 ≤ ε) :
    (∃ C, ∀ n, ∃ D, TracksFlowWithin b S ε n D C) ↔ 2 * S + 4 * ε < 2 * π :=
  ⟨fun ⟨C, hC⟩ => (exists_bounded_error_iff hS hε).mp
      ⟨C / (2 * |b|), fun n => (hC n).elim fun _ hD => ⟨_, hD.opposed hb⟩⟩,
    fun h => ⟨_, fun n => ⟨_, tracksFlowWithin_unwrap h n⟩⟩⟩

/-! ### Subtracting the raw readings first -/

/-- A decoder that only sees the difference of the readings has to unwrap a signal that moves twice
as fast and is read with twice the error, and every such signal can occur. -/
theorem TracksFlowWithin.of_difference (hb : b ≠ 0) {G : (ℕ → Phase) → ℝ}
    (h : TracksFlowWithin b S ε n (fun y z => G (y - z)) C) :
    RecoversWithin (2 * π) (2 * S) (2 * ε) n (fun y => G y / b) (C / |b|) := by
  intro x y hx hy
  let e : ℕ → ℝ := fun k => nearest (y k - (x k : Phase))
  have he : ∀ k, |e k| ≤ 2 * ε := fun k => (abs_nearest _).trans_le (hy k)
  have hs : ∀ k, |x (k + 1) - x k| ≤ 2 * S := hx
  have hθ : SlewWithin (fun k => x k / 2) S := fun k => by
    have := abs_le.mp (hs k)
    change |x (k + 1) / 2 - x k / 2| ≤ S
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hφ : SlewWithin (fun k => -(x k / 2)) S := fun k => by
    have := abs_le.mp (hs k)
    change |-(x (k + 1) / 2) - -(x k / 2)| ≤ S
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let u : ℕ → Phase := fun k => ((x k / 2 + e k / 2 : ℝ) : Phase)
  let v : ℕ → Phase := fun k => ((-(x k / 2) - e k / 2 : ℝ) : Phase)
  have hu : ReadsWithin (2 * π) (fun k => x k / 2) u ε := fun k => by
    have := abs_le.mp (he k)
    refine (norm_coe_sub_coe_le _ _).trans ?_
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hv : ReadsWithin (2 * π) (fun k => -(x k / 2)) v ε := fun k => by
    have := abs_le.mp (he k)
    refine (norm_coe_sub_coe_le _ _).trans ?_
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have huv : u - v = y := by
    funext k
    change ((x k / 2 + e k / 2 : ℝ) : Phase) - ((-(x k / 2) - e k / 2 : ℝ) : Phase) = y k
    rw [← AddCircle.coe_sub, show x k / 2 + e k / 2 - (-(x k / 2) - e k / 2) = x k + e k by ring,
      AddCircle.coe_add, coe_nearest, add_sub_cancel]
  have key : |G (u - v) - (dcLineFlow b (x n / 2) (-(x n / 2))
      - dcLineFlow b (x 0 / 2) (-(x 0 / 2)))| ≤ C := h _ _ u v hθ hφ hu hv
  have h₁ : G y / b - (x n - x 0)
      = (G y - (dcLineFlow b (x n / 2) (-(x n / 2)) - dcLineFlow b (x 0 / 2) (-(x 0 / 2)))) / b := by
    unfold dcLineFlow
    field_simp
    ring
  rw [huv] at key
  change |G y / b - (x n - x 0)| ≤ _
  rw [h₁, abs_div]
  exact div_le_div_of_nonneg_right key (abs_nonneg b)

theorem tracksFlowWithin_unwrap_difference (h : 4 * S + 8 * ε < 2 * π) (n : ℕ) :
    TracksFlowWithin b S ε n (fun y z => dcLineFlow b (unwrap (y - z) n) 0)
      (|b| * (4 * ε)) := by
  intro θ φ y z hθ hφ hy hz
  have hx : SlewWithin (fun k => θ k - φ k) (2 * S) := fun k => by
    have h₁ : |θ (k + 1) - θ k| ≤ S := hθ k
    have h₂ : |φ (k + 1) - φ k| ≤ S := hφ k
    have h₃ := abs_le.mp h₁
    have h₄ := abs_le.mp h₂
    change |θ (k + 1) - φ (k + 1) - (θ k - φ k)| ≤ 2 * S
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hr : ∀ k ≤ n, ‖(y - z) k - ((θ k - φ k : ℝ) : Phase)‖ ≤ 2 * ε := fun k _ => by
    rw [Pi.sub_apply, AddCircle.coe_sub, sub_sub_sub_comm]
    linarith [norm_sub_le (y k - (θ k : Phase)) (z k - (φ k : Phase)), hy k, hz k]
  have key := abs_unwrap_sub_le (by linarith : 2 * (2 * S) + 4 * (2 * ε) < 2 * π) hx hr
  have h₅ : dcLineFlow b (unwrap (y - z) n) 0
        - (dcLineFlow b (θ n) (φ n) - dcLineFlow b (θ 0) (φ 0))
      = b * (unwrap (y - z) n - (θ n - φ n - (θ 0 - φ 0))) := by
    unfold dcLineFlow
    ring
  change |dcLineFlow b (unwrap (y - z) n) 0
    - (dcLineFlow b (θ n) (φ n) - dcLineFlow b (θ 0) (φ 0))| ≤ _
  rw [h₅, abs_mul]
  linarith [mul_le_mul_of_nonneg_left key (abs_nonneg b)]

/-- **Subtracting first halves the limit**, for every decoder of the difference. -/
theorem exists_bounded_flowError_of_difference_iff (hb : b ≠ 0) (hS : 0 < S) (hε : 0 ≤ ε) :
    (∃ C, ∀ n, ∃ G : (ℕ → Phase) → ℝ, TracksFlowWithin b S ε n (fun y z => G (y - z)) C) ↔
      4 * S + 8 * ε < 2 * π := by
  constructor
  · rintro ⟨C, hC⟩
    have := (exists_bounded_error_iff (by linarith : 0 < 2 * S) (by linarith : 0 ≤ 2 * ε)).mp
      ⟨C / |b|, fun n => (hC n).elim fun _ hG => ⟨_, hG.of_difference hb⟩⟩
    linarith
  · exact fun h => ⟨_, fun n =>
      ⟨fun w => dcLineFlow b (unwrap w n) 0, tracksFlowWithin_unwrap_difference h n⟩⟩

/-! ### In hertz and reports per second -/

/-- Largest angle step between reports, in radians, when the bus frequency is within `Δ` Hz of
nominal and there are `R` reports per second. -/
def angleStep (Δ R : ℝ) : ℝ :=
  2 * π * (Δ / R)

theorem separate_limit_iff :
    2 * angleStep Δ R + 4 * ε < 2 * π ↔ Δ / R + ε / π < 1 / 2 := by
  have h : 2 * angleStep Δ R + 4 * ε = 4 * π * (Δ / R + ε / π) := by
    unfold angleStep
    rw [mul_add, mul_assoc 4 π (ε / π), mul_div_cancel₀ _ pi_ne_zero]
    ring
  rw [h]
  constructor <;> intro h' <;> nlinarith [pi_pos]

theorem difference_limit_iff :
    4 * angleStep Δ R + 8 * ε < 2 * π ↔ Δ / R + ε / π < 1 / 4 := by
  have h : 4 * angleStep Δ R + 8 * ε = 8 * π * (Δ / R + ε / π) := by
    unfold angleStep
    rw [mul_add, mul_assoc 8 π (ε / π), mul_div_cancel₀ _ pi_ne_zero]
    ring
  rw [h]
  constructor <;> intro h' <;> nlinarith [pi_pos]

/-- One report per second, bus frequency within 0.3 Hz of nominal, angles read within 1.8 degrees.
Unwrapping each end follows the flow for ever. Nothing computed from the raw difference can. -/
theorem one_report_per_second (hb : b ≠ 0) :
    (∃ C, ∀ n, ∃ D, TracksFlowWithin b (angleStep (3 / 10) 1) (π / 100) n D C) ∧
      ¬ ∃ C, ∀ n, ∃ G : (ℕ → Phase) → ℝ,
        TracksFlowWithin b (angleStep (3 / 10) 1) (π / 100) n (fun y z => G (y - z)) C := by
  have hS : 0 < angleStep (3 / 10) 1 := mul_pos two_pi_pos (by norm_num)
  have hε : 0 ≤ π / 100 := by positivity
  have h : π / 100 / π = 1 / 100 := by
    rw [div_right_comm, div_self pi_ne_zero]
  rw [exists_bounded_flowError_iff hb hS hε, exists_bounded_flowError_of_difference_iff hb hS hε,
    separate_limit_iff, difference_limit_iff, h]
  norm_num

/-- Without the line (`b = 0`) there is nothing to follow, so `b ≠ 0` is needed above. -/
theorem tracksFlowWithin_zero_susceptance (S ε : ℝ) (n : ℕ) :
    TracksFlowWithin 0 S ε n (fun _ _ => 0) 0 := by
  intro θ φ _ _ _ _ _ _
  simp [dcLineFlow]

end EnergyLib.PhasorAngle
