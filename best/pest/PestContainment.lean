-- SPDX-License-Identifier: 0BSD
import CancerLib.Resistance.Containment
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# How long a pest can be held at the damage threshold before resistance takes over

A field holds pests that a pesticide kills and a few resistant ones that it does not. All of them
share the same host plants, so growth is logistic: with `x` pests in total, each kind grows at the
rate `r (1 - x / C)`, where `C` is what the field can carry. Crops stand up to `K < C` pests without
loss worth treating. Spraying chooses the total, anywhere from the resistant pests alone up to `K`.

* `season_iff`: some spraying plan keeps the field at or below `K` for a season of `S` days exactly
  when `S ≤ log (K / R₀) / (r (1 - K / C))`, where `R₀` is the number of resistant pests at the
  start. Keeping the field at the threshold is such a plan (`heldAtThreshold`).
* `killAll_le`: if all susceptible pests are killed at once, the field stays at or below `K` for at
  most `log (K (C - R₀) / (R₀ (C - K))) / r` days.
* `heldBelow_time`: the same for plans that keep the field at a lower level `L` for as long as they
  can.
* `season_120`: room for 1000 pests, a threshold of 500, one resistant pest and a growth rate of a
  tenth per day. A season of 120 days works at the threshold. Killing all susceptible pests at once
  fails within 70 days.

The comparison is `CancerLib.Resistance`, a formal proof of a version of a theorem of Viossat and
Noble (2021) on tumours. That containment may also delay resistance in pests and weeds is discussed
by Muniz-Jr and coauthors, https://doi.org/10.1101/2023.06.16.545263.

This is a statement about a model with one field, no immigration, no cost of resistance and no
susceptible pest turning resistant. It is not a spraying recommendation.
-/

open Set Real CancerLib.Resistance

namespace AgriLib.PestContainment

variable {r C K L R₀ S : ℝ} {R N : ℝ → ℝ}

/-- Logistic growth rate per pest when the field holds `x` pests and can carry `C`. -/
noncomputable def logisticRate (r C x : ℝ) : ℝ := r * (1 - x / C)

theorem antitoneOn_logisticRate (hr : 0 ≤ r) (hC : 0 < C) (s : Set ℝ) :
    AntitoneOn (logisticRate r C) s := fun x _ y _ hxy ↦ by
  unfold logisticRate
  gcongr

theorem continuousOn_logisticRate (s : Set ℝ) : ContinuousOn (logisticRate r C) s := by
  unfold logisticRate
  fun_prop

theorem logisticRate_pos (hr : 0 < r) (hC : 0 < C) (hK : K < C) : 0 < logisticRate r C K :=
  mul_pos hr (sub_pos.2 ((div_lt_one hC).2 hK))

/-- Spraying just enough to keep the field at the threshold until only resistant pests are left. -/
theorem heldAtThreshold (hr : 0 < r) (h0 : 0 < R₀) (hR : R₀ ≤ K) (hK : K < C) :
    TreatedCourse (logisticRate r C) K R₀ (log (K / R₀) / (r * (1 - K / C)))
      (fun t ↦ R₀ * exp (r * (1 - K / C) * t)) fun _ ↦ K :=
  treatedCourse_hold h0 hR (logisticRate_pos hr (h0.trans_le (hR.trans hK.le)) hK)

/-- **How long a season can be.** Some spraying plan keeps the field at or below the threshold for
`S` days exactly when `S ≤ log (K / R₀) / (r (1 - K / C))`. -/
theorem season_iff (hr : 0 < r) (h0 : 0 < R₀) (hR : R₀ ≤ K) (hK : K < C) (hS : 0 ≤ S) :
    (∃ R N, TreatedCourse (logisticRate r C) K R₀ S R N) ↔
      S ≤ log (K / R₀) / (r * (1 - K / C)) := by
  have hC : 0 < C := h0.trans_le (hR.trans hK.le)
  exact exists_treatedCourse_iff (antitoneOn_logisticRate hr.le hC _) h0 hR
    (logisticRate_pos hr hC hK) hS

/-- The time in which resistant pests alone grow from `R₀` to `K`. -/
theorem holdTime_logistic (hr : 0 < r) (h0 : 0 < R₀) (hL : L ≤ R₀) (hR : R₀ ≤ K) (hK : K < C) :
    holdTime (logisticRate r C) L R₀ K = log (K * (C - R₀) / (R₀ * (C - K))) / r := by
  have hK0 : 0 < K := h0.trans_le hR
  have hC : 0 < C := hK0.trans hK
  have hlog : 0 ≤ log (K / R₀) := log_nonneg ((one_le_div h0).2 hR)
  have hexp : R₀ * exp (log (K / R₀)) = K := by
    rw [exp_log (div_pos hK0 h0)]
    field_simp
  have hroom : ∀ s ∈ uIcc 0 (log (K / R₀)), 0 < 1 - R₀ * exp s / C := by
    intro s hs
    rw [uIcc_of_le hlog] at hs
    rw [sub_pos, div_lt_one hC]
    calc R₀ * exp s ≤ R₀ * exp (log (K / R₀)) := by gcongr; exact hs.2
      _ < C := by rwa [hexp]
  have hd : ∀ s ∈ uIcc 0 (log (K / R₀)),
      HasDerivAt (fun s ↦ (s - log (1 - R₀ * exp s / C)) / r)
        (r * (1 - R₀ * exp s / C))⁻¹ s := by
    intro s hs
    have h1 := hroom s hs
    have h2 := ((((hasDerivAt_exp s).const_mul R₀).div_const C).const_sub 1).log h1.ne'
    refine (((hasDerivAt_id s).sub h2).div_const r).congr_deriv ?_
    have h3 := h1.ne'
    rw [mul_inv, div_eq_inv_mul]
    congr 1
    rw [eq_comm, inv_eq_iff_eq_inv, ← one_div, eq_div_iff]
    · rw [mul_sub, mul_one, mul_div_cancel₀ _ h3]
      ring
    · intro h4
      have h5 : 1 - -(R₀ * exp s / C) / (1 - R₀ * exp s / C) = (1 - R₀ * exp s / C)⁻¹ := by
        rw [eq_inv_iff_mul_eq_one₀ h3, sub_mul, div_mul_cancel₀ _ h3]
        ring
      rw [h5] at h4
      exact inv_ne_zero h3 h4
  have hint : holdTime (logisticRate r C) L R₀ K =
      ∫ s in (0 : ℝ)..log (K / R₀), (r * (1 - R₀ * exp s / C))⁻¹ := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hlog] at hs
    have h1 : L ≤ R₀ * exp s := hL.trans (le_mul_of_one_le_right h0.le (one_le_exp hs.1))
    simp only [logisticRate]
    rw [max_eq_right h1]
  have hcont : ContinuousOn (fun s ↦ (r * (1 - R₀ * exp s / C))⁻¹) (uIcc 0 (log (K / R₀))) :=
    ContinuousOn.inv₀ (by fun_prop) fun s hs ↦ (mul_pos hr (hroom s hs)).ne'
  rw [hint, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable, hexp,
    ← sub_div]
  congr 1
  have h1 : 0 < 1 - K / C := sub_pos.2 ((div_lt_one hC).2 hK)
  have h2 : 0 < 1 - R₀ / C := sub_pos.2 ((div_lt_one hC).2 (hR.trans_lt hK))
  rw [exp_zero, mul_one, zero_sub, sub_neg_eq_add, ← sub_eq_iff_eq_add.symm.mpr rfl,
    ← log_div (div_pos hK0 h0).ne' h1.ne', ← log_mul (by positivity) h2.ne']
  congr 1
  have h3 : C - K ≠ 0 := (sub_pos.2 hK).ne'
  field_simp

/-- **Killing all susceptible pests at once** leaves the field at or below the threshold for at most
`log (K (C - R₀) / (R₀ (C - K))) / r` days. -/
theorem killAll_le (hr : 0 < r) (hK : K < C) (c : TreatedCourse (logisticRate r C) K R₀ S R N)
    (hN : ∀ t ∈ Icc 0 S, N t = R t) : S ≤ log (K * (C - R₀) / (R₀ * (C - K))) / r := by
  have h00 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, c.nonneg⟩
  have h0 : 0 < R₀ := c.start ▸ c.pos 0 h00
  have hR : R₀ ≤ K := c.start ▸ (c.resistant_le 0 h00).trans (c.tolerable 0 h00)
  have hC : 0 < C := h0.trans_le (hR.trans hK.le)
  rw [← holdTime_logistic (L := R₀) hr h0 le_rfl hR hK]
  exact c.duration_le_holdTime (antitoneOn_logisticRate hr.le hC _) (continuousOn_logisticRate _)
    (logisticRate_pos hr hC hK) hR fun t ht ↦ (hN t ht).trans_le (le_max_right _ _)

/-- Keeping the field at a lower level `L` for as long as the resistant pests fit under it, and then
letting them grow alone: how long the field stays at or below the threshold. -/
theorem heldBelow_time (hr : 0 < r) (h0 : 0 < R₀) (hRL : R₀ ≤ L) (hL : L ≤ K) (hK : K < C) :
    IsLeast {T | ∃ R N, TreatedCourse (logisticRate r C) K R₀ T R N ∧
        (∀ t ∈ Icc 0 T, L ≤ N t) ∧ R T = K}
      (log (L / R₀) / (r * (1 - L / C)) + log (K * (C - L) / (L * (C - K))) / r) := by
  have hL0 : 0 < L := h0.trans_le hRL
  have hC : 0 < C := hL0.trans_le (hL.trans hK.le)
  have ha := antitoneOn_logisticRate (r := r) (C := C) hr.le hC (Ioc 0 K)
  have hc := continuousOn_logisticRate (r := r) (C := C) (Ioc 0 K)
  have hp := logisticRate_pos hr hC hK
  have h := isLeast_duration ha hc h0 (hRL.trans hL) hL hp
  rwa [holdTime_eq_add ha hc h0 hRL hL hp, holdTime_logistic hr hL0 le_rfl hL hK] at h

/-- **Worked example.** The field carries 1000 pests, the threshold is 500, one pest is resistant
and the growth rate is a tenth per day. Some plan protects a season of 120 days. No plan that kills
all susceptible pests at once lasts 70 days. -/
theorem season_120 :
    (∃ R N, TreatedCourse (logisticRate (1 / 10) 1000) 500 1 120 R N) ∧
      ∀ S R N, TreatedCourse (logisticRate (1 / 10) 1000) 500 1 S R N →
        (∀ t ∈ Icc 0 S, N t = R t) → S < 70 := by
  refine ⟨(season_iff (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num)).2 ?_,
    fun S R N c hN ↦ (killAll_le (by norm_num) (by norm_num) c hN).trans_lt ?_⟩
  · have h : (6 : ℝ) ≤ log 500 := by
      rw [le_log_iff_exp_le (by norm_num)]
      have h1 := exp_one_lt_d9
      calc exp 6 = exp 1 ^ 6 := by rw [← exp_nat_mul]; norm_num
        _ ≤ 2.72 ^ 6 := by gcongr; linarith
        _ ≤ 500 := by norm_num
    norm_num
    linarith
  · have h : log 999 < 7 := by
      rw [log_lt_iff_lt_exp (by norm_num)]
      have h1 := exp_one_gt_d9
      calc (999 : ℝ) < 2.7 ^ 7 := by norm_num
        _ < exp 1 ^ 7 := by gcongr; linarith
        _ = exp 7 := by rw [← exp_nat_mul]; norm_num
    norm_num
    linarith

end AgriLib.PestContainment
