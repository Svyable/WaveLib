-- SPDX-License-Identifier: 0BSD
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Smooth histories and sharp future uncertainty

Ordinary smoothness (C∞, not analyticity) does not determine a future from
an entire past or even its complete derivative jet. A global first-derivative
bound L supplies a quantitative replacement: at a positive horizon h, the
zero-history uniform minimax error is exactly L*h, as a supremal error.

The classical flat transition is Mathlib's `Real.smoothTransition`
(Sébastien Gouëzel, Yury Kudryashov). Its scaled velocity is integrated, so
the transition finishes after an arbitrarily short positive interval.
The construction is elementary; no novelty or PDE/GR extension is claimed.
Motivated by OpenAI math family 390's smooth continuation phenomenon
(<https://github.com/openai/math/blob/main/history.md>).

The model uses a signed scalar sensor/signal deviation about a known zero
baseline. It is not a stochastic or empirical forecast.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff Interval

namespace WaveLib.SmoothHorizon

/-- The entire observed history is zero, including the boundary. -/
def PastZero (f : ℝ → ℝ) : Prop := ∀ t ≤ 0, f t = 0

/-- Smooth (not analytic) continuations with a globally bounded derivative. -/
def Admissible (L : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ PastZero f ∧ ∀ t, |deriv f t| ≤ L

/-- Every derivative at the observation boundary agrees with the zero history. -/
theorem pastZero_jet {f : ℝ → ℝ} (hs : ContDiff ℝ ∞ f) (hf : PastZero f) (n : ℕ) :
    iteratedDeriv n f 0 = 0 := by
  have hcont : Continuous (iteratedDeriv n f) := by
    rw [iteratedDeriv_eq_iterate]
    exact (ContDiff.iterate_deriv n hs).continuous
  have hclosed : IsClosed {t : ℝ | iteratedDeriv n f t = 0} :=
    isClosed_eq hcont continuous_const
  have hsub : Iio (0 : ℝ) ⊆ {t : ℝ | iteratedDeriv n f t = 0} := by
    intro t ht
    have heq : f =ᶠ[𝓝 t] (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds ht] with x hx
      exact hf x hx.le
    change iteratedDeriv n f t = 0
    rw [heq.iteratedDeriv_eq n, iteratedDeriv_const]
    simp
  have hmem : (0 : ℝ) ∈ closure (Iio 0) := by
    rw [closure_Iio]
    exact le_rfl
  exact closure_minimal hsub hclosed hmem

/-- The only finite-horizon upper estimate uses the native mean-value theorem. -/
theorem admissible_secant_bound {L s t : ℝ} {f : ℝ → ℝ}
    (hst : s ≤ t) (hf : Admissible L f) : |f t - f s| ≤ L*(t-s) := by
  rcases eq_or_lt_of_le hst with e | hlt
  · subst t
    simp
  · obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope f hlt hf.1.continuous.continuousOn
      (hf.1.differentiable (by simp)).differentiableOn
    have h := hf.2.2 c
    rw [hc, abs_div, abs_of_pos (sub_pos.mpr hlt)] at h
    exact (div_le_iff₀ (sub_pos.mpr hlt)).mp h

/-- The zero-history forecast has error at most L*h at positive horizon h. -/
theorem admissible_future_bound {L h : ℝ} (hh : 0 < h) {f : ℝ → ℝ}
    (hf : Admissible L f) : |f h| ≤ L*h := by
  have hb := admissible_secant_bound hh.le hf
  simpa [hf.2.1 0 le_rfl] using hb

/-- Classical smooth velocity, zero on the past and saturated after δ>0. -/
def rate (L δ : ℝ) (t : ℝ) : ℝ := L * Real.smoothTransition (t/δ)

theorem rate_smooth (L δ : ℝ) : ContDiff ℝ ∞ (rate L δ) := by
  unfold rate
  exact contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_id.div_const δ))

theorem rate_bounds {L δ : ℝ} (hL : 0 ≤ L) (t : ℝ) :
    0 ≤ rate L δ t ∧ rate L δ t ≤ L := by
  unfold rate
  exact ⟨mul_nonneg hL (Real.smoothTransition.nonneg _),
    by simpa using mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one (t/δ)) hL⟩

/-- Integrate the smooth velocity to obtain a smooth, zero-history deviation. -/
def rise (L δ : ℝ) (t : ℝ) : ℝ := ∫ u in 0..t, rate L δ u

theorem rise_hasDerivAt (L δ t : ℝ) : HasDerivAt (rise L δ) (rate L δ t) t := by
  have hc := (rate_smooth L δ).continuous
  unfold rise
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem rise_smooth (L δ : ℝ) : ContDiff ℝ ∞ (rise L δ) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun t ↦ (rise_hasDerivAt L δ t).differentiableAt, ?_⟩
  have he : deriv (rise L δ) = rate L δ := funext fun t ↦ (rise_hasDerivAt L δ t).deriv
  rw [he]
  exact rate_smooth L δ

theorem rise_pastZero (L : ℝ) {δ : ℝ} (hδ : 0 < δ) : PastZero (rise L δ) := by
  intro t ht
  unfold rise
  have hz : EqOn (rate L δ) (fun _ ↦ 0) (uIcc 0 t) := by
    intro u hu
    rw [uIcc_of_ge ht] at hu
    change L * Real.smoothTransition (u/δ) = 0
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg hu.2 hδ.le), mul_zero]
  rw [intervalIntegral.integral_congr hz]
  simp

/-- The rise is globally admissible, not merely smooth on the future interval. -/
theorem rise_admissible {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ) :
    Admissible L (rise L δ) := by
  refine ⟨rise_smooth L δ, rise_pastZero L hδ, fun t ↦ ?_⟩
  rw [(rise_hasDerivAt L δ t).deriv, abs_of_nonneg (rate_bounds hL t).1]
  exact (rate_bounds hL t).2

theorem admissible_neg {L : ℝ} {f : ℝ → ℝ} (hf : Admissible L f) :
    Admissible L (fun t ↦ -f t) := by
  refine ⟨hf.1.neg, ?_, fun t ↦ ?_⟩
  · intro t ht
    change -f t = 0
    rw [hf.2.1 t ht, neg_zero]
  · have h := ((hf.1.differentiable (by simp)) t).hasDerivAt.neg.deriv
    change |deriv (-f) t| ≤ L
    rw [h, abs_neg]
    exact hf.2.2 t

/-- The transition loses at most δ units of future horizon relative to a
constant full-rate deviation. No limiting integral theorem is needed. -/
theorem rise_endpoint {L δ h : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ) (hdh : δ ≤ h) :
    L*(h-δ) ≤ rise L δ h := by
  have hc := (rate_smooth L δ).continuous
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 δ) (hc.intervalIntegrable δ h)
  have hnon : 0 ≤ ∫ u in 0..δ, rate L δ u :=
    intervalIntegral.integral_nonneg_of_forall hδ.le (fun u ↦ (rate_bounds hL u).1)
  have hs : EqOn (rate L δ) (fun _ ↦ L) (uIcc δ h) := by
    intro u hu
    rw [uIcc_of_le hdh] at hu
    change L * Real.smoothTransition (u/δ) = L
    rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ hδ).mpr (by simpa using hu.1)),
      mul_one]
  have he : (∫ u in δ..h, rate L δ u) = L*(h-δ) := by
    rw [intervalIntegral.integral_congr hs, intervalIntegral.integral_const]
    simp [smul_eq_mul, mul_comm]
  unfold rise
  linarith

/-- Arbitrarily close to the sharp two-sided horizon diameter, while both
functions agree on the entire history and all its boundary derivatives. -/
theorem admissible_pair_near {L h e : ℝ} (hL : 0 < L) (hh : 0 < h) (he : 0 < e) :
    ∃ f g : ℝ → ℝ, Admissible L f ∧ Admissible L g ∧ 2*L*h-e < f h-g h := by
  let δ := min (h/2) (e/(4*L))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδh : δ ≤ h := (min_le_left _ _).trans (by linarith)
  have hδε : δ ≤ e/(4*L) := min_le_right _ _
  have hprod := (le_div_iff₀ (show 0 < 4*L by positivity)).mp hδε
  have hf := rise_admissible hL.le hδ
  refine ⟨rise L δ, fun t ↦ -rise L δ t, hf, admissible_neg hf, ?_⟩
  have hend := rise_endpoint hL.le hδ hδh
  dsimp
  nlinarith only [hend, hprod, he]

/-- Exact minimax radius among all scalar estimates made from the zero
history. The closed upper radius is achieved by predicting zero;
the lower estimate is a supremum over smooth continuations. -/
theorem minimax_isLeast {L h : ℝ} (hL : 0 < L) (hh : 0 < h) :
    IsLeast {r : ℝ | ∃ z : ℝ, ∀ f : ℝ → ℝ, Admissible L f → |f h-z| ≤ r} (L*h) := by
  refine ⟨⟨0, fun f hf ↦ by simpa using admissible_future_bound hh hf⟩, ?_⟩
  rintro r ⟨z, hz⟩
  by_contra hlt
  have hε : 0 < L*h-r := sub_pos.mpr (lt_of_not_ge hlt)
  obtain ⟨f,g,hf,hg,hgap⟩ := admissible_pair_near hL hh hε
  have ha := (abs_le.mp (hz f hf)).2
  have hb := (abs_le.mp (hz g hg)).1
  linarith

/-- Without a finite rate bound, no finite forecast-error guarantee is valid,
even when every past value and all boundary derivatives are known. -/
theorem smooth_no_finite_predictor {h : ℝ} (hh : 0 < h) (z r : ℝ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ PastZero f ∧ |f h-z| > r := by
  let L := (max r 0 + 1)/h
  have hL : 0 < L := div_pos (by linarith [le_max_right r 0]) hh
  have hLh : L*h = max r 0 + 1 := div_mul_cancel₀ _ hh.ne'
  obtain ⟨f,g,hf,hg,hgap⟩ := admissible_pair_near hL hh (show (0:ℝ)<1 by norm_num)
  by_cases hferr : r < |f h-z|
  · exact ⟨f,hf.1,hf.2.1,hferr⟩
  · refine ⟨g,hg.1,hg.2.1, ?_⟩
    by_contra hbad
    have ha := (abs_le.mp (le_of_not_gt hferr)).2
    have hb := (abs_le.mp (le_of_not_gt hbad)).1
    rw [mul_assoc, hLh] at hgap
    linarith [le_max_left r 0]

/-- Example: unit-rate smooth signals at horizon 2 permit arbitrarily close
to four units of pairwise separation, and the minimax error is exactly two. -/
theorem two_second_sensor :
    IsLeast {r : ℝ | ∃ z : ℝ, ∀ f : ℝ → ℝ, Admissible 1 f → |f 2-z| ≤ r} 2 := by
  simpa using minimax_isLeast (L := 1) (h := 2) (by norm_num) (by norm_num)

end WaveLib.SmoothHorizon
