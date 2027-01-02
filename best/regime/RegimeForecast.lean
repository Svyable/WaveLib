-- SPDX-License-Identifier: 0BSD
module

public import MathFinLib.Choice.Performance.ScenarioCost
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# One probability forecast when it is unknown which of a few weather regimes holds

A forecast gives a chance to each of finitely many outcomes, such as bands of wind output. It is
scored by the log of the chance it gave to what happened. Each regime has its own best forecast, but
nobody knows which regime holds, so one forecast has to serve for all.

* `exists_isLeast_loss`: the smallest loss that one forecast can guarantee in every regime, against
  the forecaster who knows the regime, is the largest mutual information between regime and outcome.
* `exists_forecast_loss_le`, `exists_loss_ge`: it is at most the log of the number of regimes, and no
  less when no outcome is possible in two of them.
* `sum_log_blend_le`: issue every day the average of the forecasts, each weighted by the chances that
  it gave to the days so far. On every sequence of days the total loss against each of them is at most
  the log of their number, however long the season is.
* `windy_or_calm`, `year_of_four`: two examples.

The first two come from `MathFinLib.ScenarioCost`, where the forecast is an investor's payoff. The
daily rule is the Bayes mixture, whose bound is classical (Vovk; Cesa-Bianchi and Lugosi). These are
statements about scores. They say nothing about how good the regimes' own forecasts are.
-/

@[expose] public section

open Finset Real MathFinLib.ScenarioCost

namespace EnergyLib.RegimeForecast

noncomputable section

variable {Θ Ω : Type*} [Fintype Θ] [Fintype Ω]

/-- A forecast which gives a positive chance to everything that some regime allows. -/
def Serves (p : Θ → Ω → ℝ) (q : Ω → ℝ) : Prop := IsLaw q ∧ ∀ θ, IsSolvent (p θ) q

/-- In units of one the forecast is a payoff that costs one. -/
theorem shortfall_eq_excess {p q : Ω → ℝ} (hp : IsLaw p) (hs : IsSolvent p q) :
    bestGrowth (fun _ ↦ 1) p - growth p q = excess p q := by
  rw [bestGrowth_sub_growth (fun _ ↦ one_pos) hp.1 hs]
  simp only [one_mul]

/-- The least loss that one forecast can guarantee in every regime is the largest mutual information
between regime and outcome. -/
theorem exists_isLeast_loss [Nonempty Θ] {p : Θ → Ω → ℝ} (hp : ∀ θ, IsLaw (p θ)) :
    ∃ w : Θ → ℝ, IsLaw w ∧ (∀ v, IsLaw v → information v p ≤ information w p) ∧
      IsLeast {c | ∃ q, Serves p q ∧ ∀ θ, excess (p θ) q ≤ c} (information w p) := by
  obtain ⟨w, hw, hmax, -, hlow⟩ :=
    exists_isLeast_shortfall (price := fun _ : Ω ↦ (1 : ℝ)) (fun _ ↦ one_pos) hp
  refine ⟨w, hw, hmax, ⟨mixture w p, ⟨mixture_mem hw hp, fun θ ↦ ?_⟩, fun θ ↦ ?_⟩, ?_⟩
  · exact (excess_mixture_le hw hp hmax θ).1
  · exact (excess_mixture_le hw hp hmax θ).2
  · rintro c ⟨q, ⟨hq, hs⟩, hc⟩
    refine hlow ⟨q, ⟨hq.1, by simpa using hq.2.le⟩, hs, fun θ ↦ ?_⟩
    rw [shortfall_eq_excess (hp θ) (hs θ)]
    exact hc θ

/-- Some forecast loses at most the log of the number of regimes in every regime. -/
theorem exists_forecast_loss_le [Nonempty Θ] {p : Θ → Ω → ℝ} (hp : ∀ θ, IsLaw (p θ)) :
    ∃ q, Serves p q ∧ ∀ θ, excess (p θ) q ≤ log (Fintype.card Θ) := by
  obtain ⟨w, -, -, ⟨q, hq, hle⟩, hlow⟩ := exists_isLeast_loss hp
  obtain ⟨W, hW, hs, h⟩ :=
    exists_shortfall_le_log_card (price := fun _ : Ω ↦ (1 : ℝ)) (fun _ ↦ one_pos) hp
  obtain ⟨θ, hθ⟩ := exists_information_le_shortfall (w := w) (fun _ ↦ one_pos) ‹_› hp hW hs
  exact ⟨q, hq, fun θ' ↦ (hle θ').trans (hθ.trans (h θ))⟩

/-- When no outcome is possible in two regimes, every forecast loses at least that in some regime. -/
theorem exists_loss_ge [Nonempty Θ] {p : Θ → Ω → ℝ} {q : Ω → ℝ} (hp : ∀ θ, IsLaw (p θ))
    (hd : ∀ θ θ' ω, 0 < p θ ω → 0 < p θ' ω → θ = θ') (hq : Serves p q) :
    ∃ θ, log (Fintype.card Θ) ≤ excess (p θ) q := by
  obtain ⟨θ, h⟩ := exists_log_card_le_shortfall (price := fun _ : Ω ↦ (1 : ℝ)) (fun _ ↦ one_pos) hp
    hd ⟨hq.1.1, by simpa using hq.1.2.le⟩ hq.2
  rw [shortfall_eq_excess (hp θ) (hq.2 θ)] at h
  exact ⟨θ, h⟩

/-! ### A forecast for every day -/

/-- The chance that the forecasts `f θ` gave to what happened on the first `n` days. Here `f θ t ω` is
the chance of `ω` on day `t`, and `x t` is what happened on that day. -/
def record (f : Θ → ℕ → Ω → ℝ) (x : ℕ → Ω) (n : ℕ) (θ : Θ) : ℝ := ∏ t ∈ range n, f θ t (x t)

/-- The forecast for day `n`: the average of all forecasts, weighted by their records. -/
def blend (f : Θ → ℕ → Ω → ℝ) (x : ℕ → Ω) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ θ, record f x n θ * f θ n ω) / ∑ θ, record f x n θ

variable {f : Θ → ℕ → Ω → ℝ} {x y : ℕ → Ω} {n : ℕ}

omit [Fintype Ω] in
/-- It uses only the days before. -/
theorem blend_congr (h : ∀ t < n, x t = y t) : blend f x n = blend f y n := by
  have : record f x n = record f y n := by
    funext θ
    exact prod_congr rfl fun t ht ↦ by rw [h t (mem_range.1 ht)]
  unfold blend
  rw [this]

omit [Fintype Θ] [Fintype Ω] in
theorem record_nonneg (hf : ∀ θ t ω, 0 ≤ f θ t ω) (n : ℕ) (θ : Θ) : 0 ≤ record f x n θ :=
  prod_nonneg fun t _ ↦ hf θ t (x t)

/-- It is a forecast as long as one of the forecasts allowed everything that happened. -/
theorem isLaw_blend (hf : ∀ θ t, IsLaw (f θ t)) {θ : Θ} (hθ : 0 < record f x n θ) :
    IsLaw (blend f x n) := by
  have h0 := record_nonneg (x := x) (fun θ t ↦ (hf θ t).1) n
  have hpos : 0 < ∑ θ, record f x n θ :=
    hθ.trans_le (single_le_sum (fun i _ ↦ h0 i) (mem_univ θ))
  refine ⟨fun ω ↦ div_nonneg (sum_nonneg fun i _ ↦ mul_nonneg (h0 i) ((hf i n).1 ω)) hpos.le, ?_⟩
  simp only [blend]
  rw [← sum_div, sum_comm]
  simp_rw [← mul_sum, (hf _ n).2, mul_one]
  exact div_self hpos.ne'

omit [Fintype Ω] in
/-- The chances that the daily rule gave to what happened multiply to the average record. -/
theorem prod_blend [Nonempty Θ] (hf : ∀ θ t ω, 0 ≤ f θ t ω) (n : ℕ) :
    ∏ t ∈ range n, blend f x t (x t) = (∑ θ, record f x n θ) / Fintype.card Θ := by
  have hm : (Fintype.card Θ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  induction n with
  | zero => simp [record, hm]
  | succ n ih =>
    have hs : ∀ θ, record f x (n + 1) θ = record f x n θ * f θ n (x n) := fun θ ↦
      prod_range_succ _ _
    rw [prod_range_succ, ih, blend]
    simp_rw [hs]
    rcases eq_or_ne (∑ θ, record f x n θ) 0 with h0 | h0
    · have hz := (sum_eq_zero_iff_of_nonneg fun θ _ ↦ record_nonneg hf n θ).1 h0
      have : ∑ θ, record f x n θ * f θ n (x n) = 0 :=
        sum_eq_zero fun θ hθ ↦ by rw [hz θ hθ, zero_mul]
      simp [h0, this]
    · field_simp

omit [Fintype Ω] in
/-- On every sequence of days the daily rule loses, in total, at most the log of the number of
forecasts against each forecast that allowed what happened. -/
theorem sum_log_blend_le (hf : ∀ θ t ω, 0 ≤ f θ t ω) {θ : Θ} (hθ : 0 < record f x n θ) :
    ∑ t ∈ range n, (log (f θ t (x t)) - log (blend f x t (x t))) ≤ log (Fintype.card Θ) := by
  have : Nonempty Θ := ⟨θ⟩
  have hm : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
  have hle : record f x n θ ≤ ∑ θ, record f x n θ :=
    single_le_sum (fun i _ ↦ record_nonneg hf n i) (mem_univ θ)
  have hsum := hθ.trans_le hle
  have hprod := prod_blend (x := x) hf n
  have hne : ∏ t ∈ range n, blend f x t (x t) ≠ 0 := by
    rw [hprod]
    exact (div_pos hsum hm).ne'
  rw [sum_sub_distrib, ← log_prod fun t ht ↦ prod_ne_zero_iff.1 hθ.ne' t ht,
    ← log_prod fun t ht ↦ prod_ne_zero_iff.1 hne t ht, hprod, log_div hsum.ne' hm.ne']
  have := log_le_log hθ hle
  simp only [record] at this ⊢
  linarith

/-! ### Examples -/

/-- In a windy week the output is high with chance 80%, in a calm week it is low with chance 80%. A
forecast of one half each is the best that can be done for both, and its loss is less than a third of
what two regimes can cost at most. -/
theorem windy_or_calm :
    IsLeast {c | ∃ q, Serves ![![4 / 5, 1 / 5], ![1 / 5, 4 / 5]] q ∧
      ∀ θ, excess (![![4 / 5, 1 / 5], ![1 / 5, 4 / 5]] θ) q ≤ c} (13 / 5 * log 2 - log 5) ∧
    13 / 5 * log 2 - log 5 < log 2 / 3 := by
  have h4 : log (4 / 5 : ℝ) = 2 * log 2 - log 5 := by
    rw [log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
  have h1 : log (1 / 5 : ℝ) = -log 5 := by rw [one_div, log_inv]
  have h2 : log (1 / 2 : ℝ) = -log 2 := by rw [one_div, log_inv]
  have hp : ∀ θ, IsLaw ((![![4 / 5, 1 / 5], ![1 / 5, 4 / 5]] : Fin 2 → Fin 2 → ℝ) θ) := fun θ ↦ by
    fin_cases θ <;>
      exact ⟨fun ω ↦ by fin_cases ω <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩
  refine ⟨⟨⟨fun _ ↦ 1 / 2, ⟨⟨fun _ ↦ by norm_num, by simp⟩, fun _ _ _ ↦ by norm_num⟩,
    fun θ ↦ ?_⟩, ?_⟩, ?_⟩
  · fin_cases θ <;>
      simp only [excess, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, h4, h1, h2] <;>
      linarith
  · rintro c ⟨q, ⟨hq, hs⟩, hc⟩
    have hw : IsLaw (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := ⟨fun _ ↦ by norm_num, by simp⟩
    have h := information_le hw hp hq.1 hq.2.le hs
    have hi : information (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ![![4 / 5, 1 / 5], ![1 / 5, 4 / 5]] =
        13 / 5 * log 2 - log 5 := by
      simp only [information, mixture, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        negMulLog]
      rw [show (1 / 2 * (4 / 5) + 1 / 2 * (1 / 5) : ℝ) = 1 / 2 by norm_num,
        show (1 / 2 * (1 / 5) + 1 / 2 * (4 / 5) : ℝ) = 1 / 2 by norm_num, h4, h1, h2]
      ring
    rw [hi, Fin.sum_univ_two] at h
    have h0 := hc 0
    have h1' := hc 1
    linarith
  · have h : log ((2 : ℝ) ^ 34) < log ((5 : ℝ) ^ 15) := log_lt_log (by norm_num) (by norm_num)
    rw [log_pow, log_pow] at h
    push_cast at h
    linarith

omit [Fintype Ω] in
/-- Four forecasts blended over a year: the average loss a day stays below `0.004` against each. -/
theorem year_of_four {f : Fin 4 → ℕ → Ω → ℝ} (hf : ∀ θ t ω, 0 ≤ f θ t ω) {θ : Fin 4}
    (hθ : 0 < record f x 365 θ) :
    (∑ t ∈ range 365, (log (f θ t (x t)) - log (blend f x t (x t)))) / 365 < 0.004 := by
  have h := sum_log_blend_le hf hθ
  have h4 : log (Fintype.card (Fin 4)) = 2 * log 2 := by
    rw [Fintype.card_fin, show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
  rw [h4] at h
  have := log_two_lt_d9
  rw [div_lt_iff₀ (by norm_num)]
  linarith

end

end EnergyLib.RegimeForecast
