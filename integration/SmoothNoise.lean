-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.Seed.FIR
public import MathFinLib.Probability.Analysis.FlatDecayFineGrid
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Averaging readings whose noise is smooth in time

A constant level `c` is read at the times `t i` with noise whose covariance is `R |t i - t j|`, and
each reading has an independent error of variance `σ2` on top. The level is estimated by an average
with unit total weight.

`integration/CorrelatedNoise.lean` shows that for a convex `R` the best average has no negative
weight, whatever the times. Smooth noise is different: then `R` starts flat, like the Gaussian
correlation `exp (-ρ s²)`. If `R` is strictly positive definite, nonnegative, nonincreasing, not
constant and has slope zero at lag zero, then for every `σ2 ≥ 0` there are reading times at which
the only best average subtracts a reading (`exists_times_best_average_neg`). So adding independent
reading error, however much, does not make the best weights nonnegative at all times.

The mathematics is `MathFinLib.FlatDecay`, written for orders under decaying price impact with a
transaction cost; the question comes from Deep and Rachev (arXiv 2612.01403). The covariance is
assumed known. The times found there are close together and not equally spaced.

If moreover `R` has a continuous derivative that is negative after lag zero, the times need not be
chosen: over a window of length `T`, every sampling rate that is high enough makes the only best
unit-gain FIR average have a negative tap, and a rate of the order of `R 0 + σ2` is high enough
(`exists_rate_best_filter_neg`). So a smoothing filter restricted to nonnegative taps is then never
the best one. Only the sign of a tap is proved, not its size, and the constant is not computed.
-/
@[expose] public noncomputable section
namespace WaveLib.SmoothNoise
open MeasureTheory Finset WaveLib.FIR

variable {n : ℕ}

section Noise

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w : Fin n → Ω → ℝ} {C : Fin n → Fin n → ℝ}

/-- The mean squared error of a unit-weight average of readings of a constant level is the
quadratic form of the weights in the noise covariance. -/
theorem integral_average_sub_sq (hw : ∀ i, MemLp (w i) 2 μ)
    (hC : ∀ i j, ∫ ω, w i ω * w j ω ∂μ = C i j) {h : Fin n → ℝ} (hg : tapDCGain h = 1) (c : ℝ) :
    ∫ ω, (∑ i, h i * (c + w i ω) - c) ^ 2 ∂μ = ∑ i, ∑ j, h i * h j * C i j := by
  have hg' : ∑ i, h i = 1 := hg
  have e (ω : Ω) : (∑ i, h i * (c + w i ω) - c) ^ 2 =
      ∑ i, ∑ j, h i * h j * (w i ω * w j ω) := by
    simp only [mul_add, sum_add_distrib, ← sum_mul, hg', one_mul, add_sub_cancel_left]
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  have hint (i j : Fin n) : Integrable (fun ω ↦ h i * h j * (w i ω * w j ω)) μ :=
    ((hw i).integrable_mul (hw j)).const_mul _
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j]
  exact sum_congr rfl fun j _ ↦ by rw [integral_const_mul, hC]

end Noise

/-- A unit-gain weight vector with a negative entry has budget above one. -/
theorem one_lt_tapBudget {h : Fin n → ℝ} (hg : tapDCGain h = 1) {i : Fin n} (hi : h i < 0) :
    1 < tapBudget h := by
  rw [← hg]
  exact sum_lt_sum (fun j _ ↦ le_abs_self (h j)) ⟨i, mem_univ i, hi.trans_le (abs_nonneg _)⟩

/-- A vector that gives the least quadratic form of `R` with an independent part `σ2` at every
prescribed sum is the only unit-gain average of least mean squared error, for every noise with that
covariance and every level. -/
theorem isMinOn_mean_sq_iff {R : ℝ → ℝ} {σ2 : ℝ} {t y : Fin n → ℝ}
    (hmin : ∀ (V : ℝ) (x : Fin n → ℝ), (∑ i, x i = V ∧
      IsMinOn (fun z : Fin n → ℝ ↦ ∑ i, ∑ j, z i * z j * R |t i - t j| + σ2 * ∑ i, z i ^ 2)
        {z | ∑ i, z i = V} x) ↔ x = V • y)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w : Fin n → Ω → ℝ}
    (hw : ∀ i, MemLp (w i) 2 μ)
    (hc : ∀ i j, ∫ ω, w i ω * w j ω ∂μ = R |t i - t j| + if i = j then σ2 else 0)
    (c : ℝ) (h : Fin n → ℝ) : (tapDCGain h = 1 ∧
      IsMinOn (fun z : Fin n → ℝ ↦ ∫ ω, (∑ i, z i * (c + w i ω) - c) ^ 2 ∂μ)
        {z | tapDCGain z = 1} h) ↔ h = y := by
  have herr (z : Fin n → ℝ) (hz : tapDCGain z = 1) :
      ∫ ω, (∑ i, z i * (c + w i ω) - c) ^ 2 ∂μ =
        ∑ i, ∑ j, z i * z j * R |t i - t j| + σ2 * ∑ i, z i ^ 2 := by
    rw [integral_average_sub_sq hw hc hz c]
    simp only [mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true, mul_sum]
    exact congrArg _ (sum_congr rfl fun i _ ↦ by ring)
  have hy1 := hmin 1 h
  rw [one_smul] at hy1
  rw [← hy1]
  refine and_congr_right fun hh ↦ ?_
  simp only [isMinOn_iff, Set.mem_ofPred_eq]
  refine forall₂_congr fun z hz ↦ ?_
  rw [herr z hz, herr h hh]

/-- **Smooth noise can make the best average subtract a reading, whatever the independent error.**
Let the noise correlation `R` be strictly positive definite, nonnegative, nonincreasing, not
constant and flat at lag zero. For every variance `σ2 ≥ 0` of the independent reading error there
are finitely many reading times and one vector `y` of unit gain with a negative entry, hence of
budget above one, such that for every noise with this covariance and every level `c` the vector `y`
is the only unit-gain average of least mean squared error. -/
theorem exists_times_best_average_neg {R : ℝ → ℝ} (hR : MathFinLib.FlatDecay.PosDefKernel R)
    (h0 : ∀ s, 0 ≤ s → 0 ≤ R s)
    (hA : AntitoneOn R (Set.Ici 0))
    (hne : ∃ s, 0 < s ∧ R s ≠ R 0)
    (hd : HasDerivWithinAt R 0 (Set.Ici 0) 0)
    {σ2 : ℝ} (hσ : 0 ≤ σ2) :
    ∃ (n : ℕ) (t y : Fin n → ℝ), StrictMono t ∧ (∀ i, 0 ≤ t i) ∧ (∃ i, y i < 0) ∧
      tapDCGain y = 1 ∧ 1 < tapBudget y ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) (w : Fin n → Ω → ℝ),
        (∀ i, MemLp (w i) 2 μ) →
        (∀ i j, ∫ ω, w i ω * w j ω ∂μ = R |t i - t j| + if i = j then σ2 else 0) →
        ∀ (c : ℝ) (h : Fin n → ℝ), (tapDCGain h = 1 ∧
          IsMinOn (fun z : Fin n → ℝ ↦ ∫ ω, (∑ i, z i * (c + w i ω) - c) ^ 2 ∂μ)
            {z | tapDCGain z = 1} h) ↔ h = y := by
  obtain ⟨n, t, y, ht, ht0, ⟨i, hi⟩, h1, hmin⟩ :=
    MathFinLib.FlatDecay.exists_neg_weight_isMinOn_iff hR h0 hA hne hd hσ
  exact ⟨n, t, y, ht, ht0, ⟨i, hi⟩, h1, one_lt_tapBudget h1 hi,
    fun Ω _ μ w hw hc c h ↦ isMinOn_mean_sq_iff hmin hw hc c h⟩

/-- **Sampling smooth noise fast enough makes the best FIR average subtract a reading.** Let the
noise correlation `R` be strictly positive definite and nonnegative on `[0, T]`, with a continuous
derivative `R'` that is zero at lag zero and negative on `(0, T]`. There is a `κ > 0` such that, for
every variance `σ2 ≥ 0` of the independent reading error and every `N ≥ (R 0 + σ2) / κ`, with
readings at the times `k T / N`, `k = 0, …, N`, one unit-gain tap vector `y` has a negative entry,
hence budget above one, and is the only unit-gain average of least mean squared error, for every
noise with this covariance and every level `c`. So the number of readings where this starts grows at
most linearly in the error variance. -/
theorem exists_rate_best_filter_neg {R R' : ℝ → ℝ} {T : ℝ}
    (hR : MathFinLib.FlatDecay.PosDefKernel R) (hT : 0 < T)
    (h0 : ∀ s ∈ Set.Icc 0 T, 0 ≤ R s)
    (hd : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt R (R' s) (Set.Icc 0 T) s)
    (hR' : ContinuousOn R' (Set.Icc 0 T)) (hflat : R' 0 = 0)
    (hneg : ∀ s ∈ Set.Ioc 0 T, R' s < 0) :
    ∃ κ, 0 < κ ∧ ∀ (σ2 : ℝ) (N : ℕ), 0 ≤ σ2 → 0 < N → (R 0 + σ2) / κ ≤ N →
      ∃ y : Fin (N + 1) → ℝ, (∃ i, y i < 0) ∧ tapDCGain y = 1 ∧ 1 < tapBudget y ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) (w : Fin (N + 1) → Ω → ℝ),
        (∀ i, MemLp (w i) 2 μ) →
        (∀ i j, ∫ ω, w i ω * w j ω ∂μ =
          R |((i : ℕ) : ℝ) * (T / N) - ((j : ℕ) : ℝ) * (T / N)| + if i = j then σ2 else 0) →
        ∀ (c : ℝ) (h : Fin (N + 1) → ℝ), (tapDCGain h = 1 ∧
          IsMinOn (fun z : Fin (N + 1) → ℝ ↦ ∫ ω, (∑ i, z i * (c + w i ω) - c) ^ 2 ∂μ)
            {z | tapDCGain z = 1} h) ↔ h = y := by
  obtain ⟨κ, hκ, H⟩ := MathFinLib.FlatDecay.exists_rate_forall_neg_weight_isMinOn_iff
    hR hT h0 hd hR' hflat hneg
  have hR0 : 0 < R 0 := by
    have h1 := hR 1 (fun _ ↦ 0) (Function.injective_of_subsingleton _) 1 one_ne_zero
    simpa using h1
  refine ⟨κ / T, by positivity, fun σ2 N hσ hN hle ↦ ?_⟩
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  obtain ⟨ht, htm, hnet⟩ := MathFinLib.FlatDecay.equidistant_net hT hN
  have hmesh : T / N ≤ κ / (R 0 + σ2) := by
    rw [div_le_div_iff₀ hN0 (by positivity)]
    have h1 := (div_le_iff₀ (by positivity)).1 hle
    have h2 := mul_le_mul_of_nonneg_left h1 hT.le
    have h3 : T * (N * (κ / T)) = κ * N := by field_simp
    linarith
  obtain ⟨y, ⟨i, hi⟩, h1, hmin⟩ := H σ2 hσ _ _ ht htm
    fun s hs ↦ (hnet s hs).imp fun _ h ↦ h.trans hmesh
  exact ⟨y, ⟨i, hi⟩, h1, one_lt_tapBudget h1 hi,
    fun Ω _ μ w hw hc c h ↦ isMinOn_mean_sq_iff hmin hw hc c h⟩

/-- **The Gaussian correlation.** With noise correlation `exp (-ρ s²)` and independent reading error
of any variance `σ2 ≥ 0`, some reading times make the only best average subtract a reading. -/
theorem exists_times_gaussian_neg {ρ : ℝ} (hρ : 0 < ρ) {σ2 : ℝ} (hσ : 0 ≤ σ2) :
    ∃ (n : ℕ) (t y : Fin n → ℝ), StrictMono t ∧ (∀ i, 0 ≤ t i) ∧ (∃ i, y i < 0) ∧
      tapDCGain y = 1 ∧ 1 < tapBudget y ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) (w : Fin n → Ω → ℝ),
        (∀ i, MemLp (w i) 2 μ) →
        (∀ i j, ∫ ω, w i ω * w j ω ∂μ =
          Real.exp (-ρ * |t i - t j| ^ 2) + if i = j then σ2 else 0) →
        ∀ (c : ℝ) (h : Fin n → ℝ), (tapDCGain h = 1 ∧
          IsMinOn (fun z : Fin n → ℝ ↦ ∫ ω, (∑ i, z i * (c + w i ω) - c) ^ 2 ∂μ)
            {z | tapDCGain z = 1} h) ↔ h = y :=
  exists_times_best_average_neg (MathFinLib.FlatDecay.posDefKernel_gaussian hρ)
    (fun _ _ ↦ (Real.exp_pos _).le) (MathFinLib.FlatDecay.antitoneOn_gaussian hρ)
    (MathFinLib.FlatDecay.exists_gaussian_ne hρ) (MathFinLib.FlatDecay.hasDerivWithinAt_gaussian ρ)
    hσ

end WaveLib.SmoothNoise
