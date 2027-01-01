-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.Seed.FIR
public import MathFinLib.Probability.Analysis.ConvexDecayKernel
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Averaging readings whose noise is correlated

A constant level `c` is read through noise whose autocorrelation at lag `s` is `R s`, sampled every
`T` seconds, and estimated by an FIR average of the last `K` readings with unit DC gain.

If `R` is convex, nonincreasing and not constant on `[0, ∞)`, one tap vector has the least mean
squared error among all signed tap vectors of unit gain, and its taps are nonnegative
(`exists_levelTaps_iff`). So its tap budget is one: readings bounded by `B` are averaged to a value
bounded by `B`. Convexity is needed. The autocorrelation with values `3, 2, 0` is positive definite
and decreasing, but the best three taps are `1, -1, 1`, with tap budget three
(`three_taps_iff`, `tapBudget_three_taps`).

The mathematics is `MathFinLib.ConvexDecay`, written for the cost of trades under decaying price
impact; see Alfonsi, Schied and Slynko (2012) for the origin of the positivity argument. This module
imports the pinned source and adds only the noise model. The autocorrelation is assumed known, and
nothing here estimates it from data.
-/
@[expose] public noncomputable section
namespace WaveLib.FIR
open MeasureTheory Finset

variable {K n : ℕ}

/-- With a full window of past samples the zero padding of `tapOutput` is never read. -/
theorem tapOutput_eq_sum (hn : K ≤ n + 1) (h : Fin K → ℝ) (x : ℕ → ℝ) :
    tapOutput h x n = ∑ i, h i * x (n - i) := by
  refine sum_congr rfl fun i _ ↦ ?_
  have hi : i.val ≤ n := by omega
  rw [WaveLib.Sampling.delay, ite_eq_left hi]

/-- Nonnegative taps spend exactly their DC gain. -/
theorem tapBudget_eq_tapDCGain {h : Fin K → ℝ} (h0 : ∀ i, 0 ≤ h i) :
    tapBudget h = tapDCGain h :=
  sum_congr rfl fun i _ ↦ abs_of_nonneg (h0 i)

section Noise

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w : ℕ → Ω → ℝ} {R : ℝ → ℝ} {T : ℝ}

/-- The mean squared output of an FIR filter is a quadratic form of its taps in the
autocorrelation of the input. -/
theorem integral_tapOutput_sq (hn : K ≤ n + 1) (hw : ∀ i : Fin K, MemLp (w (n - i)) 2 μ)
    (hR : ∀ i j : Fin K, ∫ ω, w (n - i) ω * w (n - j) ω ∂μ = R |T * i - T * j|)
    (h : Fin K → ℝ) :
    ∫ ω, tapOutput h (fun k ↦ w k ω) n ^ 2 ∂μ = ∑ i, ∑ j, h i * h j * R |T * i - T * j| := by
  have e (ω : Ω) : tapOutput h (fun k ↦ w k ω) n ^ 2 =
      ∑ i, ∑ j, h i * h j * (w (n - i) ω * w (n - j) ω) := by
    rw [tapOutput_eq_sum hn, sq, sum_mul_sum]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  have hint (i j : Fin K) :
      Integrable (fun ω ↦ h i * h j * (w (n - i) ω * w (n - j) ω)) μ :=
    ((hw i).integrable_mul (hw j)).const_mul _
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j]
  exact sum_congr rfl fun j _ ↦ by rw [integral_const_mul, hR]

/-- A unit-gain average passes a constant level unchanged, so its error is the filtered noise. -/
theorem tapOutput_add_level (hn : K ≤ n + 1) {h : Fin K → ℝ} (hg : tapDCGain h = 1) (c : ℝ)
    (x : ℕ → ℝ) : tapOutput h (fun k ↦ c + x k) n - c = tapOutput h x n := by
  have hg' : ∑ i, h i = 1 := hg
  rw [tapOutput_eq_sum hn, tapOutput_eq_sum hn]
  simp only [mul_add, sum_add_distrib, ← sum_mul, hg', one_mul, add_sub_cancel_left]

end Noise

/-- **The best average of readings with convexly decaying noise correlation has no negative tap.**
One tap vector `y`, which depends only on `R`, `T` and `K`, is nonnegative with unit gain and unit
tap budget. For every noise with that autocorrelation and every level `c`, it is the only unit-gain
tap vector of least mean squared error, with signed taps allowed in the comparison. -/
theorem exists_levelTaps_iff [NeZero K] {R : ℝ → ℝ} (hR : ConvexOn ℝ (Set.Ici 0) R)
    (hA : AntitoneOn R (Set.Ici 0)) (hne : ∃ s, 0 ≤ s ∧ R s ≠ R 0) {T : ℝ} (hT : 0 < T) :
    ∃ y : Fin K → ℝ, (∀ i, 0 ≤ y i) ∧ tapDCGain y = 1 ∧ tapBudget y = 1 ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) (w : ℕ → Ω → ℝ) (n : ℕ), K ≤ n + 1 →
        (∀ i : Fin K, MemLp (w (n - i)) 2 μ) →
        (∀ i j : Fin K, ∫ ω, w (n - i) ω * w (n - j) ω ∂μ = R |T * i - T * j|) →
        ∀ (c : ℝ) (h : Fin K → ℝ), (tapDCGain h = 1 ∧
          IsMinOn (fun z : Fin K → ℝ ↦ ∫ ω, (tapOutput z (fun k ↦ c + w k ω) n - c) ^ 2 ∂μ)
            {z | tapDCGain z = 1} h) ↔ h = y := by
  have ht : Function.Injective fun i : Fin K ↦ T * (i : ℝ) := fun i j hij ↦
    Fin.ext (Nat.cast_injective (mul_left_cancel₀ hT.ne' hij))
  obtain ⟨y, hy, h1, hmin⟩ := MathFinLib.ConvexDecay.exists_weights_isMinOn_iff hR hA hne ht
  refine ⟨y, hy, h1, (tapBudget_eq_tapDCGain hy).trans h1, fun Ω _ μ w n hn hw hc c h ↦ ?_⟩
  have herr (z : Fin K → ℝ) (hz : tapDCGain z = 1) :
      ∫ ω, (tapOutput z (fun k ↦ c + w k ω) n - c) ^ 2 ∂μ =
        ∑ i, ∑ j, z i * z j * R |T * i - T * j| := by
    rw [← integral_tapOutput_sq hn hw hc]
    exact integral_congr_ae (.of_forall fun ω ↦ by
      simp only [tapOutput_add_level hn hz c fun k ↦ w k ω])
  have hy1 := hmin 1 h
  rw [one_smul] at hy1
  rw [← hy1]
  refine and_congr_right fun hh ↦ ?_
  simp only [isMinOn_iff, Set.mem_ofPred_eq]
  refine forall₂_congr fun z hz ↦ ?_
  rw [herr z hz, herr h hh]

/-! ### Without convexity -/

/-- **Dropping convexity makes the best average subtract a reading.** For unit sample period and
autocorrelation values `3, 2, 0` at lags `0, 1, 2`, the least noise power at unit gain is attained
by the taps `1, -1, 1` only. -/
theorem three_taps_iff {R : ℝ → ℝ} (h0 : R 0 = 3) (h1 : R 1 = 2) (h2 : R 2 = 0)
    (h : Fin 3 → ℝ) :
    (tapDCGain h = 1 ∧ IsMinOn (fun z : Fin 3 → ℝ ↦
      ∑ i : Fin 3, ∑ j : Fin 3, z i * z j * R |(i : ℝ) - j|) {z | tapDCGain z = 1} h) ↔
      h = ![1, -1, 1] := by
  have a1 : |(0 : ℝ) - 1| = 1 := by norm_num
  have a2 : |(0 : ℝ) - 2| = 2 := by norm_num
  have a3 : |(1 : ℝ) - 2| = 1 := by norm_num
  have b1 : |(1 : ℝ) - 0| = 1 := by norm_num
  have b2 : |(2 : ℝ) - 0| = 2 := by norm_num
  have b3 : |(2 : ℝ) - 1| = 1 := by norm_num
  have c1 : ((1 : Fin 3) : ℕ) = 1 := rfl
  have c2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  have key := MathFinLib.ConvexDecay.isMinOn_quadForm_iff_eq_smul (G := R)
    (t := fun i : Fin 3 ↦ (i : ℝ)) (y := ![1, -1, 1]) (fun x hx hx0 ↦ ?_) ?_ (l := 1) ?_ 1 h
  · rwa [one_smul] at key
  · rw [Fin.sum_univ_three] at hx
    have hx1 : x 1 = -(x 0 + x 2) := by linarith
    have hpos : 0 < x 0 ^ 2 + x 2 ^ 2 := by
      by_contra hle
      have h00 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
      have h20 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
      refine hx0 (funext fun i ↦ ?_)
      fin_cases i
      · exact h00
      · exact hx1.trans (by rw [h00, h20]; norm_num)
      · exact h20
    simp only [Fin.sum_univ_three, Fin.val_zero, c1, c2, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, sub_self, abs_zero, a1, a2, a3, b1, b2, b3, h0, h1, h2, hx1]
    nlinarith [sq_nonneg (x 0 - x 2)]
  · norm_num [Fin.sum_univ_three]
  · intro k
    fin_cases k <;> norm_num [Fin.sum_univ_three, h0, h1, h2]

/-- Those taps can turn readings bounded by `B` into an average of size `3 B`. -/
theorem tapBudget_three_taps : tapBudget ![1, -1, 1] = 3 := by
  norm_num [tapBudget, Fin.sum_univ_three]

end WaveLib.FIR
