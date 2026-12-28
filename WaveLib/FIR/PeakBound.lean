/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: 0BSD
Authors: Sven Hardy Benson
-/
module

public import WaveLib.Seed.FIR
public import WaveLib.Seed.Verification

/-!
# Exact FIR peak bounds

A causal finite-tap filter with real coefficients. The peak envelope is the
tap budget times the input bound, attained by a sign-aligned input once the
filter window is full. The bounds are for exact real samples, not floating
point, intersample peaks or a compiled DSP graph.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace WaveLib.FIR

/-- Product of a real sample with its sign recovers the absolute value,
including the zero-tap case `sign 0 = 0`. -/
theorem mul_sign_eq_abs (r : ℝ) : r * Real.sign r = |r| := by
  obtain hn | rfl | hp := lt_trichotomy r 0
  · rw [Real.sign_of_neg hn, mul_neg, mul_one, abs_of_neg hn]
  · simp
  · rw [Real.sign_of_pos hp, mul_one, abs_of_pos hp]

/-- The real sign function never exceeds unit magnitude. -/
theorem abs_sign_le_one (r : ℝ) : |Real.sign r| ≤ 1 := by
  obtain h | h | h := Real.sign_apply_eq r <;> simp [h]

/-- Causal zero-padding cannot increase a uniform input bound. -/
theorem abs_delay_le {B : ℝ} {x : ℕ → ℝ} (hB : 0 ≤ B) (hx : ∀ n, |x n| ≤ B)
    (d n : ℕ) : |WaveLib.Sampling.delay d x n| ≤ B := by
  unfold WaveLib.Sampling.delay
  split_ifs with hd
  · exact hx (n - d)
  · simpa using hB

/-- Every exact FIR output sample is bounded by the tap budget times the
input amplitude bound. Empty taps give the zero filter. -/
theorem abs_tapOutput_le_tapBudget {K : ℕ} {h : Fin K → ℝ} {B : ℝ} {x : ℕ → ℝ}
    (hB : 0 ≤ B) (hx : ∀ n, |x n| ≤ B) (n : ℕ) :
    |tapOutput h x n| ≤ tapBudget h * B := by
  calc
    |tapOutput h x n|
        = |∑ i, h i * WaveLib.Sampling.delay i.val x n| := rfl
    _ ≤ ∑ i, |h i * WaveLib.Sampling.delay i.val x n| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |h i| * |WaveLib.Sampling.delay i.val x n| := by
        simp [abs_mul]
    _ ≤ ∑ i, |h i| * B :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (abs_delay_le hB hx i.val n) (abs_nonneg _)
    _ = tapBudget h * B := by
        simp [tapBudget, Finset.sum_mul]

/-- Sign-aligned sample used to attain the tap-budget envelope at index `n`.
Taps with `h i = 0` contribute a zero input sample. -/
noncomputable def signAlignedInput {K : ℕ} (h : Fin K → ℝ) (B : ℝ) (n m : ℕ) : ℝ :=
  if _hm : m ≤ n then
    if hi : n - m < K then B * Real.sign (h ⟨n - m, hi⟩) else 0
  else 0

theorem abs_signAlignedInput_le {K : ℕ} {h : Fin K → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (n m : ℕ) : |signAlignedInput h B n m| ≤ B := by
  unfold signAlignedInput
  split_ifs with hm hi
  · calc
      |B * Real.sign (h ⟨n - m, hi⟩)|
          = |B| * |Real.sign (h ⟨n - m, hi⟩)| := abs_mul _ _
      _ = B * |Real.sign (h ⟨n - m, hi⟩)| := by rw [abs_of_nonneg hB]
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left (abs_sign_le_one _) hB
      _ = B := mul_one _
  · simpa using hB
  · simpa using hB

theorem delay_signAlignedInput {K n : ℕ} {h : Fin K → ℝ} {B : ℝ}
    (hK : K ≤ n + 1) (i : Fin K) :
    WaveLib.Sampling.delay i.val (signAlignedInput h B n) n =
      B * Real.sign (h i) := by
  have hi_le : i.val ≤ n :=
    Nat.lt_succ_iff.mp (lt_of_lt_of_le i.isLt hK)
  have hsub : n - (n - i.val) = i.val := Nat.sub_sub_self hi_le
  have hle : n - i.val ≤ n := Nat.sub_le n i.val
  simp [WaveLib.Sampling.delay, hi_le, signAlignedInput, hle, hsub]

/-- Once the causal window is full (`K ≤ n + 1`), a sign-aligned input
attains `tapBudget h * B` at sample `n`. Zero taps are handled by `sign 0`. -/
theorem exists_signAligned_input_attains {K : ℕ} (h : Fin K → ℝ) {B : ℝ}
    (hB : 0 ≤ B) {n : ℕ} (hK : K ≤ n + 1) :
    ∃ x : ℕ → ℝ, (∀ m, |x m| ≤ B) ∧ tapOutput h x n = tapBudget h * B := by
  refine ⟨signAlignedInput h B n, abs_signAlignedInput_le hB n, ?_⟩
  calc
    tapOutput h (signAlignedInput h B n) n
        = ∑ i, h i * WaveLib.Sampling.delay i.val (signAlignedInput h B n) n :=
          rfl
    _ = ∑ i, h i * (B * Real.sign (h i)) := by
        simp [delay_signAlignedInput hK]
    _ = ∑ i, B * |h i| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        calc
          h i * (B * Real.sign (h i)) = B * (h i * Real.sign (h i)) := by ring
          _ = B * |h i| := by rw [mul_sign_eq_abs]
    _ = B * tapBudget h := by
        simp [tapBudget, Finset.mul_sum]
    _ = tapBudget h * B := mul_comm _ _

/-- Direct gain-contract bridge: the FIR map satisfies the universal peak
gain contract at the tap budget. -/
theorem tapOutput_gainContract {K : ℕ} (h : Fin K → ℝ) :
    WaveLib.Verification.gainContract (tapOutput h) (tapBudget h) := by
  intro x B hB hx n
  exact abs_tapOutput_le_tapBudget hB hx n

/-- A nonnegative output gain whose product with the tap-budget envelope is
at most one keeps every exact scaled FIR sample inside `[-1, 1]`. -/
theorem scaled_tapOutput_no_clip {K : ℕ} {h : Fin K → ℝ} {B g : ℝ} {x : ℕ → ℝ}
    (hg : 0 ≤ g) (hB : 0 ≤ B) (hx : ∀ n, |x n| ≤ B)
    (hgain : g * (tapBudget h * B) ≤ 1) (n : ℕ) :
    |g * tapOutput h x n| ≤ 1 := by
  rw [abs_mul, abs_of_nonneg hg]
  calc
    g * |tapOutput h x n| ≤ g * (tapBudget h * B) :=
      mul_le_mul_of_nonneg_left (abs_tapOutput_le_tapBudget hB hx n) hg
    _ ≤ 1 := hgain

end WaveLib.FIR
