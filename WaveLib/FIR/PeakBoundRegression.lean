/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: 0BSD
Authors: Sven Hardy Benson
-/
module

public import WaveLib.FIR.PeakBound

/-!
# FIR peak-bound regressions and dropped-premise counterexamples

Named exact checks for the high-pass taps `[1, -1]`, empty taps, the zero
input bound, and the three hypotheses whose removal falsifies attainment or
the uniform envelope.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace WaveLib.FIR

/-- High-pass taps `[1, -1]`. -/
def highpassTaps : Fin 2 → ℝ :=
  fun i => if i.val = 0 then 1 else -1

/-- Unit tap `[1]`. -/
def unitTap : Fin 1 → ℝ :=
  fun _ => 1

/-- Sign-aligned alternating input for `highpassTaps` at odd indices. -/
def highpassAlternating (n : ℕ) : ℝ :=
  if n % 2 = 0 then -1 else 1

theorem highpassTaps_budget : tapBudget highpassTaps = 2 := by
  simp [tapBudget, highpassTaps, Fin.sum_univ_two]
  norm_num

theorem highpassTaps_dcGain : tapDCGain highpassTaps = 0 := by
  simp [tapDCGain, highpassTaps, Fin.sum_univ_two]

/-- Attaining regression: taps `[1, -1]`, `B = 1`, `n = 1`, alternating
input produce output `2 = tapBudget * 1`. -/
theorem highpass_alternating_attains :
    tapOutput highpassTaps highpassAlternating 1 = tapBudget highpassTaps * 1 := by
  have hx0 : highpassAlternating 0 = -1 := by simp [highpassAlternating]
  have hx1 : highpassAlternating 1 = 1 := by simp [highpassAlternating]
  have hd0 : WaveLib.Sampling.delay 0 highpassAlternating 1 = 1 := by
    simp [WaveLib.Sampling.delay, hx1]
  have hd1 : WaveLib.Sampling.delay 1 highpassAlternating 1 = -1 := by
    simp [WaveLib.Sampling.delay, hx0]
  simp [tapOutput, highpassTaps, Fin.sum_univ_two, hd0, hd1, highpassTaps_budget]
  norm_num

theorem abs_highpassAlternating_le (n : ℕ) : |highpassAlternating n| ≤ 1 := by
  unfold highpassAlternating
  split_ifs <;> simp

/-- Empty taps produce the zero output at every sample. -/
theorem empty_taps_output_zero (x : ℕ → ℝ) (n : ℕ) :
    tapOutput (fun _ : Fin 0 => (0 : ℝ)) x n = 0 := by
  simp [tapOutput]

/-- A zero input bound forces every FIR output sample to vanish. -/
theorem zero_bound_output_zero {K : ℕ} (h : Fin K → ℝ) {x : ℕ → ℝ}
    (hx : ∀ n, |x n| ≤ 0) (n : ℕ) : tapOutput h x n = 0 := by
  have hbound := abs_tapOutput_le_tapBudget (h := h) (B := (0 : ℝ)) le_rfl hx n
  have hz : |tapOutput h x n| ≤ 0 := by simpa using hbound
  exact abs_eq_zero.mp (le_antisymm hz (abs_nonneg _))

/-- Startup premise `K ≤ n + 1` dropped: at `n = 0` the high-pass window is
not full, so every input bounded by `1` satisfies `|tapOutput| ≤ 1 < 2`. -/
theorem highpass_startup_gap {x : ℕ → ℝ} (hx : ∀ m, |x m| ≤ 1) :
    |tapOutput highpassTaps x 0| ≤ 1 ∧
      (1 : ℝ) < tapBudget highpassTaps * 1 := by
  have hd0 : WaveLib.Sampling.delay 0 x 0 = x 0 := by
    simp [WaveLib.Sampling.delay]
  have hd1 : WaveLib.Sampling.delay 1 x 0 = 0 := by
    simp [WaveLib.Sampling.delay]
  have hout : tapOutput highpassTaps x 0 = x 0 := by
    simp [tapOutput, highpassTaps, Fin.sum_univ_two, hd0, hd1]
  constructor
  · simpa [hout] using hx 0
  · simp [highpassTaps_budget]

/-- Input-bound premise dropped: the unbounded ramp `x n = n` with taps
`[1]` exceeds every real ceiling `M`. -/
theorem unit_tap_ramp_exceeds (M : ℝ) :
    ∃ n, M < |tapOutput unitTap (fun k => (k : ℝ)) n| := by
  obtain ⟨n, hn⟩ := exists_nat_gt M
  refine ⟨n, ?_⟩
  have hout : tapOutput unitTap (fun k => (k : ℝ)) n = n := by
    simp [tapOutput, unitTap, WaveLib.Sampling.delay]
  have hnonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  simpa [hout, abs_of_nonneg hnonneg] using hn

/-- Wrong certificate: DC gain zero does not bound the peak. The bounded
alternating input still reaches `|tapOutput| = 2`. -/
theorem highpass_dcGain_trap :
    tapDCGain highpassTaps = 0 ∧
      |tapOutput highpassTaps highpassAlternating 1| = 2 := by
  constructor
  · exact highpassTaps_dcGain
  · simp [highpass_alternating_attains, highpassTaps_budget]

end WaveLib.FIR
