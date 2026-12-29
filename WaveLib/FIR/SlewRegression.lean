/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: 0BSD
Authors: Sven Hardy Benson
-/
module

public import WaveLib.FIR.Slew

/-! # Synthetic metrology regressions for amplitude, slew, and clock error -/

@[expose] public section
noncomputable section

namespace WaveLib.FIR.SlewRegression

open WaveLib.Sampling

/-- A DC-rejecting lag-three filter. -/
def lagThree : Fin 4 → ℝ := ![1,0,0,-1]

theorem lagThree_native (x : ℕ → ℝ) (n : ℕ) :
    tapOutput lagThree x n = twoTapDifference 3 x n := by
  simp [tapOutput, lagThree, Fin.sum_univ_succ, twoTapDifference, delay, sub_eq_add_neg]
  by_cases h : 3 ≤ n
  · have h' : 2 < n := by omega
    rw [ite_eq_left h', ite_eq_left h]
  · have h' : ¬ 2 < n := by omega
    rw [ite_eq_right h', ite_eq_right h, neg_zero]

/-- A sensor whose full scale is 1 and whose slew is 1/4 has peak 3/4,
rather than the unrestricted signed-tap peak 2. -/
theorem lagThree_sharp :
    (∀ x : ℕ → ℝ, (∀ k, |x k| ≤1) → SlewWithin x (1/4) →
      |tapOutput lagThree x 3| ≤3/4) ∧
    ∃ x : ℕ → ℝ, (∀ k, |x k| ≤1) ∧ SlewWithin x (1/4) ∧
      tapOutput lagThree x 3=3/4 := by
  constructor
  · intro x hx hs
    rw [lagThree_native]
    have h := twoTapDifference_le hx hs 3 3
    norm_num [differenceRadius] at h
    exact h
  · obtain ⟨x,hx,hs,he⟩ := twoTapDifference_attains
      (B := 1) (S := 1/4) (by norm_num) (by norm_num) 3 3
    refine ⟨x,hx,hs,?_⟩
    rw [lagThree_native, he]
    norm_num [differenceRadius]

/-- The unrestricted sign-aligned witness is not permitted under rate limiting. -/
theorem sign_aligned_fails_slew :
    let x : ℕ → ℝ := fun k => if k=3 then 1 else -1
    (∀ k, |x k| ≤1) ∧ tapOutput lagThree x 3=2 ∧ ¬ SlewWithin x (1/4) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro k
    split <;> norm_num
  · rw [lagThree_native]
    norm_num [twoTapDifference, delay]
  · intro h
    have h2 := h 2
    norm_num [difference] at h2

/-- The warm-up restriction matters: constant full scale has slew zero,
but the delayed path has not yet begun at sample one. -/
theorem startup_not_rate_bound :
    SlewWithin (fun _ => (1 : ℝ)) 0 ∧
    tapOutput lagThree (fun _ => 1) 1=1 ∧
    differenceRadius 1 0 3 1=1 := by
  refine ⟨?_,?_,?_⟩
  · intro k
    norm_num [difference]
  · rw [lagThree_native]
    norm_num [twoTapDifference, delay]
  · norm_num [differenceRadius]

/-- Two separated adjacent differences. -/
def pairedTaps : Fin 4 → ℝ := ![1,-1,1,-1]

theorem pairedTaps_native (x : ℕ → ℝ) :
    tapOutput pairedTaps x 3 = (x 3-x 2)+(x 1-x 0) := by
  norm_num [tapOutput,pairedTaps,Fin.sum_univ_succ,delay]
  ring

/-- Direct client: two paired differences attain 2*S when S≤B.
The centered independent-lag bound need not equal this joint optimum. -/
theorem pairedTaps_sharp {B S : ℝ} (hs : 0≤S) (hb : S≤B) :
    (∀ x : ℕ → ℝ, (∀ k, |x k| ≤B) → SlewWithin x S →
      |tapOutput pairedTaps x 3| ≤2*S) ∧
    ∃ x : ℕ → ℝ, (∀ k, |x k| ≤B) ∧ SlewWithin x S ∧
      tapOutput pairedTaps x 3=2*S := by
  constructor
  · intro x _ h
    rw [pairedTaps_native]
    have h2 := h 2
    have h0 := h 0
    change |x 3-x 2| ≤S at h2
    change |x 1-x 0| ≤S at h0
    have he := (abs_add_le (x 3-x 2) (x 1-x 0)).trans (add_le_add h2 h0)
    linarith
  · let x : ℕ → ℝ := fun k => if k%2=0 then 0 else S
    have hr (k : ℕ) : 0 ≤ x k ∧ x k ≤ S := by
      unfold x
      split
      · exact ⟨le_rfl, hs⟩
      · exact ⟨hs, le_rfl⟩
    refine ⟨x,?_,?_,?_⟩
    · intro k
      exact (abs_le.mpr ⟨by linarith [(hr k).1], (hr k).2.trans hb⟩)
    · intro k
      change |x (k+1)-x k| ≤ S
      obtain ⟨a,b⟩ := hr k
      obtain ⟨c,d⟩ := hr (k+1)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [pairedTaps_native]
      norm_num [x]
      ring

/-- A positive cross-interval clock gap attains its bound:
T=10 ms, S=0.2 amplitude/sample, time gap 55 ms, amplitude error 1.1. -/
theorem clock_ramp_cross_interval :
    fractionalSampleTime (1/100) 7 (3/4) -
      fractionalSampleTime (1/100) 2 (1/4) = 11/200 ∧
    |linearHold (fun k => (k : ℝ)*(1/5)) 7 (3/4) -
      linearHold (fun k => (k : ℝ)*(1/5)) 2 (1/4)| = 11/10 ∧
    SlewWithin (fun k => (k : ℝ)*(1/5)) (1/5) := by
  refine ⟨?_,?_,?_⟩
  · norm_num [fractionalSampleTime,sampleTime]
  · norm_num [linearHold]
  · exact (linear_ramp_clock_attains (T := 1) (S := 1/5)
      (by norm_num) (by norm_num) 2 7 (1/4) (3/4)).1

/-- A tiny clock error alone cannot certify amplitude accuracy.
This input changes by one million units per sample. -/
theorem clock_without_slew_falsifier :
    fractionalSampleTime 1 0 (1/1000)-fractionalSampleTime 1 0 0=1/1000 ∧
    |linearHold (fun k => (k : ℝ)*1000000) 0 (1/1000) -
      linearHold (fun k => (k : ℝ)*1000000) 0 0| =1000 := by
  norm_num [fractionalSampleTime,sampleTime,linearHold]

end WaveLib.FIR.SlewRegression
