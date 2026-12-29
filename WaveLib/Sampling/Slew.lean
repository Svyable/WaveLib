/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: 0BSD
Authors: Sven Hardy Benson
-/
module

public import WaveLib.Seed.Sampling

/-! # Rate-limited real samples and fractional clock interpolation
S bounds amplitude change per sample. The piecewise linear reconstruction
has a sharp S/T rate in physical seconds for positive sample period T.
No ADC, analog, or floating-point claim is made.
-/

@[expose] public section

noncomputable section

open Finset
open scoped BigOperators

namespace WaveLib.Sampling

/-- Bound on every adjacent amplitude increment. -/
def SlewWithin (x : ℕ → ℝ) (S : ℝ) : Prop :=
  ∀ n, |difference x n| ≤ S

theorem abs_sub_steps {x : ℕ → ℝ} {S : ℝ} (hx : SlewWithin x S)
    (m d : ℕ) : |x (m+d) - x m| ≤ (d : ℝ) * S := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := hx (m+d)
    change |x (m+d+1) - x (m+d)| ≤ S at h
    have ht := abs_sub_le (x (m+d+1)) (x (m+d)) (x m)
    rw [Nat.cast_succ]
    change |x (m+d+1) - x m| ≤ ((d : ℝ)+1)*S
    linarith

/-- A clipped increasing ramp, constant up to its start and after the upper rail. -/
def boundedRamp (B S : ℝ) (start k : ℕ) : ℝ :=
  min B (-B + ((k-start : ℕ) : ℝ) * S)

theorem boundedRamp_abs {B S : ℝ} (hb : 0 ≤ B) (hs : 0 ≤ S)
    (start k : ℕ) : |boundedRamp B S start k| ≤ B := by
  unfold boundedRamp
  apply abs_le.mpr
  refine ⟨le_min (by linarith) ?_, min_le_left _ _⟩
  have h : 0 ≤ ((k-start : ℕ) : ℝ) * S := mul_nonneg (by positivity) hs
  linarith

theorem boundedRamp_slew {B S : ℝ} (hs : 0 ≤ S) (start : ℕ) :
    SlewWithin (boundedRamp B S start) S := by
  intro k
  let a : ℝ := -B + ((k-start : ℕ) : ℝ)*S
  let b : ℝ := -B + (((k+1)-start : ℕ) : ℝ)*S
  have hlo : k-start ≤ k+1-start := by omega
  have hhi : k+1-start ≤ (k-start)+1 := by omega
  have hlo' : ((k-start : ℕ) : ℝ) ≤ (((k+1)-start : ℕ) : ℝ) := by
    exact_mod_cast hlo
  have hhi' : (((k+1)-start : ℕ) : ℝ) ≤ ((k-start : ℕ) : ℝ)+1 := by
    exact_mod_cast hhi
  have hab : a ≤ b := by
    dsimp [a,b]
    linarith [mul_le_mul_of_nonneg_right hlo' hs]
  have hab' : b ≤ a+S := by
    dsimp [a,b]
    linarith [mul_le_mul_of_nonneg_right hhi' hs]
  have hm : min B a ≤ min B b := min_le_min le_rfl hab
  have hm' : min B b ≤ min B a + S := by
    by_cases h : a ≤ B
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans hab'
    · rw [min_eq_left (le_of_not_ge h)]
      exact (min_le_left _ _).trans (by linarith)
  change |min B b - min B a| ≤ S
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Fractional positions in the same hold interval have the correct slew budget.
The algebraic result needs no interval restriction on the two weights. -/
theorem linearHold_difference_bound {x : ℕ → ℝ} {S : ℝ} (hx : SlewWithin x S)
    (n : ℕ) (α β : ℝ) :
    |linearHold x n β - linearHold x n α| ≤ |β-α| *S := by
  have he : linearHold x n β - linearHold x n α =
      (β-α)*difference x n := by
    unfold linearHold difference
    ring
  rw [he, abs_mul]
  exact mul_le_mul_of_nonneg_left (hx n) (abs_nonneg _)

theorem linearHold_global_ordered {x : ℕ → ℝ} {S α β : ℝ} (hs : SlewWithin x S)
    {m n : ℕ} (hmn : m ≤ n) (ha' : α ≤ 1)
    (hb : 0 ≤ β) :
    |linearHold x n β-linearHold x m α| ≤
      |(n : ℝ)+β-((m : ℝ)+α)| *S := by
  by_cases he : m=n
  · subst n
    rw [show (m : ℝ)+β-((m : ℝ)+α)=β-α by ring]
    exact linearHold_difference_bound hs m α β
  · have hmn' : m+1 ≤ n := by omega
    have htime : (m : ℝ)+1 ≤ (n : ℝ) := by exact_mod_cast hmn'
    have hnonneg : 0 ≤ (n : ℝ)+β-((m : ℝ)+α) := by linarith
    have h1 := linearHold_difference_bound hs m α 1
    rw [show linearHold x m 1 = x (m+1) by simp [linearHold],
      abs_of_nonneg (by linarith : 0≤1-α)] at h1
    have h2 := abs_sub_steps hs (m+1) (n-(m+1))
    rw [Nat.add_sub_of_le hmn'] at h2
    have h3 := linearHold_difference_bound hs n 0 β
    rw [show linearHold x n 0 = x n by simp [linearHold], sub_zero, abs_of_nonneg hb] at h3
    calc
      _ ≤ |linearHold x n β-x n| + |x n-linearHold x m α| := abs_sub_le _ _ _
      _ ≤ β*S+(((n-(m+1) : ℕ) : ℝ)*S+(1-α)*S) :=
        add_le_add h3 ((abs_sub_le _ (x (m+1)) _).trans (add_le_add h2 h1))
      _ = _ := by
        rw [abs_of_nonneg hnonneg, Nat.cast_sub hmn']
        push_cast
        ring

/-- The same rate bound across arbitrary intervals, including adjacent
fractional positions describing exactly the same physical time. -/
theorem linearHold_global_difference {x : ℕ → ℝ} {S α β : ℝ} (hs : SlewWithin x S)
    (m n : ℕ) (ha : 0 ≤ α) (ha' : α ≤ 1) (hb : 0 ≤ β) (hb' : β ≤ 1) :
    |linearHold x n β-linearHold x m α| ≤
      |(n : ℝ)+β-((m : ℝ)+α)| *S := by
  rcases le_total m n with h|h
  · exact linearHold_global_ordered hs h ha' hb
  · simpa only [abs_sub_comm] using linearHold_global_ordered hs h hb' ha

/-- Time in seconds of a fractional position on the uniform sample clock. -/
def fractionalSampleTime (T : ℝ) (n : ℕ) (α : ℝ) : ℝ :=
  sampleTime T n + T*α

/-- Express the sample-domain Lipschitz constant in physical seconds. -/
theorem linearHold_clock_bound {x : ℕ → ℝ} {T S α β : ℝ} (ht : 0 < T)
    (hs : SlewWithin x S) (m n : ℕ)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (hb : 0 ≤ β) (hb' : β ≤ 1) :
    |linearHold x n β-linearHold x m α| ≤
      (S/T)* |fractionalSampleTime T n β-fractionalSampleTime T m α| := by
  have he : fractionalSampleTime T n β-fractionalSampleTime T m α =
      T*((n : ℝ)+β-((m : ℝ)+α)) := by
    unfold fractionalSampleTime sampleTime
    ring
  have hscale : (S/T)*(T* |(n : ℝ)+β-((m : ℝ)+α)|) =
      |(n : ℝ)+β-((m : ℝ)+α)| *S := by
    calc
      _ = S* |(n : ℝ)+β-((m : ℝ)+α)| := by field_simp [ht.ne']
      _ = _ := mul_comm _ _
  rw [he, abs_mul, abs_of_nonneg ht.le, hscale]
  exact linearHold_global_difference hs m n ha ha' hb hb'

/-- A timing-error contract for arbitrary positive sample period. -/
theorem linearHold_jitter_bound {x : ℕ → ℝ} {T S α β Δ : ℝ} (ht : 0<T)
    (hs : SlewWithin x S) (m n : ℕ)
    (ha : 0≤α) (ha' : α≤1) (hb : 0≤β) (hb' : β≤1)
    (hΔ : |fractionalSampleTime T n β-fractionalSampleTime T m α| ≤ Δ) :
    |linearHold x n β-linearHold x m α| ≤ (S/T)*Δ := by
  have hS : 0≤S := (abs_nonneg _).trans (hs 0)
  exact (linearHold_clock_bound ht hs m n ha ha' hb hb').trans
    (mul_le_mul_of_nonneg_left hΔ (div_nonneg hS ht.le))

/-- A real linear ramp attains the clock bound exactly, without assuming
an amplitude rail. This is a synthetic mathematical input, not recorded audio. -/
theorem linear_ramp_clock_attains {T S : ℝ} (ht : 0<T) (hs : 0≤S)
    (m n : ℕ) (α β : ℝ) :
    SlewWithin (fun k => (k : ℝ)*S) S ∧
      |linearHold (fun k => (k : ℝ)*S) n β-linearHold (fun k => (k : ℝ)*S) m α| =
      (S/T)* |fractionalSampleTime T n β-fractionalSampleTime T m α| := by
  constructor
  · intro k
    have he : difference (fun k => (k : ℝ)*S) k = S := by
      unfold difference
      push_cast
      ring
    rw [he, abs_of_nonneg hs]
  · have hhold (k : ℕ) (γ : ℝ) : linearHold (fun j => (j : ℝ)*S) k γ =
        S*((k : ℝ)+γ) := by
      unfold linearHold
      push_cast
      ring
    rw [hhold, hhold, ← mul_sub, abs_mul, abs_of_nonneg hs]
    have he : fractionalSampleTime T n β-fractionalSampleTime T m α =
        T*((n : ℝ)+β-((m : ℝ)+α)) := by
      unfold fractionalSampleTime sampleTime
      ring
    rw [he, abs_mul, abs_of_nonneg ht.le]
    field_simp [ht.ne']

end WaveLib.Sampling
