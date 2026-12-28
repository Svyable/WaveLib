/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: 0BSD
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Exact one-pole peak bounds

A scalar first-order discrete feedback recurrence with rational coefficients,
inputs and initial state. The bounds are for exact arithmetic, not floating
point, intersample peaks or a compiled DSP graph.
-/

@[expose] public section

namespace WaveLib

/-- The output sequence: the initial sample is `y₀`; input `x n` advances
the state to sample `n+1`. -/
def onePole (a : ℚ) (x : ℕ → ℚ) (y₀ : ℚ) : ℕ → ℚ
  | 0 => y₀
  | n + 1 => a * onePole a x y₀ n + x n

@[simp] theorem onePole_zero (a : ℚ) (x : ℕ → ℚ) (y₀ : ℚ) :
    onePole a x y₀ 0 = y₀ := rfl

@[simp] theorem onePole_succ (a : ℚ) (x : ℕ → ℚ) (y₀ : ℚ) (n : ℕ) :
    onePole a x y₀ (n + 1) = a * onePole a x y₀ n + x n := rfl

/-- A closed peak interval is invariant whenever it can absorb the feedback
and the next bounded input. This division-free form also covers zero bounds. -/
theorem abs_onePole_le_of_invariant {a M B y₀ : ℚ} {x : ℕ → ℚ}
    (hx : ∀ n, |x n| ≤ M) (hy : |y₀| ≤ B) (hstep : |a| * B + M ≤ B)
    (n : ℕ) : |onePole a x y₀ n| ≤ B := by
  induction n with
  | zero => simpa using hy
  | succ n ih =>
    calc
      |onePole a x y₀ (n + 1)| = |a * onePole a x y₀ n + x n| := rfl
      _ ≤ |a * onePole a x y₀ n| + |x n| := abs_add_le _ _
      _ = |a| * |onePole a x y₀ n| + |x n| := by rw [abs_mul]
      _ ≤ |a| * B + M :=
        add_le_add (mul_le_mul_of_nonneg_left ih (abs_nonneg a)) (hx n)
      _ ≤ B := hstep

/-- The exact BIBO envelope M/(1-|a|) is invariant for every natural sample
index when |a|<1 and the initial state is inside the envelope. -/
theorem abs_onePole_le {a M y₀ : ℚ} {x : ℕ → ℚ} (ha : |a| < 1)
    (hx : ∀ n, |x n| ≤ M) (hy : |y₀| ≤ M / (1 - |a|)) (n : ℕ) :
    |onePole a x y₀ n| ≤ M / (1 - |a|) := by
  apply abs_onePole_le_of_invariant hx hy _ n
  have hd : 0 < 1 - |a| := sub_pos.mpr ha
  have he : |a| * (M / (1 - |a|)) + M = M / (1 - |a|) := by
    field_simp [hd.ne']
    ring
  exact he.le

/-- For zero initial state, an output gain satisfying g*M ≤ 1-|a|
is sufficient to keep every exact output sample inside [-1,1]. -/
theorem scaled_onePole_no_clip {a M g : ℚ} {x : ℕ → ℚ} (ha : |a| < 1)
    (hM : 0 ≤ M) (hg : 0 ≤ g) (hx : ∀ n, |x n| ≤ M)
    (hgain : g * M ≤ 1 - |a|) (n : ℕ) :
    |g * onePole a x 0 n| ≤ 1 := by
  have hd : 0 < 1 - |a| := sub_pos.mpr ha
  have hy : |(0 : ℚ)| ≤ M / (1 - |a|) := by
    simpa using div_nonneg hM hd.le
  rw [abs_mul, abs_of_nonneg hg]
  calc
    _ ≤ g * (M / (1 - |a|)) :=
      mul_le_mul_of_nonneg_left (abs_onePole_le ha hx hy n) hg
    _ = g * M / (1 - |a|) := by ring
    _ ≤ 1 := (div_le_one hd).mpr hgain

/-- A constant input at a fixed point attains the stated invariant envelope
for every sample (the envelope cannot be reduced on that initial-state class). -/
theorem onePole_fixed {a z : ℚ} {x : ℕ → ℚ} (hx : ∀ n, x n = (1 - a) * z)
    (n : ℕ) : onePole a x z n = z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [onePole_succ, ih, hx]
    ring

/-- Rational regression: coefficient 4/5, amplitude 1/10 gives peak 1/2. -/
theorem fourFifths_peak {x : ℕ → ℚ} (hx : ∀ n, |x n| ≤ 1 / 10) (n : ℕ) :
    |onePole (4 / 5) x 0 n| ≤ 1 / 2 := by
  have h := abs_onePole_le (a := 4 / 5) (M := 1 / 10) (y₀ := 0)
    (by norm_num) hx (by norm_num) n
  norm_num at h
  exact h

/-- Gain two is clipping-safe for the same exact rational case. -/
theorem fourFifths_gain_two {x : ℕ → ℚ} (hx : ∀ n, |x n| ≤ 1 / 10) (n : ℕ) :
    |2 * onePole (4 / 5) x 0 n| ≤ 1 :=
  scaled_onePole_no_clip (by norm_num) (by norm_num) (by norm_num) hx (by norm_num) n

example : onePole (4 / 5) (fun _ => 1 / 10) 0 2 = 9 / 50 := by
  norm_num [onePole]

end WaveLib
