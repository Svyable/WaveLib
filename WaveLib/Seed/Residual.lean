-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.Seed.Recurrence

/-! # Checking one-pole output traces
A residual acts as an additive input to the error recurrence. All statements
concern exact real samples. A measured residual needs its own error allowance.
-/

@[expose] public section
namespace WaveLib.Recurrence

variable {a u v B M : ℝ} {x y : ℕ → ℝ}

private theorem finite_invariant (hu : |u| ≤ B) (hs : |a| * B + M ≤ B)
    (n : ℕ) (hx : ∀ k < n, |x k| ≤ M) : |realOnePole a x u n| ≤ B := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    change |a * realOnePole a x u n + x n| ≤ B
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have prev := ih fun k hk => hx k (Nat.lt_succ_of_lt hk)
    exact (add_le_add (mul_le_mul_of_nonneg_left prev (abs_nonneg a))
      (hx n (Nat.lt_succ_self n))).trans hs

/-- W041. A division-free invariant, including boundary poles. -/
theorem realOnePole_invariant (hu : |u| ≤ B) (hx : ∀ k, |x k| ≤ M)
    (hs : |a| * B + M ≤ B) (n : ℕ) : |realOnePole a x u n| ≤ B :=
  finite_invariant hu hs n fun k _ => hx k

/-- W044. Algebraic balance holds even for signed M. -/
theorem envelope_balance (ha : |a| < 1) (M : ℝ) :
    |a| * onePoleEnvelope a M + M = onePoleEnvelope a M := by
  unfold onePoleEnvelope
  field_simp [(sub_pos.mpr ha).ne']
  ring

/-- Exact error propagation for any trace and any pole. -/
theorem trace_error (a u : ℝ) (x y : ℕ → ℝ) (n : ℕ) :
    y n - realOnePole a x u n =
      realOnePole a (feedbackResidual a x y) (y 0 - u) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change y (n+1) - (a * realOnePole a x u n + x n) =
      a * realOnePole a (feedbackResidual a x y) (y 0 - u) n + feedbackResidual a x y n
    rw [← ih]
    unfold feedbackResidual
    ring

/-- W043. Shared input cancels, including for unstable and negative poles. -/
theorem initial_difference (a u v : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    realOnePole a x u n - realOnePole a x v n = onePoleTail a n * (u - v) := by
  unfold onePoleTail
  induction n with
  | zero => rw [pow_zero, one_mul]; rfl
  | succ n ih =>
    change a * realOnePole a x u n + x n - (a * realOnePole a x v n + x n) = _
    rw [add_sub_add_right_eq_sub, ← mul_sub, ih, pow_succ]
    ring

/-- W047. Checking the first state and every update identifies the trace. -/
theorem identify_trace (h₀ : y 0 = u) (hr : ∀ k, feedbackResidual a x y k = 0)
    (n : ℕ) : y n = realOnePole a x u n := by
  apply sub_eq_zero.mp
  rw [trace_error]
  induction n with
  | zero => exact sub_eq_zero.mpr h₀
  | succ n ih =>
    change a * realOnePole a (feedbackResidual a x y) (y 0 - u) n +
      feedbackResidual a x y n = 0
    rw [ih, hr, mul_zero, zero_add]

/-- A finite recording only requires residual checks before the target sample. -/
theorem trace_bound (ha : |a| < 1) (hM : 0 ≤ M) (n : ℕ)
    (hr : ∀ k < n, |feedbackResidual a x y k| ≤ M) :
    |y n - realOnePole a x u n| ≤
      |onePoleTail a n| * |y 0 - u| + onePoleEnvelope a M := by
  have hb : |y n - realOnePole a x (y 0) n| ≤ onePoleEnvelope a M := by
    rw [trace_error, sub_self]
    apply finite_invariant _ (envelope_balance ha M).le n hr
    rw [abs_zero]
    exact div_nonneg hM (sub_pos.mpr ha).le
  rw [← abs_mul, ← initial_difference a (y 0) u x, add_comm]
  exact (abs_sub_le (y n) (realOnePole a x (y 0) n) (realOnePole a x u n)).trans
    (add_le_add hb le_rfl)

example (hx : ∀ k, |x k| ≤ 1 / 10) (n : ℕ) :
    |realOnePole (4/5) x 0 n| ≤ 1/2 :=
  realOnePole_invariant (by norm_num) hx (by norm_num) n

example : onePoleEnvelope (-4/5) 0 = 0 := by simp [onePoleEnvelope]

example : realOnePole (-1/2) x u 0 - realOnePole (-1/2) x v 0 = u - v := rfl

example : realOnePole (-1/2) x u 3 - realOnePole (-1/2) x v 3 = (-1/8) * (u-v) := by
  rw [initial_difference]
  norm_num [onePoleTail]

example : feedbackResidual (-1/2) (fun _ => 0) (fun k => if k = 1 then 1 else 0) 0 = 1 := by
  norm_num [feedbackResidual]

end WaveLib.Recurrence
