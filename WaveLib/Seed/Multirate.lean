-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.Seed.Sampling

/-!
# Multirate sampling and the price of losing a phase

W001–W010 use the native Sampling operators. The polyphase split is a
bijection for every positive stride. With a peak bound and deterministic
sample errors, we characterize exactly which pointwise error budgets any
decoder can guarantee, even if it sees the entire observation array.
No smoothness, band limitation, causality or stochastic model is assumed.
-/

@[expose] public section
noncomputable section
namespace WaveLib.Sampling

theorem sampleTime_step (T : ℝ) (n : ℕ) :
    sampleTime T (n + 1) - sampleTime T n = T := by
  unfold sampleTime
  push_cast
  ring

theorem sampleTime_strictMono {T : ℝ} (ht : 0 < T) :
    StrictMono (sampleTime T) := by
  intro m n h
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) ht

theorem secondsToIndex_bounds {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (secondsToIndex r t : ℝ) / r ≤ t ∧ t < ((secondsToIndex r t : ℝ) + 1) / r := by
  rw [div_le_iff₀ hr, lt_div_iff₀ hr, mul_comm t r]
  exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

theorem delay_comp (a b : ℕ) (x : ℕ → ℝ) (n : ℕ) :
    delay a (delay b x) n = delay (a + b) x n := by
  by_cases ha : a ≤ n
  · have hb : b ≤ n - a ↔ a + b ≤ n := by omega
    simp only [delay, ite_eq_left ha, hb, Nat.sub_sub]
  · have hab : ¬a + b ≤ n := by omega
    simp only [delay, ite_eq_right ha, ite_eq_right hab]

theorem decimate_comp (a b p q : ℕ) (x : ℕ → ℝ) (n : ℕ) :
    decimate b q (decimate a p x) n = decimate (a * b) (a * q + p) x n := by
  unfold decimate
  rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

theorem decimate_zeroStuff {d : ℕ} (hd : 0 < d) (x : ℕ → ℝ) (n : ℕ) :
    decimate d 0 (zeroStuff d x) n = x n := by
  unfold decimate zeroStuff
  rw [Nat.add_zero, ite_eq_left (dvd_mul_right d n), Nat.mul_div_cancel_left n hd]

/-- Reversing the order is lossless precisely for signals supported on the grid. -/
theorem zeroStuff_decimate_iff (d : ℕ) (x : ℕ → ℝ) :
    zeroStuff d (decimate d 0 x) = x ↔ ∀ n, ¬d ∣ n → x n = 0 := by
  constructor
  · intro h n hn
    have he := congrFun h n
    rw [zeroStuff, ite_eq_right hn] at he
    exact he.symm
  · intro h
    funext n
    by_cases hn : d ∣ n
    · simp only [zeroStuff, ite_eq_left hn, decimate, Nat.add_zero, Nat.mul_div_cancel' hn]
    · rw [zeroStuff, ite_eq_right hn, h n hn]

theorem finiteSample_add {N : ℕ} (x y : ℕ → ℝ) (i : Fin N) :
    finiteSample (fun n => x n + y n) i = finiteSample x i + finiteSample y i := rfl

theorem finiteSample_zeroExtend {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    finiteSample (zeroExtend x) i = x i := by
  unfold finiteSample zeroExtend
  rw [dite_eq_left i.isLt]

theorem zeroExtend_outside {N n : ℕ} (x : Fin N → ℝ) (hn : N ≤ n) :
    zeroExtend x n = 0 :=
  dite_eq_right (Nat.not_lt.mpr hn)

theorem difference_sum (x : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, difference x n = x N - x 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, difference]
    ring

theorem cumulative_step (x : ℕ → ℝ) (N : ℕ) :
    cumulative x (N + 1) - cumulative x N = x N := by
  unfold cumulative
  rw [Finset.sum_range_succ, add_sub_cancel_left]

theorem linearHold_bounds (x : ℕ → ℝ) (n : ℕ) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    min (x n) (x (n+1)) ≤ linearHold x n α ∧
    linearHold x n α ≤ max (x n) (x (n+1)) := by
  unfold linearHold
  rcases le_total (x n) (x (n+1)) with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor <;> nlinarith
  · rw [min_eq_right h, max_eq_left h]
    constructor <;> nlinarith

variable {d : ℕ}

/-- The unique phase containing sample n. -/
def phaseOf (hd : 0 < d) (n : ℕ) : Fin d := ⟨n % d, Nat.mod_lt n hd⟩

theorem phaseOf_index (hd : 0 < d) (p : Fin d) (k : ℕ) :
    phaseOf hd (d * k + p.val) = p := by
  apply Fin.ext
  exact (Nat.mul_add_mod_self_left d k p.val).trans (Nat.mod_eq_of_lt p.isLt)

theorem phase_reassemble (hd : 0 < d) (n : ℕ) :
    d * (n / d) + (phaseOf hd n).val = n := by
  rw [Nat.add_comm]
  exact Nat.mod_add_div n d

/-- Split and interleave are exact inverses, including for arbitrary lane data. -/
def polyphaseEquiv (hd : 0 < d) : (ℕ → ℝ) ≃ (Fin d → ℕ → ℝ) where
  toFun x p := decimate d p.val x
  invFun y n := y (phaseOf hd n) (n / d)
  left_inv x := by
    funext n
    exact congrArg x (phase_reassemble hd n)
  right_inv y := by
    funext p k
    change y (phaseOf hd (d * k + p.val)) ((d * k + p.val) / d) = y p k
    rw [phaseOf_index, Nat.add_comm, Nat.add_mul_div_left _ _ hd,
      Nat.div_eq_of_lt p.isLt, Nat.zero_add]

/-- Missing phases give no constraints. Retained phases have absolute error at most ε. -/
def PhaseData (keep : Fin d → Bool) (B ε : ℝ) (x : ℕ → ℝ) (y : Fin d → ℕ → ℝ) : Prop :=
  (∀ n, |x n| ≤ B) ∧ ∀ p, keep p = true → ∀ k, |y p k - decimate d p.val x k| ≤ ε

/-- Best possible pointwise worst-case absolute error. -/
def phaseRadius (hd : 0 < d) (keep : Fin d → Bool) (B ε : ℝ) (n : ℕ) : ℝ :=
  if keep (phaseOf hd n) then min B ε else B

/-- Use a sample only when it improves on, or ties, the zero estimate. -/
def phaseDecoder (hd : 0 < d) (keep : Fin d → Bool) (B ε : ℝ)
    (y : Fin d → ℕ → ℝ) (n : ℕ) : ℝ :=
  if keep (phaseOf hd n) = true ∧ ε ≤ B then y (phaseOf hd n) (n / d) else 0

theorem phaseDecoder_bound (hd : 0 < d) {keep : Fin d → Bool} {B ε : ℝ}
    {x : ℕ → ℝ} {y : Fin d → ℕ → ℝ} (h : PhaseData keep B ε x y) (n : ℕ) :
    |phaseDecoder hd keep B ε y n - x n| ≤ phaseRadius hd keep B ε n := by
  unfold phaseDecoder phaseRadius
  by_cases hk : keep (phaseOf hd n) = true
  · by_cases he : ε ≤ B
    · have hc : keep (phaseOf hd n) = true ∧ ε ≤ B := ⟨hk, he⟩
      rw [ite_eq_left hc, ite_eq_left hk, min_eq_right he]
      have hobs := h.2 _ hk (n / d)
      rw [decimate, phase_reassemble] at hobs
      exact hobs
    · have hc : ¬ (keep (phaseOf hd n) = true ∧ ε ≤ B) := fun h' => he h'.2
      rw [ite_eq_right hc, ite_eq_left hk, min_eq_left (le_of_not_ge he),
        zero_sub, abs_neg]
      exact h.1 n
  · have hc : ¬ (keep (phaseOf hd n) = true ∧ ε ≤ B) := fun h' => hk h'.1
    rw [ite_eq_right hc, ite_eq_right hk, zero_sub, abs_neg]
    exact h.1 n

/-- Both signs of a single pulse of the claimed radius fit an all-zero observation. -/
theorem phase_pulse (hd : 0 < d) (keep : Fin d → Bool) {B ε : ℝ}
    (hb : 0 ≤ B) (he : 0 ≤ ε) (n : ℕ) {a : ℝ} (ha : |a| ≤ phaseRadius hd keep B ε n) :
    PhaseData keep B ε (fun j => if j = n then a else 0) (fun _ _ => 0) := by
  unfold phaseRadius at ha
  constructor
  · intro j
    change |(if j = n then a else 0)| ≤ B
    by_cases hj : j = n
    · rw [ite_eq_left hj]
      exact ha.trans (by split; exact min_le_left _ _; exact le_rfl)
    · rw [ite_eq_right hj, abs_zero]
      exact hb
  · intro p hp k
    rw [decimate, zero_sub, abs_neg]
    by_cases hj : d * k + p.val = n
    · have hk : keep (phaseOf hd n) = true := by rw [← hj, phaseOf_index, hp]
      rw [ite_eq_left hk] at ha
      rw [ite_eq_left hj]
      exact ha.trans (min_le_right _ _)
    · rw [ite_eq_right hj, abs_zero]
      exact he

/-- Sharp simultaneous minimax theorem. A single decoder meets every feasible
budget. Necessity holds even for arbitrary nonlinear, noncausal decoders. -/
theorem phase_minimax_iff (hd : 0 < d) (keep : Fin d → Bool) {B ε : ℝ}
    (hb : 0 ≤ B) (he : 0 ≤ ε) (budget : ℕ → ℝ) :
    (∃ D : (Fin d → ℕ → ℝ) → ℕ → ℝ, ∀ x y, PhaseData keep B ε x y →
      ∀ n, |D y n - x n| ≤ budget n) ↔
    ∀ n, phaseRadius hd keep B ε n ≤ budget n := by
  constructor
  · rintro ⟨D, hD⟩ n
    let r := phaseRadius hd keep B ε n
    have hr : 0 ≤ r := by
      unfold r phaseRadius
      split
      · exact le_min hb he
      · exact hb
    have hp := phase_pulse hd keep hb he n (a := r) (abs_of_nonneg hr).le
    have hm := phase_pulse hd keep hb he n (a := -r) (by rw [abs_neg, abs_of_nonneg hr])
    have h₁ := (abs_le.mp (hD _ _ hp n)).1
    have h₂ := (abs_le.mp (hD _ _ hm n)).2
    rw [ite_eq_left rfl] at h₁ h₂
    change r ≤ budget n
    linarith
  · intro h
    exact ⟨phaseDecoder hd keep B ε, fun _ _ hx n =>
      (phaseDecoder_bound hd hx n).trans (h n)⟩

/-- For nonzero peak allowance, a noiseless phase bank permits zero worst-case
error precisely when every phase survives. -/
theorem phase_lossless_iff (hd : 0 < d) (keep : Fin d → Bool) {B : ℝ} (hb : 0 < B) :
    (∃ D : (Fin d → ℕ → ℝ) → ℕ → ℝ, ∀ x y, PhaseData keep B 0 x y →
      ∀ n, |D y n - x n| ≤ 0) ↔ ∀ p, keep p = true := by
  rw [phase_minimax_iff hd keep hb.le (le_refl 0) (fun _ => 0)]
  constructor
  · intro h p
    by_contra hk
    have hp := h (d * 0 + p.val)
    rw [phaseRadius, phaseOf_index, ite_eq_right hk] at hp
    exact hb.not_ge hp
  · intro h n
    rw [phaseRadius, ite_eq_left (h _), min_eq_right hb.le]

/-! ## Exact boundary regressions -/

example : sampleTime (1/4) 0 = 0 ∧ sampleTime (1/4) 1 = 1/4 ∧
    sampleTime (1/4) 4 = 1 := by norm_num [sampleTime]

example : secondsToIndex 3 (-1/2) = -2 := by
  unfold secondsToIndex
  apply Int.floor_eq_iff.mpr
  norm_num

example (x : ℕ → ℝ) (n : ℕ) :
    delay 2 x 1 = 0 ∧ delay 2 x 2 = x 0 ∧ delay 0 x n = x n := by
  norm_num [delay]

example (x : ℕ → ℝ) (n : ℕ) :
    decimate 3 2 (decimate 2 1 x) n = decimate 6 5 x n :=
  decimate_comp 2 3 1 2 x n

example (x : ℕ → ℝ) :
    decimate 2 0 (zeroStuff 2 x) 3 = x 3 ∧ zeroStuff 2 x 3 = 0 :=
  ⟨decimate_zeroStuff (by decide) x 3, ite_eq_right (by decide : ¬2 ∣ 3)⟩

example (i : Fin 0) (x y : ℕ → ℝ) :
    finiteSample (fun n => x n + y n) i = finiteSample x i + finiteSample y i :=
  Fin.elim0 i

example (x : ℕ → ℝ) : finiteSample x (0 : Fin 1) = x 0 := rfl

example (x : Fin 0 → ℝ) (n : ℕ) : zeroExtend x n = 0 :=
  zeroExtend_outside x (Nat.zero_le _)

example (x : Fin 2 → ℝ) : zeroExtend x 1 = x 1 ∧ zeroExtend x 2 = 0 :=
  ⟨finiteSample_zeroExtend x 1, zeroExtend_outside x le_rfl⟩

example : ∑ n ∈ Finset.range 4, difference (fun j => (j : ℝ) / 2) n = 2 := by
  rw [difference_sum]
  norm_num

example (x : ℕ → ℝ) : cumulative x 0 = 0 ∧ cumulative x 1 = x 0 ∧
    cumulative x 2 = x 0 + x 1 := by
  simp [cumulative, Finset.sum_range_succ]

example (x : ℕ → ℝ) (n : ℕ) :
    linearHold x n 0 = x n ∧ linearHold x n 1 = x (n+1) ∧
    linearHold x n (1/2) = (x n + x (n+1))/2 := by
  simp [linearHold]
  ring

example : phaseRadius (d := 2) (by decide) (fun p => p == 0) 3 (1/4) 4 = 1/4 ∧
    phaseRadius (d := 2) (by decide) (fun p => p == 0) 3 (1/4) 5 = 3 := by
  change min (3 : ℝ) (1/4) = 1/4 ∧ (3 : ℝ) = 3
  exact ⟨min_eq_right (by norm_num), rfl⟩

end WaveLib.Sampling
