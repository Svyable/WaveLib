-- SPDX-License-Identifier: 0BSD
module
public import Mathlib


/-!
# Dyadic Haar analysis and optimal hard thresholding

A depth-n block contains 2^n samples in left-to-right order. We store the
average at the root and the half-difference at each internal node. This
convention avoids square roots. A detail at depth k below the root has
weight 2^(-k) in mean square, and in the sparsity cost used below.
-/
@[expose] public noncomputable section
namespace WaveLib.Haar

inductive Block : ℕ → Type where
  | leaf (value : ℝ) : Block 0
  | join {n : ℕ} (left right : Block n) : Block (n + 1)

inductive Details : ℕ → Type where
  | empty : Details 0
  | fork {n : ℕ} (value : ℝ) (left right : Details n) : Details (n + 1)

variable {n : ℕ}

def mean : {m : ℕ} → Block m → ℝ
  | _, .leaf x => x
  | _, .join l r => (mean l + mean r) / 2

def analyze : {m : ℕ} → Block m → Details m
  | _, .leaf _ => .empty
  | _, .join l r => .fork ((mean l - mean r) / 2) (analyze l) (analyze r)

def synthesize : {m : ℕ} → ℝ → Details m → Block m
  | _, a, .empty => .leaf a
  | _, a, .fork h l r => .join (synthesize (a + h) l) (synthesize (a - h) r)

/-- Perfect reconstruction for every dyadic depth. -/
theorem reconstruct (x : Block n) : synthesize (mean x) (analyze x) = x := by
  induction x with
  | leaf => rfl
  | join l r hl hr =>
    rw [mean, analyze, synthesize,
      show (mean l + mean r) / 2 + (mean l - mean r) / 2 = mean l by ring,
      show (mean l + mean r) / 2 - (mean l - mean r) / 2 = mean r by ring,
      hl, hr]

/-- The converse matters for sharpness. Every coefficient tree is realizable. -/
theorem realize (a : ℝ) (d : Details n) :
    mean (synthesize a d) = a ∧ analyze (synthesize a d) = d := by
  induction d generalizing a with
  | empty => exact ⟨rfl, rfl⟩
  | fork h l r hl hr =>
    obtain ⟨ul, vl⟩ := hl (a + h)
    obtain ⟨ur, vr⟩ := hr (a - h)
    constructor
    · rw [synthesize, mean, ul, ur]
      ring
    · rw [synthesize, analyze, ul, ur, vl, vr, show (a + h - (a - h)) / 2 = h by ring]

/-- Mean squared sample discrepancy. -/
def mse : {m : ℕ} → Block m → Block m → ℝ
  | _, .leaf a, .leaf b => (a - b) ^ 2
  | _, .join l r, .join s t => (mse l s + mse r t) / 2

def detailError : {m : ℕ} → Details m → Details m → ℝ
  | _, .empty, .empty => 0
  | _, .fork x l r, .fork y s t =>
    (x - y) ^ 2 + (detailError l s + detailError r t) / 2

/-- Parseval for a pair of blocks, including the coarse residual. -/
theorem parseval (x : Block n) : ∀ y : Block n,
    mse x y = (mean x - mean y) ^ 2 + detailError (analyze x) (analyze y) := by
  induction x with
  | leaf a =>
    intro y
    cases y
    simp [mse, mean, analyze, detailError]
  | join l r hl hr =>
    intro y
    cases y with
    | join s t =>
      rw [mse, hl s, hr t, mean, mean, analyze, analyze, detailError]
      ring

def energy : {m : ℕ} → Block m → ℝ
  | _, .leaf x => x ^ 2
  | _, .join l r => (energy l + energy r) / 2

def detailEnergy : {m : ℕ} → Details m → ℝ
  | _, .empty => 0
  | _, .fork x l r => x ^ 2 + (detailEnergy l + detailEnergy r) / 2

theorem energy_split (x : Block n) :
    energy x = mean x ^ 2 + detailEnergy (analyze x) := by
  induction x with
  | leaf => simp [energy, mean, analyze, detailEnergy]
  | join l r hl hr =>
    rw [energy, hl, hr, mean, analyze, detailEnergy]
    ring

/-- At a tie, prefer dropping the detail. -/
def hard (τ x : ℝ) : ℝ := if |x| ≤ τ then 0 else x

def prune (τ : ℝ) : {m : ℕ} → Details m → Details m
  | _, .empty => .empty
  | _, .fork x l r => .fork (hard τ x) (prune τ l) (prune τ r)

def compress (τ : ℝ) (x : Block n) : Block n := synthesize (mean x) (prune τ (analyze x))

theorem compress_mean (τ : ℝ) (x : Block n) : mean (compress τ x) = mean x :=
  (realize (mean x) (prune τ (analyze x))).1

theorem compress_details (τ : ℝ) (x : Block n) :
    analyze (compress τ x) = prune τ (analyze x) :=
  (realize (mean x) (prune τ (analyze x))).2

theorem compress_mse (τ : ℝ) (x : Block n) :
    mse x (compress τ x) = detailError (analyze x) (prune τ (analyze x)) := by
  rw [parseval, compress_mean, compress_details, sub_self]
  ring

theorem discarded (τ : ℝ) (d : Details n) :
    detailEnergy d = detailEnergy (prune τ d) + detailError d (prune τ d) := by
  induction d with
  | empty => simp [prune, detailEnergy, detailError]
  | fork h l r hl hr =>
    rw [prune, detailEnergy, detailEnergy, detailError, hl, hr]
    unfold hard
    split <;> ring

/-- Every unit of lost energy is accounted for by the reconstruction error. -/
theorem compress_energy (τ : ℝ) (x : Block n) :
    energy x = energy (compress τ x) + mse x (compress τ x) := by
  rw [energy_split x, energy_split (compress τ x), compress_mean, compress_details,
    compress_mse, discarded τ (analyze x)]
  ring

theorem hard_error (τ x : ℝ) : (x - hard τ x) ^ 2 ≤ τ ^ 2 := by
  unfold hard
  split
  · rename_i h
    rw [sub_zero]
    exact sq_le_sq.mpr (h.trans (le_abs_self _))
  · rw [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact sq_nonneg _

theorem prune_bound (τ : ℝ) (d : Details n) :
    detailError d (prune τ d) ≤ (n : ℝ) * τ ^ 2 := by
  induction d with
  | empty => simp [prune, detailError]
  | fork h l r hl hr =>
    rw [prune, detailError, Nat.cast_succ]
    linarith [hard_error τ h]

theorem compress_bound (τ : ℝ) (x : Block n) :
    mse x (compress τ x) ≤ (n : ℝ) * τ ^ 2 := by
  rw [compress_mse]
  exact prune_bound _ _

/-- A coefficient at the threshold on every scale simultaneously. -/
def saturated (τ : ℝ) : (m : ℕ) → Details m
  | 0 => .empty
  | m + 1 => .fork τ (saturated τ m) (saturated τ m)

theorem saturated_error {τ : ℝ} (ht : 0 ≤ τ) (m : ℕ) :
    detailError (saturated τ m) (prune τ (saturated τ m)) = (m : ℝ) * τ ^ 2 := by
  induction m with
  | zero => simp [saturated, prune, detailError]
  | succ m ih =>
    have h : hard τ τ = 0 := by simp [hard, abs_of_nonneg ht]
    rw [saturated, prune, detailError, h, ih, Nat.cast_succ]
    ring

/-- The depth-linear worst-case mean-square error is attained for any fixed DC. -/
theorem compress_sharp {τ : ℝ} (ht : 0 ≤ τ) (m : ℕ) (a : ℝ) :
    ∃ x : Block m, mean x = a ∧ mse x (compress τ x) = (m : ℝ) * τ ^ 2 := by
  obtain ⟨hm, hd⟩ := realize a (saturated τ m)
  refine ⟨synthesize a (saturated τ m), hm, ?_⟩
  rw [compress_mse, hd, saturated_error ht]

def active (x : ℝ) : ℝ := if x = 0 then 0 else 1

/-- Average number of retained details along a uniformly chosen leaf path. -/
def cost : {m : ℕ} → Details m → ℝ
  | _, .empty => 0
  | _, .fork x l r => active x + (cost l + cost r) / 2

theorem hard_optimal {τ : ℝ} (ht : 0 ≤ τ) (x y : ℝ) :
    (x - hard τ x) ^ 2 + τ ^ 2 * active (hard τ x) ≤ (x - y) ^ 2 + τ ^ 2 * active y := by
  by_cases h : |x| ≤ τ
  · have he : x ^ 2 ≤ τ ^ 2 := sq_le_sq.mpr (h.trans (le_abs_self _))
    by_cases hy : y = 0
    · simp [hard, h, hy]
    · rw [hard, ite_eq_left h, active, ite_eq_left rfl, active, ite_eq_right hy]
      linarith [sq_nonneg (x - y)]
  · have hx : x ≠ 0 := fun hz => h (by rw [hz, abs_zero]; exact ht)
    have he : τ ^ 2 ≤ x ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg ht]; exact (lt_of_not_ge h).le)
    rw [hard, ite_eq_right h, active, ite_eq_right hx]
    by_cases hy : y = 0
    · rw [hy, active, ite_eq_left rfl]
      linarith
    · rw [active, ite_eq_right hy]
      linarith [sq_nonneg (x - y)]

theorem prune_optimal {τ : ℝ} (ht : 0 ≤ τ) (d : Details n) : ∀ e : Details n,
    detailError d (prune τ d) + τ ^ 2 * cost (prune τ d) ≤
      detailError d e + τ ^ 2 * cost e := by
  induction d with
  | empty =>
    intro e
    cases e
    exact le_rfl
  | fork x l r hl hr =>
    intro e
    cases e with
    | fork y s t =>
      rw [prune, detailError, detailError, cost, cost]
      linarith [hard_optimal ht x y, hl s, hr t]

/-- Global optimum over all candidate reconstructions, even with free coarse value. -/
theorem compress_optimal {τ : ℝ} (ht : 0 ≤ τ) (x y : Block n) :
    mse x (compress τ x) + τ ^ 2 * cost (analyze (compress τ x)) ≤
      mse x y + τ ^ 2 * cost (analyze y) := by
  rw [compress_mse, compress_details, parseval x y]
  linarith [prune_optimal ht (analyze x) (analyze y), sq_nonneg (mean x - mean y)]

theorem tie_pair :
    compress 1 (.join (.leaf 3) (.leaf 1)) = .join (.leaf 2) (.leaf 2) := by
  norm_num [compress, mean, analyze, prune, hard, synthesize]

theorem four_sample_error :
    mse (synthesize 0 (saturated 2 2)) (compress 2 (synthesize 0 (saturated 2 2))) = 8 := by
  rw [compress_mse, (realize 0 (saturated 2 2)).2, saturated_error (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

end WaveLib.Haar
