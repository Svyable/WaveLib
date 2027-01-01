/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: 0BSD
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import WaveLib.Sampling.Unwrap

/-! # How fast wrapped readings lose turns above the noise limit

`WaveLib.Sampling.Unwrap` shows that a signal of step at most `S`, read modulo a period `P` with
error at most `ε`, can be followed for ever if and only if `2 * S + 4 * ε < P`. This file gives the
exact speed at which the best decoder loses it otherwise. Let `bestError P S ε n` be the least
worst-case error of any decoder for the change up to sample `n`.

* `bestError_mem_Icc`: for `4 * ε < P` let `q` be the first `k ≥ 1` for which the fractional part of
  `k * (2 * S / P)` is less than `1 - 4 * ε / P`, and let `p = ⌊q * (2 * S / P)⌋`. Then
  `n * (P * p / (2 * q)) ≤ bestError P S ε n ≤ n * (P * p / (2 * q)) + P / 2` at every sample.
* `tendsto_bestError_div`: the error per sample tends to `P * p / (2 * q)`. So turns are lost at a
  rational rate, which is constant on ranges of `S` and jumps between them.
* `exists_isLeast_firstClear`: such a `q` exists. `floor_eq_zero_iff`: the rate is zero exactly
  below the noise limit.
* `isLeast_error_of_period_le`: for `P ≤ 4 * ε` the readings say nothing, and `n * S` is the exact
  best worst-case error.

The proof compares two signals with the same readings. Their difference, in periods, stays within
`w = 2 * ε / P` of the integers and moves by at most `s = 2 * S / P`. The furthest it can go is given
by iterating `slipMap s w`, a monotone map of degree one, and the rate is its translation number
(`translationNumber_slipMap`). Rotations truncated on an interval are classical in circle dynamics;
translation numbers are Mathlib's `CircleDeg1Lift`, due to H. Poincaré.
-/

@[expose] public section

noncomputable section

open Filter Finset Topology

namespace WaveLib.Sampling

/-! ### The truncated rotation -/

section SlipMap

variable {s w u v e : ℝ} {m : ℤ} {n q : ℕ}

/-- Climb by `s`, or up to the last point within `w` of an integer that `s` can reach. -/
def slipMap (s w : ℝ) : CircleDeg1Lift where
  toFun u := min (u + s) (⌊u + s + w⌋ + w)
  monotone' u v h := by
    have h₁ : ((⌊u + s + w⌋ : ℤ) : ℝ) ≤ (⌊v + s + w⌋ : ℤ) := by
      exact_mod_cast Int.floor_mono (by linarith)
    exact min_le_min (by linarith) (by linarith)
  map_add_one' u := by
    have h₁ : ⌊u + 1 + s + w⌋ = ⌊u + s + w⌋ + 1 := by
      rw [show u + 1 + s + w = u + s + w + 1 by ring, Int.floor_add_one]
    change min (u + 1 + s) ((⌊u + 1 + s + w⌋ : ℤ) + w) = min (u + s) ((⌊u + s + w⌋ : ℤ) + w) + 1
    rw [h₁, ← min_add_add_right, Int.cast_add, Int.cast_one]
    congr 1 <;> ring

theorem slipMap_apply (s w u : ℝ) : slipMap s w u = min (u + s) (⌊u + s + w⌋ + w) := rfl

theorem slipMap_le (s w u : ℝ) : slipMap s w u ≤ u + s := min_le_left _ _

/-- Nothing near an integer and within reach lies beyond `slipMap`. -/
theorem le_slipMap (h : e ≤ v + s) (he : |e - m| ≤ w) : e ≤ slipMap s w v := by
  have h₁ := abs_le.mp he
  have h₂ : (m : ℝ) ≤ (⌊v + s + w⌋ : ℤ) := by exact_mod_cast Int.le_floor.mpr (by linarith)
  exact le_min h (by linarith)

theorem exists_abs_slipMap_sub_le (hw : 0 ≤ w) (u : ℝ) : ∃ m : ℤ, |slipMap s w u - m| ≤ w := by
  refine ⟨⌊u + s + w⌋, abs_le.mpr ⟨?_, ?_⟩⟩
  · have h₁ := Int.floor_le (u + s + w)
    have h₂ : (⌊u + s + w⌋ : ℝ) - w ≤ slipMap s w u := le_min (by linarith) (by linarith)
    linarith
  · have h₁ : slipMap s w u ≤ ⌊u + s + w⌋ + w := min_le_right _ _
    linarith

/-- A sequence of steps at most `s` that stays near the integers is dominated by the iterates. -/
theorem le_slipMap_pow {d : ℕ → ℝ} (hd : ∀ k, d (k + 1) ≤ d k + s)
    (hd' : ∀ k, ∃ m : ℤ, |d k - m| ≤ w) (n : ℕ) : d n ≤ (slipMap s w ^ n) (d 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨m, hm⟩ := hd' (n + 1)
    rw [pow_succ', CircleDeg1Lift.mul_apply]
    exact (le_slipMap (hd n) hm).trans ((slipMap s w).monotone ih)

/-- Until a multiple of `s` falls in the gap, nothing is truncated. -/
theorem slipMap_pow_apply_of_lt (hq : ∀ k, 0 < k → k < q → 1 - 2 * w ≤ Int.fract (k * s)) :
    ∀ k < q, (slipMap s w ^ k) w = w + k * s := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    have h₁ := hq (k + 1) k.succ_pos hk
    have h₂ := Int.fract_add_floor (((k + 1 : ℕ) : ℝ) * s)
    have h₃ := Int.fract_lt_one (((k + 1 : ℕ) : ℝ) * s)
    have h₄ : ((⌊((k + 1 : ℕ) : ℝ) * s⌋ + 1 : ℤ) : ℝ) ≤ (⌊w + k * s + s + w⌋ : ℤ) := by
      refine Int.cast_le.mpr (Int.le_floor.mpr ?_)
      push_cast at h₁ h₂ ⊢
      linarith
    rw [pow_succ', CircleDeg1Lift.mul_apply, ih (k.lt_succ_self.trans hk), slipMap_apply,
      min_eq_left]
    · push_cast
      ring
    · push_cast at h₂ h₃ h₄ ⊢
      linarith

/-- The first multiple of `s` in the gap closes the orbit of the band edge `w`. -/
theorem slipMap_pow_apply_eq (hw : 0 ≤ w)
    (hq : IsLeast {k : ℕ | 0 < k ∧ Int.fract (k * s) < 1 - 2 * w} q) :
    (slipMap s w ^ q) w = w + ⌊q * s⌋ := by
  have hlt : ∀ k, 0 < k → k < q → 1 - 2 * w ≤ Int.fract (k * s) := fun k hk hkq =>
    not_lt.mp fun h => hkq.not_ge (hq.2 ⟨hk, h⟩)
  obtain ⟨⟨hq₀, hq₁⟩, -⟩ := hq
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq₀.ne'
  have h₁ := Int.fract_add_floor (((k + 1 : ℕ) : ℝ) * s)
  have h₂ := Int.fract_nonneg (((k + 1 : ℕ) : ℝ) * s)
  have h₃ : ⌊w + k * s + s + w⌋ = ⌊((k + 1 : ℕ) : ℝ) * s⌋ := by
    refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩ <;> push_cast at hq₁ h₁ h₂ ⊢ <;> linarith
  rw [Nat.succ_eq_add_one, pow_succ', CircleDeg1Lift.mul_apply,
    slipMap_pow_apply_of_lt hlt k k.lt_succ_self, slipMap_apply, h₃, min_eq_right, add_comm]
  push_cast at h₁ h₂ ⊢
  linarith

/-- The translation number of the truncated rotation, in closed form. -/
theorem translationNumber_slipMap (hw : 0 ≤ w)
    (hq : IsLeast {k : ℕ | 0 < k ∧ Int.fract (k * s) < 1 - 2 * w} q) :
    (slipMap s w).translationNumber = ⌊q * s⌋ / q :=
  (slipMap s w).translationNumber_of_map_pow_eq_add_int (slipMap_pow_apply_eq hw hq) hq.1.1

/-- Some point of a periodic orbit moves, in `n` steps, at least at the average speed. -/
theorem exists_add_le_pow_apply {f : CircleDeg1Lift} {x : ℝ} {p : ℤ} (hq : 0 < q)
    (h : (f ^ q) x = x + p) (n : ℕ) :
    ∃ j, (f ^ j) x + n * (p / q) ≤ (f ^ n) ((f ^ j) x) := by
  by_contra! hlt
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  let a : ℕ → ℝ := fun j => (f ^ j) x
  have ha : ∀ i j, (f ^ i) (a j) = a (i + j) := fun i j => by
    simp only [a, pow_add, CircleDeg1Lift.mul_apply]
  have hper : ∀ i, a (q + i) = a i + p := fun i => by
    rw [add_comm, ← ha]
    change (f ^ i) ((f ^ q) x) = _
    rw [h, CircleDeg1Lift.map_add_int]
  have h₁ : ∑ j ∈ range q, a (n + j) < ∑ j ∈ range q, (a j + n * (p / q)) :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hq.ne') fun j _ => by
      rw [← ha]
      exact hlt j
  have h₂ : ∑ j ∈ range (n + q), a j = ∑ j ∈ range (q + n), a j := by rw [add_comm]
  rw [sum_range_add, sum_range_add, sum_congr rfl fun i _ => hper i] at h₂
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at h₁ h₂
  have h₃ : (q : ℝ) * (n * (p / q)) = n * p := by field_simp
  linarith

/-- Multiples of any real number have arbitrarily small fractional parts. -/
theorem exists_fract_mul_lt {c : ℝ} (hc : 0 < c) (s : ℝ) :
    ∃ k : ℕ, 0 < k ∧ Int.fract (k * s) < c := by
  have key : ∀ (x : ℝ) (m : ℤ), m ≤ x → x < m + c → Int.fract x < c := fun x m h₁ h₂ => by
    have h₃ : (m : ℝ) ≤ (⌊x⌋ : ℤ) := by exact_mod_cast Int.le_floor.mpr h₁
    linarith [Int.fract_add_floor x]
  rcases le_or_gt 1 c with h1 | h1
  · exact ⟨1, one_pos, (Int.fract_lt_one _).trans_le h1⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hc
  obtain ⟨k, hk, -, hks⟩ := Real.exists_nat_abs_mul_sub_round_le s N.succ_pos
  have hsmall : |k * s - round (k * s)| < c := by
    refine hks.trans_lt (lt_of_le_of_lt ?_ hN)
    exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  generalize round (k * s) = m at hsmall
  have h₁ := abs_lt.mp hsmall
  rcases le_or_gt (m : ℝ) (k * s) with hm | hm
  · exact ⟨k, hk, key _ m hm (by linarith)⟩
  · have hδ : 0 < m - k * s := by linarith
    have h₂ := Nat.lt_floor_add_one ((1 - c) / (m - k * s))
    have h₃ := Nat.floor_le (div_nonneg (by linarith : 0 ≤ 1 - c) hδ.le)
    generalize ⌊(1 - c) / (m - k * s)⌋₊ = j at h₂ h₃
    rw [div_lt_iff₀ hδ] at h₂
    rw [le_div_iff₀ hδ] at h₃
    refine ⟨(j + 1) * k, by positivity, key _ ((j + 1) * m - 1) ?_ ?_⟩ <;> push_cast <;> linarith

end SlipMap

/-! ### Decoders and pairs of signals with the same readings -/

variable {P S ε C : ℝ} {n q : ℕ}

/-- Some decoder is right within `C` at sample `n` if and only if the changes of two signals with the
same readings never differ by more than `2 * C`. -/
theorem exists_recoversWithin_iff :
    (∃ D, RecoversWithin P S ε n D C) ↔ ∀ x x' y, SlewWithin x S → SlewWithin x' S →
      ReadsWithin P x y ε → ReadsWithin P x' y ε → x n - x 0 - (x' n - x' 0) ≤ 2 * C := by
  refine ⟨fun ⟨D, hD⟩ x x' y hx hx' hy hy' => hD.sub_le hx hx' hy hy', fun h => ?_⟩
  let V : (ℕ → AddCircle P) → Set ℝ := fun y =>
    {v | ∃ x, SlewWithin x S ∧ ReadsWithin P x y ε ∧ x n - x 0 = v}
  refine ⟨fun y => sInf (V y) + C, fun x y hx hy => ?_⟩
  have hlow : x n - x 0 - 2 * C ∈ lowerBounds (V y) := by
    rintro _ ⟨x', hx', hy', rfl⟩
    linarith [h x x' y hx hx' hy hy']
  have hmem : x n - x 0 ∈ V y := ⟨x, hx, hy, rfl⟩
  have h₁ := csInf_le ⟨_, hlow⟩ hmem
  have h₂ := le_csInf ⟨_, hmem⟩ hlow
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A sequence near the integers, in periods, is the difference of two signals with the same
readings, so it limits every decoder. -/
theorem RecoversWithin.mul_sub_le {D : (ℕ → AddCircle P) → ℝ} (h : RecoversWithin P S ε n D C)
    (hP : 0 < P) {d : ℕ → ℝ} (hd : ∀ k, |d (k + 1) - d k| ≤ 2 * S / P)
    (hd' : ∀ k, ∃ m : ℤ, |d k - m| ≤ 2 * ε / P) : P * (d n - d 0) ≤ 2 * C := by
  choose m hm using hd'
  have hstep : ∀ k, -(2 * S) ≤ P * (d (k + 1) - d k) ∧ P * (d (k + 1) - d k) ≤ 2 * S := fun k => by
    have h₁ := abs_le.mp (hd k)
    have h₂ : P * (2 * S / P) = 2 * S := by field_simp
    constructor <;> nlinarith [h₁.1, h₁.2]
  have hnear : ∀ k, -(2 * ε) ≤ P * (d k - m k) ∧ P * (d k - m k) ≤ 2 * ε := fun k => by
    have h₁ := abs_le.mp (hm k)
    have h₂ : P * (2 * ε / P) = 2 * ε := by field_simp
    constructor <;> nlinarith [h₁.1, h₁.2]
  have hx : SlewWithin (fun k => P * d k / 2) S := fun k => by
    change |P * d (k + 1) / 2 - P * d k / 2| ≤ S
    exact abs_le.mpr ⟨by linarith [hstep k], by linarith [hstep k]⟩
  have hx' : SlewWithin (fun k => -(P * d k / 2)) S := fun k => by
    change |-(P * d (k + 1) / 2) - -(P * d k / 2)| ≤ S
    exact abs_le.mpr ⟨by linarith [hstep k], by linarith [hstep k]⟩
  let y : ℕ → AddCircle P := fun k => ((P * m k / 2 : ℝ) : AddCircle P)
  have hy : ReadsWithin P (fun k => P * d k / 2) y ε := fun k =>
    (norm_coe_sub_coe_le _ _).trans
      (abs_le.mpr ⟨by linarith [hnear k], by linarith [hnear k]⟩)
  have hy' : ReadsWithin P (fun k => -(P * d k / 2)) y ε := fun k => by
    -- The other signal is read a whole number of turns away.
    have hturn : y k = ((-(P * m k / 2) : ℝ) : AddCircle P) := by
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      exact ⟨m k, by rw [zsmul_eq_mul]; ring⟩
    rw [hturn]
    exact (norm_coe_sub_coe_le _ _).trans
      (abs_le.mpr ⟨by linarith [hnear k], by linarith [hnear k]⟩)
  have := h.sub_le hx hx' hy hy'
  simp only at this
  linarith

/-- The difference of two signals with the same readings stays near the multiples of the period. -/
theorem exists_abs_sub_div_sub_le (hP : 0 < P) {x x' : ℕ → ℝ} {y : ℕ → AddCircle P}
    (hy : ReadsWithin P x y ε) (hy' : ReadsWithin P x' y ε) (k : ℕ) :
    ∃ m : ℤ, |(x k - x' k) / P - m| ≤ 2 * ε / P := by
  have h₁ : ‖((x k - x' k : ℝ) : AddCircle P)‖ ≤ 2 * ε := by
    have h₂ := norm_sub_le (y k - (x' k : AddCircle P)) (y k - (x k : AddCircle P))
    rw [sub_sub_sub_cancel_left, ← AddCircle.coe_sub] at h₂
    linarith [hy k, hy' k]
  rw [AddCircle.norm_eq] at h₁
  refine ⟨round (P⁻¹ * (x k - x' k)), ?_⟩
  rw [le_div_iff₀ hP, ← abs_of_pos hP, ← abs_mul, abs_of_pos hP, sub_mul, div_mul_cancel₀ _ hP.ne']
  exact h₁

/-! ### The best worst-case error -/

/-- The least worst-case error, over all decoders, for the change between samples `0` and `n`. -/
def bestError (P S ε : ℝ) (n : ℕ) : ℝ :=
  sInf {C | ∃ D, RecoversWithin P S ε n D C}

theorem bddBelow_error (hS : 0 ≤ S) (hε : 0 ≤ ε) :
    BddBelow {C | ∃ D, RecoversWithin P S ε n D C} :=
  ⟨_, fun _ ⟨_, hD⟩ => min_le_error hS hε hD⟩

/-- The best worst-case error is attained by some decoder. -/
theorem isLeast_bestError (hS : 0 ≤ S) (hε : 0 ≤ ε) :
    IsLeast {C | ∃ D, RecoversWithin P S ε n D C} (bestError P S ε n) := by
  refine ⟨exists_recoversWithin_iff.mpr fun x x' y hx hx' hy hy' => ?_,
    fun C hC => csInf_le (bddBelow_error hS hε) hC⟩
  have hne : {C | ∃ D, RecoversWithin P S ε n D C}.Nonempty :=
    ⟨n * S, fun _ => 0, fun x y hx _ => by simpa [abs_sub_comm] using abs_sub_steps hx 0 n⟩
  have := le_csInf hne fun C ⟨D, hD⟩ =>
    (div_le_iff₀' two_pos).mpr (hD.sub_le hx hx' hy hy')
  exact (div_le_iff₀' two_pos).mp this

/-- Below `P = 4 * ε` a first multiple of the step with a small enough fractional part exists. -/
theorem exists_isLeast_firstClear (hP : 0 < P) (h : 4 * ε < P) (S : ℝ) :
    ∃ q, IsLeast {k : ℕ | 0 < k ∧ Int.fract (k * (2 * S / P)) < 1 - 4 * ε / P} q := by
  have hc : 0 < 1 - 4 * ε / P := sub_pos.mpr ((div_lt_one hP).mpr h)
  exact ⟨_, isLeast_csInf (exists_fract_mul_lt hc (2 * S / P))⟩

/-- **The rate at which turns are lost.** Let `q` be the first `k ≥ 1` for which `k` steps of size
`2 * S` overshoot a multiple of the period `P` by less than `P - 4 * ε`, and `p` that multiple. Then
at every sample `n` the best worst-case error is between `n * (P * p / (2 * q))` and
`n * (P * p / (2 * q)) + P / 2`. -/
theorem bestError_mem_Icc (hP : 0 < P) (hS : 0 ≤ S) (hε : 0 ≤ ε)
    (hq : IsLeast {k : ℕ | 0 < k ∧ Int.fract (k * (2 * S / P)) < 1 - 4 * ε / P} q) (n : ℕ) :
    bestError P S ε n ∈ Set.Icc (n * (P * ⌊q * (2 * S / P)⌋ / (2 * q)))
      (n * (P * ⌊q * (2 * S / P)⌋ / (2 * q)) + P / 2) := by
  have hw : 0 ≤ 2 * ε / P := by positivity
  have hs : 0 ≤ 2 * S / P := by positivity
  have hq' : IsLeast {k : ℕ | 0 < k ∧ Int.fract (k * (2 * S / P)) < 1 - 2 * (2 * ε / P)} q := by
    rwa [show 2 * (2 * ε / P) = 4 * ε / P by ring]
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast hq.1.1
  constructor
  · obtain ⟨D, hD⟩ := (isLeast_bestError (P := P) (n := n) hS hε).1
    obtain ⟨j, hj⟩ := exists_add_le_pow_apply hq.1.1 (slipMap_pow_apply_eq hw hq') n
    let f := slipMap (2 * S / P) (2 * ε / P)
    have hnear : ∀ i, ∃ m : ℤ, |(f ^ i) (2 * ε / P) - m| ≤ 2 * ε / P := fun i => by
      cases i with
      | zero => exact ⟨0, by simp [abs_of_nonneg hw]⟩
      | succ i =>
        rw [pow_succ', CircleDeg1Lift.mul_apply]
        exact exists_abs_slipMap_sub_le hw _
    have hcomp : ∀ k, (f ^ k) ((f ^ j) (2 * ε / P)) = (f ^ (k + j)) (2 * ε / P) := fun k => by
      rw [pow_add, CircleDeg1Lift.mul_apply]
    have := hD.mul_sub_le hP (d := fun k => (f ^ k) ((f ^ j) (2 * ε / P))) (fun k => ?_) fun k => by
      simpa only [hcomp] using hnear (k + j)
    · simp only [pow_zero, CircleDeg1Lift.coe_one, id_eq] at this
      have h₁ : n * (⌊q * (2 * S / P)⌋ / q : ℝ)
          ≤ (f ^ n) ((f ^ j) (2 * ε / P)) - (f ^ j) (2 * ε / P) := by
        have hj' : (f ^ j) (2 * ε / P) + n * (⌊q * (2 * S / P)⌋ / q : ℝ)
          ≤ (f ^ n) ((f ^ j) (2 * ε / P)) := hj
        linarith
      have h₂ := (mul_le_mul_of_nonneg_left h₁ hP.le).trans this
      have h₃ : n * (P * ⌊q * (2 * S / P)⌋ / (2 * q) : ℝ)
          = P * (n * (⌊q * (2 * S / P)⌋ / q)) / 2 := by ring
      rw [h₃]
      linarith
    · obtain ⟨m, hm⟩ := hnear (k + j)
      rw [pow_succ', CircleDeg1Lift.mul_apply, hcomp]
      have h₁ : f ((f ^ (k + j)) (2 * ε / P)) ≤ (f ^ (k + j)) (2 * ε / P) + 2 * S / P :=
        slipMap_le _ _ _
      have h₂ : (f ^ (k + j)) (2 * ε / P) ≤ f ((f ^ (k + j)) (2 * ε / P)) :=
        le_slipMap (by linarith) hm
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  · refine csInf_le (bddBelow_error hS hε) (exists_recoversWithin_iff.mpr ?_)
    intro x x' y hx hx' hy hy'
    have h₁ := le_slipMap_pow (s := 2 * S / P) (d := fun k => (x k - x' k) / P) (fun k => ?_)
      (exists_abs_sub_div_sub_le hP hy hy') n
    · have h₂ := CircleDeg1Lift.map_lt_add_translationNumber_add_one
        (slipMap (2 * S / P) (2 * ε / P) ^ n) ((x 0 - x' 0) / P)
      rw [CircleDeg1Lift.translationNumber_pow, translationNumber_slipMap hw hq'] at h₂
      have h₃ : (x n - x' n) / P - (x 0 - x' 0) / P
          ≤ n * (⌊q * (2 * S / P)⌋ / q : ℝ) + 1 := by
        simp only at h₁
        linarith
      rw [← sub_div, div_le_iff₀ hP] at h₃
      have h₄ : 2 * (n * (P * ⌊q * (2 * S / P)⌋ / (2 * q) : ℝ) + P / 2)
          = (n * (⌊q * (2 * S / P)⌋ / q) + 1) * P := by ring
      rw [h₄]
      linarith
    · have h₁ : |x (k + 1) - x k| ≤ S := hx k
      have h₂ : |x' (k + 1) - x' k| ≤ S := hx' k
      simp only
      rw [← add_div]
      exact (div_le_div_iff_of_pos_right hP).mpr
        (by linarith [(abs_le.mp h₁).2, (abs_le.mp h₂).1])

/-- The best worst-case error per sample tends to an exact rational multiple of the period. -/
theorem tendsto_bestError_div (hP : 0 < P) (hS : 0 ≤ S) (hε : 0 ≤ ε)
    (hq : IsLeast {k : ℕ | 0 < k ∧ Int.fract (k * (2 * S / P)) < 1 - 4 * ε / P} q) :
    Tendsto (fun n : ℕ => bestError P S ε n / n) atTop
      (𝓝 (P * ⌊q * (2 * S / P)⌋ / (2 * q))) := by
  have h₁ : Tendsto (fun n : ℕ => P * ⌊q * (2 * S / P)⌋ / (2 * q) + P / 2 / (n : ℝ)) atTop
      (𝓝 (P * ⌊q * (2 * S / P)⌋ / (2 * q) + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at h₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁ ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with n hn <;>
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  · rw [le_div_iff₀' hn']
    exact (bestError_mem_Icc hP hS hε hq n).1
  · rw [div_le_iff₀' hn', mul_add, mul_div_cancel₀ _ hn'.ne']
    exact (bestError_mem_Icc hP hS hε hq n).2

/-- No turns are lost exactly below the noise limit. -/
theorem floor_eq_zero_iff (hP : 0 < P) (hS : 0 ≤ S) (hε : 0 ≤ ε)
    (hq : IsLeast {k : ℕ | 0 < k ∧ Int.fract (k * (2 * S / P)) < 1 - 4 * ε / P} q) :
    ⌊q * (2 * S / P)⌋ = 0 ↔ 2 * S + 4 * ε < P := by
  have hs : 0 ≤ 2 * S / P := by positivity
  have hw : 0 ≤ 4 * ε / P := by positivity
  have hiff : 2 * S + 4 * ε < P ↔ 2 * S / P < 1 - 4 * ε / P := by
    rw [lt_sub_iff_add_lt, ← add_div, div_lt_one hP]
  rw [hiff]
  constructor
  · intro h
    have h₁ := Int.fract_add_floor ((q : ℝ) * (2 * S / P))
    rw [h, Int.cast_zero, add_zero] at h₁
    have h₂ : (1 : ℝ) ≤ q := by exact_mod_cast hq.1.1
    exact (le_mul_of_one_le_left hs h₂).trans_lt (h₁ ▸ hq.1.2)
  · intro h
    have h₁ : ⌊2 * S / P⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hs, by linarith⟩
    have h₂ : q = 1 := by
      refine le_antisymm (hq.2 ⟨one_pos, ?_⟩) hq.1.1
      rw [Nat.cast_one, one_mul, Int.fract, h₁, Int.cast_zero, sub_zero]
      exact h
    rw [h₂, Nat.cast_one, one_mul, h₁]

/-- When four times the reading error is at least a period, no decoder beats the answer "no
change". -/
theorem isLeast_error_of_period_le (hP : 0 < P) (hS : 0 ≤ S) (h : P ≤ 4 * ε) (n : ℕ) :
    IsLeast {C | ∃ D, RecoversWithin P S ε n D C} (n * S) := by
  refine ⟨⟨fun _ => 0, fun x y hx _ => by simpa [abs_sub_comm] using abs_sub_steps hx 0 n⟩, ?_⟩
  rintro C ⟨D, hD⟩
  have hw : 1 / 2 ≤ 2 * ε / P := (le_div_iff₀ hP).mpr (by linarith)
  have h₁ := hD.mul_sub_le hP (d := fun k => k * (2 * S / P)) (fun k => ?_)
    fun k => ⟨round (k * (2 * S / P)), (abs_sub_round _).trans hw⟩
  · have h₂ : P * (n * (2 * S / P) - ((0 : ℕ) : ℝ) * (2 * S / P)) = 2 * (n * S) := by
      rw [Nat.cast_zero]
      field_simp
      ring
    linarith [h₂.symm.trans_le h₁]
  · have h₃ : ((k + 1 : ℕ) : ℝ) * (2 * S / P) - k * (2 * S / P) = 2 * S / P := by
      push_cast
      ring
    rw [h₃, abs_of_nonneg (by positivity)]

end WaveLib.Sampling
