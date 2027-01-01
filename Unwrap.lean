/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: 0BSD
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import WaveLib.Sampling.Slew

/-! # How much noise a wrapped reading can carry and still be unwrapped

A phase meter, an encoder or a folded converter reports a real signal `x` only modulo a period `P`.
The signal moves by at most `S` per sample (`SlewWithin x S`) and each reading is off by at most `ε`
around the circle (`ReadsWithin`). The quantity to recover is the change `x n - x 0`.

* `abs_unwrap_sub_le`: if `2 * S + 4 * ε < P`, adding up the nearest steps is within `2 * ε` of the
  change at every sample. This direction is classical: K. Itoh, *Analysis of the phase unwrapping
  algorithm*, Applied Optics 21 (1982), without noise; for noisy samples see M. Fanuel and H. Tyagi,
  arXiv:2009.04850, Lemmas 2 and 3.
* `exists_bounded_error_iff`: for `0 < S` the condition is also necessary, for every decoder, even
  one that sees the whole infinite record. At equality no decoder has a finite error bound.
* `isLeast_error`: below the limit, `min (2 * ε) (n * S)` is the exact best worst-case error at `n`.
* `period_mul_le_error`: at or above the limit, how fast the unavoidable error grows.
* `recoversWithin_zero_of_slew_zero`: `0 < S` cannot be dropped from the necessity statement.

Everything is exact real arithmetic with a deterministic error bound. There is no statement about
random noise, rounding or a particular instrument.
-/

@[expose] public section

noncomputable section

open Finset

namespace WaveLib.Sampling

variable {P S ε C : ℝ} {n : ℕ}

/-- Every reading is within `ε` of the signal, measured around a circle of circumference `P`. -/
def ReadsWithin {ι : Type*} (P : ℝ) (x : ι → ℝ) (y : ι → AddCircle P) (ε : ℝ) : Prop :=
  ∀ k, ‖y k - (x k : AddCircle P)‖ ≤ ε

/-- `D` turns a record of wrapped readings into the change since sample `0`, with error at most `C`
at sample `n` for every signal of step at most `S` and every record of reading error at most `ε`. -/
def RecoversWithin (P S ε : ℝ) (n : ℕ) (D : (ℕ → AddCircle P) → ℝ) (C : ℝ) : Prop :=
  ∀ x y, SlewWithin x S → ReadsWithin P x y ε → |D y - (x n - x 0)| ≤ C

theorem norm_coe_sub_coe_le (a b : ℝ) : ‖(a : AddCircle P) - (b : AddCircle P)‖ ≤ |a - b| := by
  rw [← AddCircle.coe_sub]
  exact QuotientAddGroup.norm_mk_le_norm

/-! ### Nearest-step unwrapping -/

section Unwrap

variable [Fact (0 < P)]

/-- The representative of a point of the circle in `[-P/2, P/2)`. -/
def nearest (u : AddCircle P) : ℝ :=
  AddCircle.equivIco P (-(P / 2)) u

/-- Add up the nearest step between consecutive readings. -/
def unwrap (y : ℕ → AddCircle P) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, nearest (y (k + 1) - y k)

theorem coe_nearest (u : AddCircle P) : (nearest u : AddCircle P) = u :=
  AddCircle.coe_equivIco

theorem abs_nearest (u : AddCircle P) : |nearest u| = ‖u‖ := by
  have hP : 0 < P := Fact.out
  have h : nearest u ∈ Set.Ico (-(P / 2)) (-(P / 2) + P) := (AddCircle.equivIco P (-(P / 2)) u).2
  have hu : |nearest u| ≤ |P| / 2 := by
    rw [abs_of_pos hP]
    exact abs_le.mpr ⟨h.1, by linarith [h.2]⟩
  rw [← (AddCircle.norm_coe_eq_abs_iff P hP.ne').mpr hu, coe_nearest]

theorem nearest_coe {t : ℝ} (ht : |t| < P / 2) : nearest (t : AddCircle P) = t :=
  AddCircle.equivIco_coe_of_mem ⟨(abs_lt.mp ht).1.le, by linarith [(abs_lt.mp ht).2]⟩

/-- Itoh's observation: steps shorter than half a period survive wrapping. -/
theorem unwrap_coe {z : ℕ → ℝ} (hz : ∀ k < n, |z (k + 1) - z k| < P / 2) :
    unwrap (fun k => (z k : AddCircle P)) n = z n - z 0 := by
  rw [← sum_range_sub z n]
  refine sum_congr rfl fun k hk => ?_
  rw [← AddCircle.coe_sub, nearest_coe (hz k (mem_range.mp hk))]

/-- Below the limit, nearest-step unwrapping is within `2 * ε` of the true change. Only the readings
up to sample `n` are used. -/
theorem abs_unwrap_sub_le {x : ℕ → ℝ} {y : ℕ → AddCircle P} (h : 2 * S + 4 * ε < P)
    (hx : SlewWithin x S) (hy : ∀ k ≤ n, ‖y k - (x k : AddCircle P)‖ ≤ ε) :
    |unwrap y n - (x n - x 0)| ≤ 2 * ε := by
  let e : ℕ → ℝ := fun k => nearest (y k - (x k : AddCircle P))
  have he : ∀ k ≤ n, |e k| ≤ ε := fun k hk => (abs_nearest _).trans_le (hy k hk)
  have hz : y = fun k => ((x k + e k : ℝ) : AddCircle P) := by
    funext k
    rw [AddCircle.coe_add, coe_nearest, add_sub_cancel]
  have hu : unwrap y n = x n + e n - (x 0 + e 0) := by
    refine (congrArg (unwrap · n) hz).trans (unwrap_coe fun k hk => ?_)
    have h₀ : |x (k + 1) - x k| ≤ S := hx k
    have h₁ := abs_le.mp h₀
    have h₂ := abs_le.mp (he k hk.le)
    have h₃ := abs_le.mp (he (k + 1) hk)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have h₀ := abs_le.mp (he 0 n.zero_le)
  have hn := abs_le.mp (he n le_rfl)
  rw [hu]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem recoversWithin_unwrap (h : 2 * S + 4 * ε < P) (n : ℕ) :
    RecoversWithin P S ε n (unwrap · n) (2 * ε) :=
  fun _ _ hx hy => abs_unwrap_sub_le h hx fun k _ => hy k

end Unwrap

/-! ### Two signals with the same readings -/

/-- Two admissible signals with a common record limit every decoder. -/
theorem RecoversWithin.sub_le {D : (ℕ → AddCircle P) → ℝ} (h : RecoversWithin P S ε n D C)
    {x x' : ℕ → ℝ} {y : ℕ → AddCircle P} (hx : SlewWithin x S) (hx' : SlewWithin x' S)
    (hy : ReadsWithin P x y ε) (hy' : ReadsWithin P x' y ε) :
    x n - x 0 - (x' n - x' 0) ≤ 2 * C := by
  have h₁ := abs_le.mp (h x y hx hy)
  have h₂ := abs_le.mp (h x' y hx' hy')
  linarith

/-- With or without the limit, no decoder beats `min (2 * ε) (n * S)` at sample `n`. -/
theorem min_le_error (hS : 0 ≤ S) (hε : 0 ≤ ε) {D : (ℕ → AddCircle P) → ℝ}
    (h : RecoversWithin P S ε n D C) : min (2 * ε) (n * S) ≤ C := by
  obtain rfl | hn := n.eq_zero_or_pos
  · have h₀ := h (fun _ => 0) (fun _ => 0) (fun _ => by simpa [difference] using hS)
      fun _ => by simpa using hε
    exact (min_le_right _ _).trans (by simpa using (abs_nonneg _).trans h₀)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- Ramp up, or down, by a total of `t * n`, then stay put.
  let t : ℝ := min (2 * ε) (n * S) / n
  have htn : t * n = min (2 * ε) (n * S) := div_mul_cancel₀ _ hn'.ne'
  have ht₀ : 0 ≤ t := div_nonneg (le_min (by linarith) (by positivity)) hn'.le
  have htS : t ≤ S := (div_le_iff₀ hn').mpr ((min_le_right _ _).trans_eq (mul_comm _ _))
  have htε : t * n ≤ 2 * ε := htn.trans_le (min_le_left _ _)
  let x : ℕ → ℝ := fun k => t * (min k n : ℕ)
  have hstep : ∀ k, 0 ≤ x (k + 1) - x k ∧ x (k + 1) - x k ≤ S := by
    intro k
    have h₁ : ((min k n : ℕ) : ℝ) ≤ (min (k + 1) n : ℕ) := by exact_mod_cast (by omega)
    have h₂ : ((min (k + 1) n : ℕ) : ℝ) ≤ (min k n : ℕ) + 1 := by exact_mod_cast (by omega)
    constructor
    · linarith [mul_le_mul_of_nonneg_left h₁ ht₀]
    · linarith [mul_le_mul_of_nonneg_left h₂ ht₀]
  have hx : SlewWithin x S := fun k => by
    change |x (k + 1) - x k| ≤ S
    exact abs_le.mpr ⟨by linarith [hstep k], (hstep k).2⟩
  have hx' : SlewWithin (fun k => t * n - x k) S := fun k => by
    have := hstep k
    change |t * n - x (k + 1) - (t * n - x k)| ≤ S
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hmid : ∀ k, |t * n / 2 - x k| ≤ ε := by
    intro k
    have h₁ : ((min k n : ℕ) : ℝ) ≤ n := by exact_mod_cast min_le_right k n
    have h₂ := mul_le_mul_of_nonneg_left h₁ ht₀
    have h₃ : 0 ≤ x k := by positivity
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hy : ReadsWithin P x (fun _ => ((t * n / 2 : ℝ) : AddCircle P)) ε := fun k =>
    (norm_coe_sub_coe_le _ _).trans (hmid k)
  have hy' : ReadsWithin P (fun k => t * n - x k) (fun _ => ((t * n / 2 : ℝ) : AddCircle P)) ε :=
    fun k => by
      refine (norm_coe_sub_coe_le _ _).trans ?_
      have := abs_le.mp (hmid k)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have := h.sub_le hx hx' hy hy'
  have hx₀ : x 0 = 0 := by simp [x]
  have hxn : x n = t * n := by simp [x]
  rw [hx₀, hxn] at this
  linarith

/-- Below the limit the best worst-case error at sample `n` is exactly `min (2 * ε) (n * S)`: answer
"no change" while `n * S ≤ 2 * ε`, and unwrap afterwards. -/
theorem isLeast_error [Fact (0 < P)] (hS : 0 ≤ S) (hε : 0 ≤ ε) (h : 2 * S + 4 * ε < P) (n : ℕ) :
    IsLeast {C | ∃ D, RecoversWithin P S ε n D C} (min (2 * ε) (n * S)) := by
  refine ⟨?_, fun C ⟨D, hD⟩ => min_le_error hS hε hD⟩
  rcases min_choice (2 * ε) (n * S) with hm | hm <;> rw [hm]
  · exact ⟨_, recoversWithin_unwrap h n⟩
  · refine ⟨fun _ => 0, fun x y hx _ => ?_⟩
    simpa [abs_sub_comm] using abs_sub_steps hx 0 n

/-! ### At and above the limit -/

/-- Separation of two signals that share every reading: climb by `4 * η` in `N` equal steps, then
jump to the next turn, so that the distance to a multiple of `P` never exceeds `2 * η`. -/
def slip (P η : ℝ) (N k : ℕ) : ℝ :=
  P * (k / (N + 1) : ℕ) - 2 * η + 4 * η / N * (k % (N + 1) : ℕ)

theorem abs_slip_sub_le {η : ℝ} {N : ℕ} (hN : 0 < N) (hη : 0 ≤ η) (k : ℕ) :
    |slip P η N k - P * (k / (N + 1) : ℕ)| ≤ 2 * η := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h₁ : ((k % (N + 1) : ℕ) : ℝ) ≤ N := by
    exact_mod_cast Nat.lt_succ_iff.mp (Nat.mod_lt k N.succ_pos)
  have h₂ : 4 * η / N * N = 4 * η := div_mul_cancel₀ _ hN'.ne'
  have h₃ : 0 ≤ 4 * η / N := by positivity
  have h₄ := mul_le_mul_of_nonneg_left h₁ h₃
  have h₅ : 0 ≤ 4 * η / N * (k % (N + 1) : ℕ) := by positivity
  unfold slip
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem slip_step {η : ℝ} {N : ℕ} (hN : 0 < N) (hη : 0 ≤ η) (hηP : 4 * η ≤ P)
    (hramp : 4 * η ≤ 2 * S * N) (hjump : P - 4 * η ≤ 2 * S) (k : ℕ) :
    0 ≤ slip P η N (k + 1) - slip P η N k ∧ slip P η N (k + 1) - slip P η N k ≤ 2 * S := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hr : k % (N + 1) < N + 1 := Nat.mod_lt k N.succ_pos
  have hk := Nat.div_add_mod k (N + 1)
  have hramp' : 4 * η / N ≤ 2 * S := (div_le_iff₀ hN').mpr hramp
  have hramp₀ : 0 ≤ 4 * η / N := by positivity
  unfold slip
  generalize k / (N + 1) = q at hk ⊢
  generalize k % (N + 1) = r at hk hr ⊢
  rcases Nat.lt_or_ge (r + 1) (N + 1) with h | h
  · obtain ⟨h₁, h₂⟩ : (k + 1) / (N + 1) = q ∧ (k + 1) % (N + 1) = r + 1 :=
      (Nat.div_mod_unique (by omega)).mpr ⟨by omega, h⟩
    rw [h₁, h₂]
    push_cast
    constructor <;> linarith
  · obtain rfl : r = N := by omega
    obtain ⟨h₁, h₂⟩ : (k + 1) / (r + 1) = q + 1 ∧ (k + 1) % (r + 1) = 0 :=
      (Nat.div_mod_unique (by omega)).mpr ⟨by rw [mul_add]; omega, by omega⟩
    have h₃ : 4 * η / r * r = 4 * η := div_mul_cancel₀ _ hN'.ne'
    rw [h₁, h₂]
    push_cast
    constructor <;> linarith

/-- At or above the limit, every `N + 1` samples cost another half period: no decoder can guarantee
an error below `P * q / 2` at sample `q * (N + 1)`. Here `N ≥ 1` only has to satisfy
`4 * min ε (P / 4) ≤ 2 * S * N`. -/
theorem period_mul_le_error (hP : 0 < P) (hε : 0 ≤ ε) (h : P ≤ 2 * S + 4 * ε) {N : ℕ} (hN : 0 < N)
    (hramp : 4 * min ε (P / 4) ≤ 2 * S * N) (q : ℕ) {D : (ℕ → AddCircle P) → ℝ}
    (hD : RecoversWithin P S ε (q * (N + 1)) D C) : P * q / 2 ≤ C := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hη : 0 ≤ min ε (P / 4) := le_min hε (by linarith)
  have hηε : min ε (P / 4) ≤ ε := min_le_left _ _
  have hηP : 4 * min ε (P / 4) ≤ P := by linarith [min_le_right ε (P / 4)]
  have hS : 0 ≤ S := by
    by_contra hS
    nlinarith [not_le.mp hS]
  have hjump : P - 4 * min ε (P / 4) ≤ 2 * S := by
    rcases min_choice ε (P / 4) with hm | hm <;> rw [hm] <;> linarith
  generalize min ε (P / 4) = η at *
  have hstep := slip_step hN hη hηP hramp hjump
  have hoff := abs_slip_sub_le (P := P) hN hη
  have hx : SlewWithin (fun k => slip P η N k / 2) S := fun k => by
    change |slip P η N (k + 1) / 2 - slip P η N k / 2| ≤ S
    exact abs_le.mpr ⟨by linarith [hstep k], by linarith [hstep k]⟩
  have hx' : SlewWithin (fun k => -(slip P η N k / 2)) S := fun k => by
    change |-(slip P η N (k + 1) / 2) - -(slip P η N k / 2)| ≤ S
    exact abs_le.mpr ⟨by linarith [hstep k], by linarith [hstep k]⟩
  let y : ℕ → AddCircle P := fun k => ((P * (k / (N + 1) : ℕ) / 2 : ℝ) : AddCircle P)
  have hy : ReadsWithin P (fun k => slip P η N k / 2) y ε := fun k => by
    have := abs_le.mp (hoff k)
    exact (norm_coe_sub_coe_le _ _).trans (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hy' : ReadsWithin P (fun k => -(slip P η N k / 2)) y ε := fun k => by
    have := abs_le.mp (hoff k)
    -- The other signal is read one or more whole turns away.
    have hturn : y k = ((-(P * (k / (N + 1) : ℕ) / 2) : ℝ) : AddCircle P) := by
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      exact ⟨(k / (N + 1) : ℕ), by rw [zsmul_eq_mul, Int.cast_natCast]; ring⟩
    rw [hturn]
    exact (norm_coe_sub_coe_le _ _).trans (abs_le.mpr ⟨by linarith, by linarith⟩)
  have key := hD.sub_le hx hx' hy hy'
  have h₀ : slip P η N 0 = -(2 * η) := by simp [slip]
  have hq : slip P η N (q * (N + 1)) = P * q - 2 * η := by
    simp [slip, Nat.mul_div_cancel _ N.succ_pos]
  simp only [h₀, hq] at key
  linarith

/-- **The noise limit for wrapped readings.** When the signal can move, some decoder has an error
bound valid at every sample if and only if twice the largest step plus four times the reading error
is less than one period. -/
theorem exists_bounded_error_iff [Fact (0 < P)] (hS : 0 < S) (hε : 0 ≤ ε) :
    (∃ C, ∀ n, ∃ D, RecoversWithin P S ε n D C) ↔ 2 * S + 4 * ε < P := by
  have hP : 0 < P := Fact.out
  refine ⟨fun ⟨C, hC⟩ => ?_, fun h => ⟨2 * ε, fun n => ⟨_, recoversWithin_unwrap h n⟩⟩⟩
  by_contra h
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * min ε (P / 4) / (2 * S))
  have hη : 0 ≤ min ε (P / 4) := le_min hε (by linarith)
  have hN₀ : 0 < N := by
    have : (0 : ℝ) < N := (by positivity : 0 ≤ 4 * min ε (P / 4) / (2 * S)).trans_lt hN
    exact_mod_cast this
  have hramp : 4 * min ε (P / 4) ≤ 2 * S * N := by
    rw [div_lt_iff₀ (by positivity)] at hN
    linarith
  obtain ⟨q, hq⟩ := exists_nat_gt (2 * C / P)
  rw [div_lt_iff₀ hP] at hq
  obtain ⟨D, hD⟩ := hC (q * (N + 1))
  have := period_mul_le_error hP hε (not_lt.mp h) hN₀ hramp q hD
  linarith

/-- A signal that cannot move is recovered exactly whatever the readings are, so `0 < S` is needed
in `exists_bounded_error_iff`. -/
theorem recoversWithin_zero_of_slew_zero (P ε : ℝ) (n : ℕ) :
    RecoversWithin P 0 ε n (fun _ => 0) 0 := fun x _ hx _ => by
  simpa [abs_sub_comm] using abs_sub_steps hx 0 n

end WaveLib.Sampling
