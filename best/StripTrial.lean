-- SPDX-License-Identifier: 0BSD
module

public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import WaveLib.Recovery.AgriYield
public import WaveLib.Recovery.Decision

/-!
# How to lay out a strip trial, and how much land to move to the winner

A farmer compares two options, such as two varieties, by growing them in strips side by side and
weighing each strip. Three things blur the result. The soil changes across the field, here by a
polynomial of degree at most `d` in the position, with unknown coefficients of any size. Each
weighing is off by at most `ε`. And only the yields are seen, not the soil.

* `isLeast_gainError_iff`: the gain of one option over the other is known within `2 * ε`, which is
  the best for any layout (`two_mul_le_of_recovers`), if and only if the field holds `d + 2` strips
  that switch option at every step from left to right. So three strips `A B A` deal with a slope
  of any size, and four strips `A B A B` with a slope and a bend.
* `exists_share_iff_switches`: with that layout, and only then, some rule for splitting the land
  between the options loses at most `ε` per hectare against perfect knowledge, whatever extra cost
  `c` the first option has. `exists_split_iff_switches` says the same in tonnes per hectare.
  `exists_whole_iff_switches`: a rule that puts all land under one option can only promise `2 * ε`.
* `isLeast_two_blocks`: the layout `A A B B` on a slope doubles the error to `4 * ε`, although it
  uses four strips.
* `no_bound_side_by_side`: two strips `A B` on a slope say nothing about the gain.

Layouts that cancel a trend go back to D. R. Cox, *Some systematic experimental designs*, Biometrika
38 (1951). On strips in farmers' fields see Z. Cao, A. Grose, J. Brown, S. Rakshit, arXiv
2206.09528. The theorems on measuring and deciding are `WaveLib.Recovery`.
-/

@[expose] public section

open Polynomial Set WaveLib.Recovery

namespace AgriLib.StripTrial

noncomputable section

variable {ι : Type*} {pos : ι → ℝ} {A : Set ι} {d : ℕ} {ε c : ℝ}

/-- `Switches pos A m i`: there are `m` strips, read from left to right and ending at `i`, that
switch option at every step. -/
inductive Switches (pos : ι → ℝ) (A : Set ι) : ℕ → ι → Prop
  | one (i : ι) : Switches pos A 1 i
  | step {m : ℕ} {j i : ι} (h : Switches pos A m j) (hlt : pos j < pos i) (hA : j ∈ A ↔ i ∉ A) :
      Switches pos A (m + 1) i

/-- Unknown to the farmer: a soil trend of degree at most `d`, and the gain of the option grown on
the strips `A`. -/
abbrev State (d : ℕ) : Type := degreeLT ℝ (d + 1) × ℝ

open Classical in
/-- The yield of strip `i`: the soil at its position, plus the gain if it grows the first option. -/
def yield (pos : ι → ℝ) (A : Set ι) (d : ℕ) (i : ι) : State d →ₗ[ℝ] ℝ :=
  (leval (pos i) ∘ₗ (degreeLT ℝ (d + 1)).subtype).coprod ((if i ∈ A then (1 : ℝ) else 0) •
    LinearMap.id)

/-- The gain, as a function of the state. -/
def gain (d : ℕ) : State d →ₗ[ℝ] ℝ := LinearMap.snd ℝ _ _

theorem yield_of_mem {i : ι} (h : i ∈ A) (x : State d) :
    yield pos A d i x = (x.1 : ℝ[X]).eval (pos i) + x.2 := by
  simp [yield, h]

theorem yield_of_notMem {i : ι} (h : i ∉ A) (x : State d) :
    yield pos A d i x = (x.1 : ℝ[X]).eval (pos i) := by
  simp [yield, h]

/-- The sign of a strip: `-1` for the first option and `1` for the second. -/
def side (A : Set ι) (i : ι) : ℝ := open Classical in if i ∈ A then -1 else 1

theorem side_of_mem {i : ι} (h : i ∈ A) : side A i = -1 := by simp [side, h]

theorem side_of_notMem {i : ι} (h : i ∉ A) : side A i = 1 := by simp [side, h]

theorem side_eq_neg {i j : ι} (h : j ∈ A ↔ i ∉ A) : side A i = -side A j := by
  by_cases hi : i ∈ A
  · rw [side_of_mem hi, side_of_notMem fun hj => h.mp hj hi]
  · rw [side_of_notMem hi, side_of_mem (h.mpr hi), neg_neg]

theorem side_mul_self (i : ι) : side A i * side A i = 1 := by
  by_cases h : i ∈ A
  · rw [side_of_mem h]; norm_num
  · rw [side_of_notMem h]; norm_num

theorem side_eq {i j : ι} (h : ¬ (j ∈ A ↔ i ∉ A)) : side A j = side A i := by
  by_cases hi : i ∈ A
  · rw [side_of_mem hi, side_of_mem (by tauto)]
  · rw [side_of_notMem hi, side_of_notMem (by tauto)]

theorem degree_const_lt (a : ℝ) (d : ℕ) : (C a : ℝ[X]).degree < (d + 1 : ℕ) :=
  degree_C_le.trans_lt (by exact_mod_cast Nat.succ_pos d)

theorem const_pos {i j : ι} (h : side A i = side A j) (x : ℝ) :
    0 < side A i * (C (side A j)).eval x := by
  rw [eval_C, h, side_mul_self]
  exact one_pos

/-! ## Counting the switches by roots -/

/-- A polynomial that takes the sign of every strip has a root between any two strips that
switch. -/
theorem exists_roots {q : ℝ[X]} (hq : ∀ i, 0 < side A i * q.eval (pos i)) {m : ℕ} {i : ι}
    (h : Switches pos A m i) :
    ∃ R : Finset ℝ, R.card + 1 = m ∧ ∀ r ∈ R, r < pos i ∧ q.eval r = 0 := by
  induction h with
  | one i => exact ⟨∅, rfl, by simp⟩
  | @step m j i _ hlt hA ih =>
    obtain ⟨R, hR, hr⟩ := ih
    obtain ⟨r, ⟨h1, h2⟩, h0⟩ : ∃ r ∈ Ioo (pos j) (pos i), q.eval r = 0 := by
      have hc : ContinuousOn (fun x => side A i * q.eval x) (Icc (pos j) (pos i)) :=
        (continuous_const.mul q.continuous).continuousOn
      have hj : side A i * q.eval (pos j) < 0 := by
        rw [side_eq_neg hA, neg_mul]
        exact neg_neg_of_pos (hq j)
      obtain ⟨r, hr, h0⟩ := intermediate_value_Ioo hlt.le hc ⟨hj, hq i⟩
      refine ⟨r, hr, ?_⟩
      have h0' : side A i * q.eval r = 0 := h0
      refine (mul_eq_zero.mp h0').resolve_left fun hs => ?_
      have := side_mul_self (A := A) i
      rw [hs, mul_zero] at this
      exact zero_ne_one this
    have hn : r ∉ R := fun hmem => (h1.trans (hr r hmem).1).false
    refine ⟨insert r R, by rw [Finset.card_insert_of_notMem hn, hR], fun s hs => ?_⟩
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ⟨h2, h0⟩
    · exact ⟨(hr s hs).1.trans hlt, (hr s hs).2⟩

/-- So no polynomial of degree at most `d` takes the sign of every strip when `d + 2` strips
switch. -/
theorem not_separated {i : ι} (h : Switches pos A (d + 2) i) {q : ℝ[X]}
    (hd : q.degree < (d + 1 : ℕ)) (hq : ∀ i, 0 < side A i * q.eval (pos i)) : False := by
  obtain ⟨R, hR, hr⟩ := exists_roots hq h
  have hcard : R.card = d + 1 := Nat.succ_injective hR
  have h0 : q = 0 := eq_zero_of_degree_lt_of_eval_finset_eq_zero R (by rwa [hcard])
    fun r hmem => (hr r hmem).2
  have := hq i
  rw [h0, eval_zero, mul_zero] at this
  exact this.false

/-- With fewer switches up to strip `i₀`, such a polynomial exists, and it keeps the sign of `i₀`
beyond it. -/
theorem exists_separating [Finite ι] (hpos : Function.Injective pos) (d : ℕ) (i₀ : ι)
    (h : ∀ i, pos i ≤ pos i₀ → ¬ Switches pos A (d + 2) i) :
    ∃ q : ℝ[X], q.degree < (d + 1 : ℕ) ∧
      (∀ i, pos i ≤ pos i₀ → 0 < side A i * q.eval (pos i)) ∧
      ∀ x, pos i₀ ≤ x → 0 < side A i₀ * q.eval x := by
  induction d generalizing i₀ with
  | zero =>
    refine ⟨C (side A i₀), degree_const_lt _ 0, fun i hi => const_pos (side_eq fun hA => ?_) _,
      fun x _ => const_pos rfl x⟩
    have hne : i ≠ i₀ := by
      rintro rfl
      exact iff_not_self hA
    exact h i₀ le_rfl (.step (.one i) (lt_of_le_of_ne hi (hpos.ne hne)) hA)
  | succ d ih =>
    let S : Set ι := {j | pos j < pos i₀ ∧ (j ∈ A ↔ i₀ ∉ A)}
    have hS : ∀ i, pos i ≤ pos i₀ → i ∉ S → side A i = side A i₀ := by
      intro i hi hiS
      refine side_eq fun hA => hiS ⟨lt_of_le_of_ne hi (hpos.ne ?_), hA⟩
      rintro rfl
      exact iff_not_self hA
    rcases S.eq_empty_or_nonempty with hE | hne
    · refine ⟨C (side A i₀), degree_const_lt _ (d + 1), fun i hi => const_pos (hS i hi ?_) _,
        fun x _ => const_pos rfl x⟩
      rw [hE]
      exact notMem_empty i
    obtain ⟨j₀, ⟨hj₀, hA₀⟩, hmax⟩ := S.toFinite.exists_maximalFor pos S hne
    have hmax' : ∀ i ∈ S, pos i ≤ pos j₀ := fun i hi => by
      rcases le_total (pos i) (pos j₀) with h' | h'
      · exact h'
      · exact hmax hi h'
    have hside : side A i₀ = -side A j₀ := side_eq_neg hA₀
    have hno : ∀ i, pos i ≤ pos j₀ → ¬ Switches pos A (d + 2) i := by
      intro i hi hs
      by_cases hA : i ∈ A ↔ i₀ ∉ A
      · exact h i₀ le_rfl (.step hs (hi.trans_lt hj₀) hA)
      · have hA' : i ∈ A ↔ j₀ ∉ A := by tauto
        have hne' : i ≠ j₀ := by
          rintro rfl
          exact iff_not_self hA'
        exact h j₀ hj₀.le (.step hs (lt_of_le_of_ne hi (hpos.ne hne')) hA')
    obtain ⟨p, hpd, hp, hpr⟩ := ih j₀ hno
    obtain ⟨j₁, hj₁, hmin⟩ := (toFinite {i | pos j₀ < pos i}).exists_minimalFor pos _ ⟨i₀, hj₀⟩
    have hj₁' : pos j₀ < pos j₁ := hj₁
    have hmin' : ∀ i, pos j₀ < pos i → pos j₁ ≤ pos i := fun i hi => by
      rcases le_total (pos j₁) (pos i) with h' | h'
      · exact h'
      · exact hmin hi h'
    obtain ⟨t, ht0, htj⟩ := exists_between hj₁'
    have ht1 : ∀ i, pos j₀ < pos i → t < pos i := fun i hi => htj.trans_le (hmin' i hi)
    have hright : ∀ x, t < x → 0 < side A i₀ * (p * (C t - X)).eval x := by
      intro x hx
      have h1 := hpr x (ht0.trans hx).le
      have h2 := mul_pos h1 (sub_pos.mpr hx)
      rw [eval_mul, eval_sub, eval_C, eval_X, hside]
      linarith only [h2]
    refine ⟨p * (C t - X), ?_, fun i hi => ?_, fun x hx => hright x ((ht1 i₀ hj₀).trans_le hx)⟩
    · have hX : (C t - X : ℝ[X]).degree = 1 := by
        rw [← neg_sub, degree_neg, degree_X_sub_C]
      rw [degree_mul, hX]
      rcases eq_or_ne p 0 with rfl | hp0
      · rw [degree_zero, WithBot.bot_add]
        exact WithBot.bot_lt_coe _
      · rw [degree_eq_natDegree hp0] at hpd ⊢
        have h1 : p.natDegree < d + 1 := by exact_mod_cast hpd
        have h2 : p.natDegree + 1 < d + 1 + 1 := Nat.succ_lt_succ h1
        exact_mod_cast h2
    · rcases le_or_gt (pos i) (pos j₀) with h' | h'
      · have h1 := mul_pos (hp i h') (sub_pos.mpr (h'.trans_lt ht0))
        rw [eval_mul, eval_sub, eval_C, eval_X]
        linarith only [h1]
      · rw [hS i hi fun hiS => absurd (hmax' i hiS) (not_le.mpr h')]
        exact hright _ (ht1 i h')

/-! ## The best error of a layout -/

/-- The gain can be confused by `t` when some trend hides it in every strip. -/
theorem mem_confusion_iff {t : ℝ} :
    t ∈ confusion univ (LinearMap.pi (yield pos A d)) (box fun _ => ε) (gain d) ↔
      ∃ q : ℝ[X], q.degree < (d + 1 : ℕ) ∧ (∀ i ∈ A, |q.eval (pos i) + t| ≤ 2 * ε) ∧
        ∀ i ∉ A, |q.eval (pos i)| ≤ 2 * ε := by
  rw [mem_confusion_box_iff]
  constructor
  · rintro ⟨x, -, z, -, h, rfl⟩
    refine ⟨(x - z).1, mem_degreeLT.mp (x - z).1.2, fun i hi => ?_, fun i hi => ?_⟩
    · have := h i
      rw [← map_sub, yield_of_mem hi] at this
      exact this
    · have := h i
      rw [← map_sub, yield_of_notMem hi] at this
      exact this
  · rintro ⟨q, hd, h1, h2⟩
    refine ⟨(⟨q, mem_degreeLT.mpr hd⟩, t), mem_univ _, 0, mem_univ _, fun i => ?_, ?_⟩
    · rw [map_zero, sub_zero]
      by_cases hi : i ∈ A
      · rw [yield_of_mem hi]
        exact h1 i hi
      · rw [yield_of_notMem hi]
        exact h2 i hi
    · rw [map_zero, sub_zero]
      rfl

theorem four_mul_mem_confusion (hε : 0 ≤ ε) :
    4 * ε ∈ confusion univ (LinearMap.pi (yield pos A d)) (box fun _ => ε) (gain d) := by
  refine mem_confusion_iff.mpr ⟨C (-(2 * ε)), degree_const_lt _ d, fun i _ => ?_, fun i _ => ?_⟩
  · rw [eval_C, show -(2 * ε) + 4 * ε = 2 * ε by ring, abs_of_nonneg (by linarith only [hε])]
  · rw [eval_C, abs_neg, abs_of_nonneg (by linarith only [hε])]

/-- **No layout and no rule finds the gain better than within `2 * ε`.** -/
theorem two_mul_le_of_recovers (hε : 0 ≤ ε) {C : ℝ} {D : (ι → ℝ) → ℝ}
    (hD : RecoversWithin univ (LinearMap.pi (yield pos A d)) (box fun _ => ε) (gain d) C D) :
    2 * ε ≤ C := by
  have := confusion_le hD _ (four_mul_mem_confusion hε)
  linarith only [this]

/-- **The layouts that deal with the soil.** Some rule finds the gain within `2 * ε` if and only if
`d + 2` strips switch option at every step. -/
theorem exists_recovers_iff_switches [Finite ι] [Nonempty ι] (hpos : Function.Injective pos)
    (hε : 0 < ε) :
    (∃ D, RecoversWithin univ (LinearMap.pi (yield pos A d)) (box fun _ => ε) (gain d) (2 * ε) D) ↔
      ∃ i, Switches pos A (d + 2) i := by
  rw [exists_recovers_iff_pairs convex_univ _ (convex_box _)]
  constructor
  · intro h
    by_contra! hno
    obtain ⟨i₀, hi₀⟩ := Finite.exists_max pos
    obtain ⟨q, hqd, hq, -⟩ := exists_separating (A := A) hpos d i₀ fun i _ => hno i
    obtain ⟨m, hm, hmi⟩ : ∃ m, 0 < m ∧ ∀ i, m ≤ side A i * q.eval (pos i) := by
      obtain ⟨i₁, hi₁⟩ := Finite.exists_min fun i => side A i * q.eval (pos i)
      exact ⟨_, hq i₁ (hi₀ i₁), hi₁⟩
    obtain ⟨M, hM, hMi⟩ : ∃ M, 0 < M ∧ ∀ i, side A i * q.eval (pos i) ≤ M := by
      obtain ⟨i₂, hi₂⟩ := Finite.exists_max fun i => side A i * q.eval (pos i)
      exact ⟨_, hq i₂ (hi₀ i₂), hi₂⟩
    obtain ⟨s, hs, hsM⟩ : ∃ s, 0 < s ∧ s * M = 4 * ε :=
      ⟨4 * ε / M, div_pos (by linarith only [hε]) hM, div_mul_cancel₀ _ hM.ne'⟩
    have h3 := mul_pos hs hm
    have hmem : 4 * ε + 2 * (s * m) ∈
        confusion univ (LinearMap.pi (yield pos A d)) (box fun _ => ε) (gain d) := by
      refine mem_confusion_iff.mpr
        ⟨C s * q - C (2 * ε + s * m), ?_, fun i hi => ?_, fun i hi => ?_⟩
      · refine mem_degreeLT.mp (Submodule.sub_mem _ ?_ (mem_degreeLT.mpr
          (degree_const_lt _ d)))
        rw [← smul_eq_C_mul]
        exact Submodule.smul_mem _ _ (mem_degreeLT.mpr hqd)
      · have h1 := mul_le_mul_of_nonneg_left (hmi i) hs.le
        have h2 := mul_le_mul_of_nonneg_left (hMi i) hs.le
        rw [side_of_mem hi] at h1 h2
        rw [hsM] at h2
        rw [eval_sub, eval_mul, eval_C, eval_C, abs_le]
        constructor <;> linarith only [h1, h2, h3]
      · have h1 := mul_le_mul_of_nonneg_left (hmi i) hs.le
        have h2 := mul_le_mul_of_nonneg_left (hMi i) hs.le
        rw [side_of_notMem hi] at h1 h2
        rw [hsM] at h2
        rw [eval_sub, eval_mul, eval_C, eval_C, abs_le]
        constructor <;> linarith only [h1, h2, h3]
    have := h _ hmem
    linarith only [this, h3]
  · rintro ⟨i, hi⟩ t ht
    by_contra! hlt
    obtain ⟨q, hqd, h1, h2⟩ := mem_confusion_iff.mp ht
    refine not_separated hi (q := q + C (t / 2)) (mem_degreeLT.mp (Submodule.add_mem _
      (mem_degreeLT.mpr hqd) (mem_degreeLT.mpr
        (degree_const_lt _ d)))) fun j => ?_
    rw [eval_add, eval_C]
    by_cases hj : j ∈ A
    · rw [side_of_mem hj]
      have := (abs_le.mp (h1 j hj)).2
      linarith only [this, hlt]
    · rw [side_of_notMem hj]
      have := (abs_le.mp (h2 j hj)).1
      linarith only [this, hlt]

theorem isLeast_gainError_iff [Finite ι] [Nonempty ι] (hpos : Function.Injective pos)
    (hε : 0 < ε) :
    IsLeast {C | ∃ D, RecoversWithin univ (LinearMap.pi (yield pos A d)) (box fun _ => ε)
      (gain d) C D} (2 * ε) ↔ ∃ i, Switches pos A (d + 2) i := by
  rw [← exists_recovers_iff_switches hpos hε]
  exact ⟨fun h => h.1, fun h => ⟨h, fun _ ⟨_, hD⟩ => two_mul_le_of_recovers hε.le hD⟩⟩

/-! ## How much land to move -/

/-- The gain at which the extra cost `c` of the first option is just paid. -/
def breakEven (d : ℕ) (c : ℝ) : State d := (0, c)

/-- **Splitting the land.** A rule that gives a share of the land to the first option, which costs
`c` more per hectare, loses at most `ε` per hectare if and only if `d + 2` strips switch. -/
theorem exists_share_iff_switches [Finite ι] [Nonempty ι] (hpos : Function.Injective pos)
    (hε : 0 < ε) (c : ℝ) :
    (∃ p : (ι → ℝ) → ℝ, (∀ y, p y ∈ Icc 0 1) ∧
        DecidesWithin (Gives univ (LinearMap.pi (yield pos A d)) (box fun _ => ε))
          (fun x => gain d x - c) ε p) ↔ ∃ i, Switches pos A (d + 2) i := by
  exact (exists_share_iff_recovers (N := LinearMap.pi (yield pos A d)) (ℓ := gain d) (c := c)
    convex_univ (convex_box _) (x₀ := breakEven d c) (fun _ _ => mem_univ _) rfl hε.le).trans
    (exists_recovers_iff_switches hpos hε)

/-- The regret is the average yield that knowing the better option would add, in AgriLib's own
average over parcels: a share `p` of the land yields `a` and the rest `b`. -/
theorem regret_eq_yield (a b p : ℝ) :
    regret (a - b) p = max a b - AgriLib.Yield.rotationAverageYield ![p, 1 - p] ![a, b] := by
  rw [regret, AgriLib.Yield.rotationAverageYield, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [add_sub_cancel, div_one, ← sub_self b, max_sub_sub_right]
  ring

/-- The same in tonnes per hectare. The second option yields `b` across the farm and the first
`b` plus the gain, less `c` for its extra cost. The split chosen from the trial stays within `ε` of
the better option's yield, whatever the soil, the gain and the weighing errors, if and only if
`d + 2` strips switch. -/
theorem exists_split_iff_switches [Finite ι] [Nonempty ι] (hpos : Function.Injective pos)
    (hε : 0 < ε) (b c : ℝ) :
    (∃ p : (ι → ℝ) → ℝ, (∀ y, p y ∈ Icc 0 1) ∧
        ∀ (x : State d) (y : ι → ℝ), (∀ i, |y i - yield pos A d i x| ≤ ε) →
          max (b + gain d x - c) b - AgriLib.Yield.rotationAverageYield ![p y, 1 - p y]
            ![b + gain d x - c, b] ≤ ε) ↔ ∃ i, Switches pos A (d + 2) i := by
  rw [← exists_share_iff_switches hpos hε c]
  have hsub : ∀ x : State d, gain d x - c = b + gain d x - c - b := fun x => by ring
  refine exists_congr fun p => and_congr_right fun _ => ⟨fun h x y hxy => ?_, fun h x y hy => ?_⟩
  · obtain ⟨e, he, rfl⟩ := hxy
    have := h x _ fun i => (congrArg abs (add_sub_cancel_left (yield pos A d i x) (e i))).trans_le
      (he i)
    rw [← regret_eq_yield, ← hsub] at this
    exact this
  · have : regret (gain d x - c) (p y) ≤ ε :=
      h ⟨x, mem_univ x⟩ y ⟨fun i => y i - yield pos A d i x, hy,
        funext fun i => (add_sub_cancel (yield pos A d i x) (y i)).symm⟩
    rw [hsub, regret_eq_yield] at this
    exact this

/-- **All land under one option.** Then only a loss of `2 * ε` can be promised. -/
theorem exists_whole_iff_switches [Finite ι] [Nonempty ι] (hpos : Function.Injective pos)
    (hε : 0 < ε) (c : ℝ) :
    (∃ p : (ι → ℝ) → ℝ, (∀ y, p y = 0 ∨ p y = 1) ∧
        DecidesWithin (Gives univ (LinearMap.pi (yield pos A d)) (box fun _ => ε))
          (fun x => gain d x - c) (2 * ε) p) ↔ ∃ i, Switches pos A (d + 2) i := by
  exact (exists_whole_iff_recovers (N := LinearMap.pi (yield pos A d)) (ℓ := gain d) (c := c)
    convex_univ (convex_box _) (x₀ := breakEven d c) (fun _ _ => mem_univ _) rfl
    (by linarith only [hε])).trans (exists_recovers_iff_switches hpos hε)

/-- No rule for the whole land promises less than `2 * ε`, whatever the layout. -/
theorem two_mul_le_of_whole (hε : 0 ≤ ε) {C : ℝ} (hC : 0 ≤ C) {p : (ι → ℝ) → ℝ}
    (hp : ∀ y, p y = 0 ∨ p y = 1)
    (h : DecidesWithin (Gives univ (LinearMap.pi (yield pos A d)) (box fun _ => ε))
      (fun x => gain d x - c) C p) : 2 * ε ≤ C := by
  obtain ⟨D, hD⟩ := (exists_whole_iff_recovers (ℓ := gain d) (c := c) convex_univ (convex_box _)
    (x₀ := breakEven d c) (fun _ _ => mem_univ _) rfl hC).mp ⟨p, hp, h⟩
  exact two_mul_le_of_recovers hε hD

/-! ## Three layouts on a slope -/

/-- Strips `A B A` are enough for a slope of any size. -/
theorem switches_three : Switches (fun i : Fin 3 => (i : ℝ)) {0, 2} 3 2 :=
  .step (.step (.one 0) (j := 0) (i := 1) (by norm_num) (by simp)) (by norm_num) (by simp)

/-- Strips `A A B B` on a slope: the best error is `4 * ε`, twice that of `A B A`. -/
theorem isLeast_two_blocks (hε : 0 ≤ ε) :
    IsLeast {C | ∃ D, RecoversWithin univ
      (LinearMap.pi (yield (fun i : Fin 4 => (i : ℝ)) {0, 1} 1)) (box fun _ => ε) (gain 1) C D}
      (4 * ε) := by
  constructor
  · refine (exists_recovers_iff_pairs convex_univ _ (convex_box _) _ _).mpr fun t ht => ?_
    obtain ⟨q, hqd, h1, h2⟩ := mem_confusion_iff.mp ht
    have hn : q.natDegree ≤ 1 := natDegree_le_iff_coeff_eq_zero.mpr fun m hm =>
      (degree_lt_iff_coeff_zero q 2).mp hqd m hm
    obtain ⟨a, b, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hn
    have e0 : -(2 * ε) ≤ b + t := by simpa using (abs_le.mp (h1 0 (by simp))).1
    have e1 : a + b + t ≤ 2 * ε := by simpa using (abs_le.mp (h1 1 (by simp))).2
    have e2 : -(2 * ε) ≤ a * 2 + b := by simpa using (abs_le.mp (h2 2 (by simp))).1
    linarith only [e0, e1, e2]
  · rintro K ⟨D, hD⟩
    have hmem : 8 * ε ∈ confusion univ
        (LinearMap.pi (yield (fun i : Fin 4 => (i : ℝ)) {0, 1} 1)) (box fun _ => ε) (gain 1) := by
      refine mem_confusion_iff.mpr ⟨C (4 * ε) * X + C (-(10 * ε)), ?_, ?_, ?_⟩
      · exact degree_linear_le.trans_lt (by exact_mod_cast Nat.lt_succ_self 1)
      · intro i hi
        rcases hi with rfl | rfl
        · rw [abs_le]; constructor <;> norm_num <;> linarith only [hε]
        · rw [abs_le]; constructor <;> norm_num <;> linarith only [hε]
      · intro i hi
        have key : ∀ i : Fin 4, i ∉ ({0, 1} : Set (Fin 4)) → i = 2 ∨ i = 3 := by
          simp only [mem_insert_iff, mem_singleton_iff]
          decide
        rcases key i hi with rfl | rfl
        · rw [abs_le]; constructor <;> norm_num <;> linarith only [hε]
        · rw [abs_le]; constructor <;> norm_num <;> linarith only [hε]
    have := confusion_le hD _ hmem
    linarith only [this]

/-- Two strips `A B` on a slope say nothing about the gain: no rule has a finite error. -/
theorem no_bound_side_by_side (hε : 0 ≤ ε) (K : ℝ) (D : (Fin 2 → ℝ) → ℝ) :
    ¬ RecoversWithin univ (LinearMap.pi (yield (fun i : Fin 2 => (i : ℝ)) {0} 1)) (box fun _ => ε)
      (gain 1) K D := by
  intro hD
  have hmem : 2 * K + 1 ∈ confusion univ
      (LinearMap.pi (yield (fun i : Fin 2 => (i : ℝ)) {0} 1)) (box fun _ => ε) (gain 1) := by
    refine mem_confusion_iff.mpr ⟨C (2 * K + 1) * X + C (-(2 * K + 1)), ?_, ?_, ?_⟩
    · exact degree_linear_le.trans_lt (by exact_mod_cast Nat.lt_succ_self 1)
    · rintro i rfl
      rw [abs_le]; constructor <;> norm_num <;> linarith only [hε]
    · intro i hi
      have key : ∀ i : Fin 2, i ∉ ({0} : Set (Fin 2)) → i = 1 := by
        simp only [mem_singleton_iff]
        decide
      obtain rfl := key i hi
      rw [abs_le]; constructor <;> norm_num <;> linarith only [hε]
  have := confusion_le hD _ hmem
  linarith only [this]

end

end AgriLib.StripTrial
