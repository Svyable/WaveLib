/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: 0BSD
Authors: Sven Hardy Benson
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-! # An upper limit from samples, a few of which may be anything

A quantity varies from case to case with a law about which nothing is known. From `n` independent
samples a rule `U` states an upper limit that should cover at least the share `p` of all cases. Up
to `k` of the samples may have been changed into anything, by someone who has seen them all. The
chance that the limit then covers too little should be at most `δ`.

* `exists_isUpperLimit_iff`: some rule does this if and only if `fewMisses n k p ≤ δ`, where
  `fewMisses n k p` is the chance that at most `k` of `n` independent cases lie outside a part of
  share `p`.
* `isUpperLimit_largest_iff`: the largest sample does it whenever any rule does.
* `isLeast_samples`: how to read off the fewest samples; `samples_95_95` gives 59 samples when none
  is changed, 93 when one may be, 124 when two may be.

Without changed samples the largest sample is the limit of S. S. Wilks, *Determination of sample
sizes for setting tolerance limits*, Ann. Math. Statist. 12 (1941), and the same numbers belong to
his limits that use the second and the third largest of good samples. So `k` samples that may be
anything cost exactly as much as giving up the `k` largest. The laws that show that no rule needs
fewer have two values. -/

@[expose] public section

namespace WaveLib.Recovery

open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {p q δ : ℝ}

/-! ### The chance of few misses -/

/-- The chance that at most `k` of `n` independent cases miss a part of share `p`. -/
def fewMisses (n k : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ range (k + 1), (n.choose j : ℝ) * ((1 - p) ^ j * p ^ (n - j))

theorem fewMisses_zero_left (k : ℕ) (p : ℝ) : fewMisses 0 k p = 1 := by
  simp [fewMisses, sum_range_succ']

theorem fewMisses_zero_right (n : ℕ) (p : ℝ) : fewMisses n 0 p = p ^ n := by
  simp [fewMisses]

/-- Split by the first case. -/
theorem fewMisses_succ (n k : ℕ) (p : ℝ) :
    fewMisses (n + 1) (k + 1) p = p * fewMisses n (k + 1) p + (1 - p) * fewMisses n k p := by
  have h : ∀ j, ((n + 1).choose (j + 1) : ℝ) * ((1 - p) ^ (j + 1) * p ^ (n + 1 - (j + 1))) =
      p * ((n.choose (j + 1) : ℝ) * ((1 - p) ^ (j + 1) * p ^ (n - (j + 1)))) +
        (1 - p) * ((n.choose j : ℝ) * ((1 - p) ^ j * p ^ (n - j))) := by
    intro j
    rw [Nat.choose_succ_succ, Nat.add_sub_add_right, Nat.cast_add]
    rcases lt_or_ge j n with hj | hj
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hj
      rw [show j + m + 1 - j = m + 1 by omega, show j + m + 1 - (j + 1) = m by omega]
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : n < j + 1)]
      push_cast
      ring
  unfold fewMisses
  rw [sum_range_succ', sum_range_succ' _ (k + 1), sum_congr rfl fun j _ ↦ h j, sum_add_distrib,
    ← mul_sum, ← mul_sum]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, tsub_zero, pow_succ]
  ring

theorem fewMisses_nonneg (hp : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ fewMisses n k p :=
  sum_nonneg fun j _ ↦ by
    have := sub_nonneg.2 hp1
    positivity

/-- Allowing one more miss only helps. -/
theorem fewMisses_le_succ (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    fewMisses n k p ≤ fewMisses n (k + 1) p := by
  have := sub_nonneg.2 hp1
  unfold fewMisses
  rw [sum_range_succ _ (k + 1)]
  exact le_add_of_nonneg_right (by positivity)

/-- A larger share makes few misses more likely. -/
theorem fewMisses_mono (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    fewMisses n k p ≤ fewMisses n k q := by
  induction n generalizing k with
  | zero => simp only [fewMisses_zero_left, le_refl]
  | succ n ih =>
    cases k with
    | zero =>
      rw [fewMisses_zero_right, fewMisses_zero_right]
      exact pow_le_pow_left₀ hp hpq _
    | succ k =>
      rw [fewMisses_succ, fewMisses_succ]
      have h1 := mul_le_mul_of_nonneg_left (ih (k := k + 1)) (hp.trans hpq)
      have h2 := mul_le_mul_of_nonneg_left (ih (k := k)) (sub_nonneg.2 hq)
      have h3 := mul_le_mul_of_nonneg_left
        (fewMisses_le_succ (n := n) (k := k) hp (hpq.trans hq)) (sub_nonneg.2 hpq)
      linarith

/-- More cases make few misses less likely. -/
theorem fewMisses_succ_le (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    fewMisses (n + 1) k p ≤ fewMisses n k p := by
  cases k with
  | zero =>
    rw [fewMisses_zero_right, fewMisses_zero_right, pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hp n) hp1
  | succ k =>
    rw [fewMisses_succ]
    have := mul_le_mul_of_nonneg_left
      (fewMisses_le_succ (n := n) (k := k) hp hp1) (sub_nonneg.2 hp1)
    linarith

theorem fewMisses_antitone (hp : 0 ≤ p) (hp1 : p ≤ 1) : Antitone fun n ↦ fewMisses n k p :=
  antitone_nat_of_succ_le fun _ ↦ fewMisses_succ_le hp hp1

theorem continuous_fewMisses (n k : ℕ) : Continuous (fewMisses n k) := by
  unfold fewMisses
  fun_prop

/-! ### Counting misses among independent samples -/

section Count

variable {α : Type*} [MeasurableSpace α]

open Classical in
/-- Among `n` independent samples at most `k` miss the set `A` with chance
`fewMisses n k (μ.real A)`. -/
theorem measureReal_few_misses (μ : Measure α) [IsProbabilityMeasure μ] {A : Set α}
    (hA : MeasurableSet A) :
    (Measure.pi fun _ : Fin n ↦ μ).real {x | #{i | x i ∉ A} ≤ k} = fewMisses n k (μ.real A) := by
  let B : Finset (Fin n) → Set (Fin n → α) := fun s ↦ Set.pi univ fun i ↦ if i ∈ s then Aᶜ else A
  have hmem : ∀ s x, x ∈ B s ↔ ({i | x i ∉ A} : Finset (Fin n)) = s := by
    intro s x
    simp only [B, Set.mem_pi, Set.mem_univ, true_implies, Finset.ext_iff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine forall_congr' fun i ↦ ?_
    by_cases hi : i ∈ s <;> simp [hi]
  have hset : {x : Fin n → α | #{i | x i ∉ A} ≤ k} =
      ⋃ s ∈ (Finset.univ.filter fun s : Finset (Fin n) ↦ #s ≤ k), B s := by
    ext x
    simp only [Set.mem_iUnion, hmem, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop,
      exists_eq_right']
    rfl
  have hB : ∀ s, (Measure.pi fun _ : Fin n ↦ μ).real (B s) =
      (1 - μ.real A) ^ #s * μ.real A ^ (n - #s) := by
    intro s
    rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    have : ∀ i, (μ (if i ∈ s then Aᶜ else A)).toReal =
        if i ∈ s then 1 - μ.real A else μ.real A := by
      intro i
      split_ifs
      · exact probReal_compl_eq_one_sub hA
      · rfl
    simp_rw [this]
    rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, Finset.univ_inter,
      show ({i | i ∉ s} : Finset (Fin n)) = sᶜ by ext; simp, card_compl, Fintype.card_fin]
  rw [hset, measureReal_biUnion_finset]
  · simp_rw [hB]
    rw [← sum_fiberwise_of_maps_to (t := range (k + 1)) (g := fun s : Finset (Fin n) ↦ #s)
      fun s hs ↦ mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hs).2)]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj' : j ≤ k := Nat.le_of_lt_succ (mem_range.1 hj)
    have hf : ((Finset.univ.filter fun s : Finset (Fin n) ↦ #s ≤ k).filter fun s ↦ #s = j) =
        powersetCard j Finset.univ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_powersetCard,
        Finset.subset_univ]
      constructor
      · exact fun h ↦ h.2
      · exact fun h ↦ ⟨h.trans_le hj', h⟩
    rw [hf, sum_congr rfl fun s hs ↦ by rw [(mem_powersetCard.1 hs).2], sum_const,
      card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  · intro s _ t _ hst
    refine Set.disjoint_left.2 fun x hs ht ↦ hst ?_
    rw [← (hmem s x).1 hs, ← (hmem t x).1 ht]
  · refine fun s _ ↦ MeasurableSet.univ_pi fun i ↦ ?_
    split_ifs
    exacts [hA.compl, hA]

end Count

/-! ### Upper limits -/

/-- From `n` independent samples of any law, of which up to `k` were changed into anything, the rule
`U` states a limit that covers less than the share `p` of cases with chance at most `δ`. -/
def IsUpperLimit (n k : ℕ) (p δ : ℝ) (U : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ μ : Measure ℝ, IsProbabilityMeasure μ → (Measure.pi fun _ : Fin n ↦ μ).real
    {x | ∃ (S : Finset (Fin n)) (y : Fin n → ℝ), #S ≤ k ∧ (∀ i ∉ S, y i = x i) ∧
      μ.real (Iic (U y)) < p} ≤ δ

/-- The values whose limit covers less than `p` have together at most the share `p`. -/
theorem measureReal_low_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hp : 0 ≤ p) :
    MeasurableSet {t | μ.real (Iic t) < p} ∧ μ.real {t | μ.real (Iic t) < p} ≤ p := by
  have hmono : Monotone fun t ↦ μ.real (Iic t) := fun _ _ h ↦ measureReal_mono (Iic_subset_Iic.2 h)
  have hA : MeasurableSet {t | μ.real (Iic t) < p} := hmono.measurable measurableSet_Iio
  refine ⟨hA, ?_⟩
  by_contra! h
  have h' : ENNReal.ofReal p < μ {t | μ.real (Iic t) < p} := by
    rwa [ENNReal.ofReal_lt_iff_lt_toReal hp (measure_ne_top _ _)]
  obtain ⟨K, hKA, hK, hpK⟩ := hA.exists_lt_isCompact h'
  have hne : K.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty.1 hne, measure_empty] at hpK
    exact not_lt_bot hpK
  obtain ⟨t, htK, ht⟩ := hK.exists_isGreatest hne
  have h1 : μ.real (Iic t) < p := hKA htK
  have h2 : μ K ≤ μ (Iic t) := measure_mono fun _ hs ↦ ht hs
  have h3 := (ENNReal.ofReal_lt_iff_lt_toReal hp (measure_ne_top _ _)).1 (hpK.trans_le h2)
  exact lt_asymm h1 h3

/-- The largest sample is an upper limit as soon as `fewMisses n k p ≤ δ`. -/
theorem isUpperLimit_largest (hp : 0 ≤ p) (hp1 : p ≤ 1) (h : fewMisses n k p ≤ δ) :
    IsUpperLimit n k p δ fun y ↦ ⨆ i, y i := by
  classical
  intro μ hμ
  obtain ⟨hA, hle⟩ := measureReal_low_le μ hp
  calc (Measure.pi fun _ : Fin n ↦ μ).real _
      ≤ (Measure.pi fun _ : Fin n ↦ μ).real
          {x | #{i | x i ∉ {t | μ.real (Iic t) < p}} ≤ k} := by
        refine measureReal_mono ?_
        rintro x ⟨S, y, hS, hy, hlow⟩
        refine (card_le_card fun i hi ↦ ?_).trans hS
        by_contra hiS
        refine (mem_filter.1 hi).2 (lt_of_le_of_lt (measureReal_mono (Iic_subset_Iic.2 ?_)) hlow)
        rw [← hy i hiS]
        exact le_ciSup (Set.finite_range y).bddAbove i
    _ = fewMisses n k (μ.real {t | μ.real (Iic t) < p}) := measureReal_few_misses μ hA
    _ ≤ fewMisses n k p := fewMisses_mono measureReal_nonneg hle hp1
    _ ≤ δ := h

/-- A rule must survive a law that puts a share `q` just below `p` at `0` and the rest above the
limit that the rule states when all samples are `0`. -/
theorem fewMisses_le_of_isUpperLimit_of_lt {U : (Fin n → ℝ) → ℝ} (h : IsUpperLimit n k p δ U)
    (hq : 0 ≤ q) (hqp : q < p) (hp1 : p ≤ 1) : fewMisses n k q ≤ δ := by
  classical
  have hq1 : q ≤ 1 := hqp.le.trans hp1
  set M : ℝ := max (U fun _ ↦ 0) 0 + 1 with hM
  have hM0 : M ≠ 0 := by
    have := le_max_right (U fun _ ↦ 0) 0
    linarith
  have hMU : U (fun _ ↦ 0) < M := by
    have := le_max_left (U fun _ ↦ 0) 0
    linarith
  let μ : Measure ℝ := ENNReal.ofReal q • Measure.dirac 0 + ENNReal.ofReal (1 - q) • Measure.dirac M
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hq (sub_nonneg.2 hq1), add_sub_cancel, ENNReal.ofReal_one]⟩
  have h0 : μ.real {0} = q := by
    simp only [μ, measureReal_def, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
      Set.mem_singleton_iff, hM0, ite_true, ite_false, Pi.one_apply, mul_one, mul_zero, add_zero]
    exact ENNReal.toReal_ofReal hq
  have hU : μ.real (Iic (U fun _ ↦ 0)) ≤ q := by
    simp only [μ, measureReal_def, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_apply, Set.mem_Iic, not_le.2 hMU,
      ite_false, Pi.one_apply, mul_zero, add_zero]
    refine ENNReal.toReal_le_of_le_ofReal hq ?_
    split_ifs
    · rw [mul_one]
    · rw [mul_zero]; exact zero_le _
  rw [← h0, ← measureReal_few_misses μ (measurableSet_singleton 0)]
  refine le_trans (measureReal_mono ?_) (h μ hμ)
  intro x hx
  refine ⟨({i | x i ∉ ({0} : Set ℝ)} : Finset (Fin n)), fun _ ↦ 0, hx, fun i hi ↦ ?_,
    hU.trans_lt hqp⟩
  simpa [eq_comm] using hi

/-- **Few samples cannot be enough.** Any rule needs `fewMisses n k p ≤ δ`. -/
theorem fewMisses_le_of_isUpperLimit {U : (Fin n → ℝ) → ℝ} (h : IsUpperLimit n k p δ U)
    (hp : 0 < p) (hp1 : p ≤ 1) : fewMisses n k p ≤ δ := by
  refine le_of_tendsto (((continuous_fewMisses n k).tendsto p).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsLT hp] with q hq
  exact fewMisses_le_of_isUpperLimit_of_lt h hq.1.le hq.2 hp1

/-- Some rule states an upper limit with `k` changed samples if and only if
`fewMisses n k p ≤ δ`. -/
theorem exists_isUpperLimit_iff (hp : 0 < p) (hp1 : p ≤ 1) :
    (∃ U, IsUpperLimit n k p δ U) ↔ fewMisses n k p ≤ δ :=
  ⟨fun ⟨_, h⟩ ↦ fewMisses_le_of_isUpperLimit h hp hp1,
    fun h ↦ ⟨_, isUpperLimit_largest hp.le hp1 h⟩⟩

/-- The largest sample works whenever any rule does. -/
theorem isUpperLimit_largest_iff (hp : 0 < p) (hp1 : p ≤ 1) :
    IsUpperLimit n k p δ (fun y ↦ ⨆ i, y i) ↔ ∃ U, IsUpperLimit n k p δ U :=
  ⟨fun h ↦ ⟨_, h⟩, fun ⟨_, h⟩ ↦
    isUpperLimit_largest hp.le hp1 (fewMisses_le_of_isUpperLimit h hp hp1)⟩

/-- The fewest samples are `n + 1` when that many are enough and `n` are not. -/
theorem isLeast_samples (hp : 0 < p) (hp1 : p ≤ 1) (h : fewMisses (n + 1) k p ≤ δ)
    (h' : δ < fewMisses n k p) :
    IsLeast {n | ∃ U, IsUpperLimit n k p δ U} (n + 1) := by
  refine ⟨(exists_isUpperLimit_iff hp hp1).2 h, fun m hm ↦ ?_⟩
  have hm' := (exists_isUpperLimit_iff hp hp1).1 hm
  by_contra! hlt
  exact absurd (h'.trans_le (fewMisses_antitone (k := k) hp.le hp1 (Nat.le_of_lt_succ hlt)))
    (not_lt.2 hm')

/-- A limit for 95 percent of cases with confidence 95 percent takes 59 samples when none is
changed, 93 when one may be and 124 when two may be. -/
theorem samples_95_95 :
    IsLeast {n | ∃ U, IsUpperLimit n 0 (19 / 20) (1 / 20) U} 59 ∧
      IsLeast {n | ∃ U, IsUpperLimit n 1 (19 / 20) (1 / 20) U} 93 ∧
      IsLeast {n | ∃ U, IsUpperLimit n 2 (19 / 20) (1 / 20) U} 124 := by
  refine ⟨isLeast_samples ?_ ?_ ?_ ?_, isLeast_samples ?_ ?_ ?_ ?_,
    isLeast_samples ?_ ?_ ?_ ?_⟩ <;>
  norm_num [fewMisses, sum_range_succ, Nat.choose_two_right]

end WaveLib.Recovery
