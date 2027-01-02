/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: 0BSD
Authors: Sven Hardy Benson
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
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
* `isUpperLimit_of_card_le`, `fewMisses_le_of_leaves_out`: a rule that leaves out the `d` largest
  samples needs as many as if `k + d` could be changed.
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

variable {n k d : ℕ} {p q δ : ℝ}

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

/-- A rule whose limit at most `d` samples exceed is an upper limit as soon as
`fewMisses n (k + d) p ≤ δ`. -/
theorem isUpperLimit_of_card_le {U : (Fin n → ℝ) → ℝ} (hU : ∀ y, #{i | U y < y i} ≤ d)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (h : fewMisses n (k + d) p ≤ δ) : IsUpperLimit n k p δ U := by
  classical
  intro μ hμ
  obtain ⟨hA, hle⟩ := measureReal_low_le μ hp
  calc (Measure.pi fun _ : Fin n ↦ μ).real _
      ≤ (Measure.pi fun _ : Fin n ↦ μ).real
          {x | #{i | x i ∉ {t | μ.real (Iic t) < p}} ≤ k + d} := by
        refine measureReal_mono ?_
        rintro x ⟨S, y, hS, hy, hlow⟩
        refine (card_le_card (t := S ∪ {i | U y < y i}) fun i hi ↦ ?_).trans
          ((card_union_le _ _).trans (add_le_add hS (hU y)))
        by_contra hi'
        rw [Finset.mem_union, not_or, Finset.mem_filter, not_and, not_lt] at hi'
        refine (Finset.mem_filter.1 hi).2
          (lt_of_le_of_lt (measureReal_mono (Iic_subset_Iic.2 ?_)) hlow)
        rw [← hy i hi'.1]
        exact hi'.2 (Finset.mem_univ i)
    _ = fewMisses n (k + d) (μ.real {t | μ.real (Iic t) < p}) := measureReal_few_misses μ hA
    _ ≤ fewMisses n (k + d) p := fewMisses_mono measureReal_nonneg hle hp1
    _ ≤ δ := h

/-- The largest sample is an upper limit as soon as `fewMisses n k p ≤ δ`. -/
theorem isUpperLimit_largest (hp : 0 ≤ p) (hp1 : p ≤ 1) (h : fewMisses n k p ≤ δ) :
    IsUpperLimit n k p δ fun y ↦ ⨆ i, y i := by
  refine isUpperLimit_of_card_le (d := 0) (fun y ↦ ?_) hp hp1 h
  rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
  exact fun i _ ↦ not_lt.2 (le_ciSup (Set.finite_range y).bddAbove i)

/-- There is a law with the share `q` at `a` and the rest at `b`. -/
theorem exists_two_point_law {a b : ℝ} (hab : a ≠ b) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ.real {a} = q ∧ μ.real {b} = 1 - q := by
  refine ⟨ENNReal.ofReal q • Measure.dirac a + ENNReal.ofReal (1 - q) • Measure.dirac b,
    ⟨?_⟩, ?_, ?_⟩
  · simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hq (sub_nonneg.2 hq1), add_sub_cancel, ENNReal.ofReal_one]
  · simp only [measureReal_def, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
      Set.mem_singleton_iff, hab.symm, ite_true, ite_false, Pi.one_apply, mul_one, mul_zero,
      add_zero]
    exact ENNReal.toReal_ofReal hq
  · simp only [measureReal_def, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
      Set.mem_singleton_iff, hab, ite_true, ite_false, Pi.one_apply, mul_one, mul_zero,
      zero_add]
    exact ENNReal.toReal_ofReal (sub_nonneg.2 hq1)

/-- A law with the share `q` at `0` and the rest at `M > 0` defeats every rule whose limit stays
below `M` when at most `d` samples are not `0`. -/
theorem fewMisses_le_of_lt {U : (Fin n → ℝ) → ℝ} {M : ℝ} (h : IsUpperLimit n k p δ U) (hM : 0 < M)
    (hU : ∀ y : Fin n → ℝ, (∀ i, y i = 0 ∨ y i = M) → #{i | y i ≠ 0} ≤ d → U y < M)
    (hq : 0 ≤ q) (hqp : q < p) (hp1 : p ≤ 1) : fewMisses n (k + d) q ≤ δ := by
  classical
  have hq1 : q ≤ 1 := hqp.le.trans hp1
  obtain ⟨μ, hμ, h0, h1⟩ := exists_two_point_law hM.ne hq hq1
  have hae : ∀ᵐ x ∂Measure.pi fun _ : Fin n ↦ μ, ∀ i, x i = 0 ∨ x i = M := by
    rw [ae_all_iff]
    intro i
    have h2 : ∀ᵐ t ∂μ, t = 0 ∨ t = M := by
      have h3 : μ.real ({0} ∪ {M}) = 1 := by
        rw [measureReal_union (Set.disjoint_singleton.2 hM.ne) (measurableSet_singleton _), h0, h1,
          add_sub_cancel]
      have h4 := (prob_compl_eq_zero_iff
        ((measurableSet_singleton (0 : ℝ)).union (measurableSet_singleton M))).2
          ((ENNReal.toReal_eq_one_iff _).1 h3)
      exact h4
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ μ) i).ae h2
  have hlow : ∀ u < M, μ.real (Iic u) ≤ q := by
    intro u hu
    refine (measureReal_mono (t := {M}ᶜ) fun t ht hM' ↦ ?_).trans_eq ?_
    · rw [Set.mem_singleton_iff.1 hM'] at ht
      exact (ht.trans_lt hu).false
    · rw [probReal_compl_eq_one_sub (measurableSet_singleton M), h1, sub_sub_cancel]
  rw [← h0, ← measureReal_few_misses μ (measurableSet_singleton 0)]
  refine le_trans ?_ (h μ hμ)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hae] with x hx hcard
  obtain ⟨S, hS, hSk, hSd⟩ : ∃ S ⊆ ({i | x i ∉ ({0} : Set ℝ)} : Finset (Fin n)), #S ≤ k ∧
      #(({i | x i ∉ ({0} : Set ℝ)} : Finset (Fin n)) \ S) ≤ d := by
    obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq
      (min_le_right k #({i | x i ∉ ({0} : Set ℝ)} : Finset (Fin n)))
    have h5 : #({i | x i ∉ ({0} : Set ℝ)} : Finset (Fin n)) ≤ k + d := hcard
    exact ⟨S, hS, by omega, by rw [card_sdiff_of_subset hS]; omega⟩
  refine ⟨S, fun i ↦ if i ∈ S then 0 else x i, hSk, fun i hi ↦ by simp only [hi, ite_false],
    (hlow _ (hU _ (fun i ↦ ?_) ((card_le_card fun i hi ↦ ?_).trans hSd))).trans_lt hqp⟩
  · split_ifs
    exacts [Or.inl rfl, hx i]
  · have hi' := (Finset.mem_filter.1 hi).2
    by_cases hiS : i ∈ S
    · simp [hiS] at hi'
    · rw [Finset.mem_sdiff, Finset.mem_filter]
      simp only [hiS, ite_false] at hi'
      exact ⟨⟨Finset.mem_univ i, hi'⟩, hiS⟩

/-- What holds for every share just below `p` holds for `p`. -/
theorem fewMisses_le_of_forall_lt (hp : 0 < p) (h : ∀ q, 0 ≤ q → q < p → fewMisses n k q ≤ δ) :
    fewMisses n k p ≤ δ := by
  refine le_of_tendsto (x := 𝓝[<] p) (((continuous_fewMisses n k).tendsto p).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsLT hp] with q hq
  exact h q hq.1.le hq.2

/-- **Few samples cannot be enough.** Any rule needs `fewMisses n k p ≤ δ`. -/
theorem fewMisses_le_of_isUpperLimit {U : (Fin n → ℝ) → ℝ} (h : IsUpperLimit n k p δ U)
    (hp : 0 < p) (hp1 : p ≤ 1) : fewMisses n k p ≤ δ := by
  refine fewMisses_le_of_forall_lt hp fun q hq hqp ↦ ?_
  have h1 := le_max_left (U fun _ ↦ 0) 0
  have h2 := le_max_right (U fun _ ↦ 0) 0
  refine fewMisses_le_of_lt (d := 0) (M := max (U fun _ ↦ 0) 0 + 1) h (by linarith)
    (fun y _ hy ↦ ?_) hq hqp hp1
  rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff] at hy
  have : y = fun _ ↦ 0 := funext fun i ↦ not_not.1 (hy (Finset.mem_univ i))
  rw [this]
  linarith

/-- **Leaving out the largest samples is not free.** A rule that answers `0` when at most `d`
samples are not `0`, such as the largest sample but `d`, needs `fewMisses n (k + d) p ≤ δ`. -/
theorem fewMisses_le_of_leaves_out {U : (Fin n → ℝ) → ℝ} (h : IsUpperLimit n k p δ U)
    (hU : ∀ y : Fin n → ℝ, #{i | y i ≠ 0} ≤ d → U y ≤ 0) (hp : 0 < p) (hp1 : p ≤ 1) :
    fewMisses n (k + d) p ≤ δ :=
  fewMisses_le_of_forall_lt hp fun _ hq hqp ↦
    fewMisses_le_of_lt h one_pos (fun y _ hy ↦ (hU y hy).trans_lt one_pos) hq hqp hp1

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
