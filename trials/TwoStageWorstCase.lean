-- SPDX-License-Identifier: 0BSD
import CancerLib.Trials.UnequalChances

/-!
# Error level of a two-stage trial when patients have unequal response chances

A two-stage design is planned as if every patient responds with the same chance `p₀`. Here each
patient may have a different chance, and only the average chance within each stage is known.

`worstTwo` is a finite check in natural numbers. When it returns `true`, no unequal chances with
the given stage averages push the expected score above `V / D` (`meanScore_le_of_worstTwo`), and
for scores that grow with the counts averages below the given ones are covered as well
(`meanScore_le_of_worstTwo_of_le`). `measureReal_successes` turns the expected score into the
probability of an event for independent responses.

Two-stage designs: R. Simon, *Optimal two-stage designs for phase II clinical trials*, Control.
Clin. Trials 10 (1989), 1-10. These are statements about a mathematical model. They are not advice
on how to run a trial.
-/

namespace CancerLib.Trials

open Finset MeasureTheory ProbabilityTheory

/-! ### From scores to probabilities -/

section Probability

variable {ι Ω : Type*} [DecidableEq ι] [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}

open Classical in
/-- For independent events, the probability that the set of successes has property `P` is the
expected value of the indicator of `P`. -/
theorem measureReal_successes [IsProbabilityMeasure μ] {A : ι → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) (hind : iIndepSet A μ) (P : Finset ι → Prop) :
    μ.real {ω | P {i | ω ∈ A i}} =
      meanScore (fun i ↦ μ.real (A i)) fun s ↦ if P s then 1 else 0 := by
  let E (s : Finset ι) : Set Ω := ⋂ i, if i ∈ s then A i else (A i)ᶜ
  have hE (s : Finset ι) (ω : Ω) : ω ∈ E s ↔ ({i | ω ∈ A i} : Finset ι) = s := by
    simp only [E, Set.mem_iInter, Finset.ext_iff, mem_filter, mem_univ, true_and]
    refine forall_congr' fun i ↦ ?_
    by_cases h : i ∈ s <;> simp [h]
  have hEm (s : Finset ι) : MeasurableSet (E s) := by
    refine MeasurableSet.iInter fun i ↦ ?_
    split_ifs
    · exact hA i
    · exact (hA i).compl
  have hμE (s : Finset ι) : μ.real (E s) =
      ∏ i, if i ∈ s then μ.real (A i) else 1 - μ.real (A i) := by
    have h1 : μ (E s) = ∏ i, μ (if i ∈ s then A i else (A i)ᶜ) := by
      refine iIndep.meas_iInter hind fun i ↦ ?_
      have h2 : MeasurableSet[MeasurableSpace.generateFrom {A i}] (A i) :=
        MeasurableSpace.measurableSet_generateFrom rfl
      split_ifs
      · exact h2
      · exact h2.compl
    rw [measureReal_def, h1, ENNReal.toReal_prod]
    refine prod_congr rfl fun i _ ↦ ?_
    split_ifs
    · rfl
    · exact probReal_compl_eq_one_sub (hA i)
  have hU : {ω | P {i | ω ∈ A i}} = ⋃ s ∈ (univ.filter P : Finset (Finset ι)), E s := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_filter, mem_univ, true_and, exists_prop, hE]
    exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨s, h, hs⟩ ↦ hs ▸ h⟩
  rw [hU, measureReal_biUnion_finset (fun s _ t _ hst ↦ ?_) fun s _ ↦ hEm s, sum_filter, meanScore,
    meanOn, powerset_univ]
  · refine sum_congr rfl fun s _ ↦ ?_
    rw [hμE]
    split_ifs <;> simp
  · exact Set.disjoint_left.2 fun ω h1 h2 ↦ hst (((hE s ω).1 h1).symm.trans ((hE t ω).1 h2))

end Probability

/-! ### The finite check -/

/-- One backward step of `runMean` on a list of values, in integer weights. -/
def pass (w u : ℕ) (l : List ℕ) : List ℕ := List.zipWith (fun x y ↦ w * x + u * y) l l.tail

/-- Total weight of `f` after `m` trials with failure weight `w` and success weight `u`. -/
def evalBlock (w u m : ℕ) (f : ℕ → ℕ) : ℕ :=
  ((pass w u)^[m] ((List.range (m + 1)).map f)).headD 0

/-- `k x`, with `x` evaluated first, so that the kernel computes it once. -/
def withValue (x : ℕ) (k : ℕ → Bool) : Bool :=
  match x with
  | 0 => k 0
  | n + 1 => k (n + 1)

/-- `k l`, with the entries of `l` evaluated first. -/
def withValues : List ℕ → (List ℕ → Bool) → Bool
  | [], k => k []
  | x :: l, k => withValue x fun y ↦ withValues l fun l' ↦ k (y :: l')

theorem withValue_eq (x : ℕ) (k : ℕ → Bool) : withValue x k = k x := by
  cases x <;> rfl

theorem withValues_eq (l : List ℕ) (k : List ℕ → Bool) : withValues l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => rw [withValues, withValue_eq, ih]

/-- `o` sure successes and `m` equal trials can have `s / d` expected successes. -/
def feasible (s d o m : ℕ) : Bool := decide (o * d ≤ s ∧ s ≤ (o + m) * d)

/-- Whether the score `f k₁ k₂` of the success counts has expected value at most `V / D` at every
candidate for the worst case, with `s₁ / d` and `s₂ / d` expected successes among `n₁` and `n₂`
patients. -/
def worstTwo (f : ℕ → ℕ → ℕ) (n₁ n₂ s₁ s₂ d V D : ℕ) : Bool :=
  (List.range (n₂ + 1)).all fun o₂ ↦ (List.range (n₂ - o₂ + 1)).all fun m₂ ↦
    !feasible s₂ d o₂ m₂ ||
      (withValues ((List.range (n₁ + 1)).map fun k ↦
        evalBlock ((o₂ + m₂) * d - s₂) (s₂ - o₂ * d) m₂ fun j ↦ f k (o₂ + j)) fun L ↦
      (List.range (n₁ + 1)).all fun o₁ ↦ (List.range (n₁ - o₁ + 1)).all fun m₁ ↦
        !feasible s₁ d o₁ m₁ ||
          decide (evalBlock ((o₁ + m₁) * d - s₁) (s₁ - o₁ * d) m₁ (fun j ↦ L.getD (o₁ + j) 0) * D
            ≤ V * ((m₁ * d) ^ m₁ * (m₂ * d) ^ m₂)))

private def runNat (w u : ℕ) : ℕ → (ℕ → ℕ) → ℕ → ℕ
  | 0, f, j => f j
  | m + 1, f, j => w * runNat w u m f j + u * runNat w u m f (j + 1)

private theorem pass_map_range (w u K : ℕ) (g : ℕ → ℕ) :
    pass w u ((List.range (K + 1)).map g) =
      (List.range K).map fun j ↦ w * g j + u * g (j + 1) := by
  refine List.ext_getElem (by simp [pass]) fun i h1 h2 ↦ ?_
  simp [pass]

private theorem iterate_pass (w u L : ℕ) (f : ℕ → ℕ) {m : ℕ} (hm : m ≤ L) :
    (pass w u)^[m] ((List.range (L + 1)).map f) =
      (List.range (L - m + 1)).map (runNat w u m f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih (by omega), pass_map_range,
      show L - (m + 1) + 1 = L - m by omega]
    rfl

private theorem evalBlock_eq (w u m : ℕ) (f : ℕ → ℕ) : evalBlock w u m f = runNat w u m f 0 := by
  simp [evalBlock, iterate_pass w u m f le_rfl]

private theorem cast_runNat {w u : ℕ} {t x : ℝ} (hw : (w : ℝ) = t * (1 - x))
    (hu : (u : ℝ) = t * x) (m : ℕ) (f : ℕ → ℕ) (j : ℕ) :
    (runNat w u m f j : ℝ) = t ^ m * runMean x m (fun i ↦ (f i : ℝ)) j := by
  induction m generalizing j with
  | zero => simp [runNat, runMean]
  | succ m ih =>
    rw [runNat, runMean]
    push_cast
    rw [ih, ih, hw, hu]
    ring

theorem cast_evalBlock {w u : ℕ} {t x : ℝ} (hw : (w : ℝ) = t * (1 - x))
    (hu : (u : ℝ) = t * x) (m : ℕ) (f : ℕ → ℕ) :
    (evalBlock w u m f : ℝ) = t ^ m * runMean x m (fun i ↦ (f i : ℝ)) 0 := by
  rw [evalBlock_eq, cast_runNat hw hu]

theorem runMean_congr (x : ℝ) {m : ℕ} {f g : ℕ → ℝ} {j : ℕ}
    (h : ∀ i ≤ m, f (j + i) = g (j + i)) : runMean x m f j = runMean x m g j := by
  induction m generalizing j with
  | zero => simpa [runMean] using h 0 le_rfl
  | succ m ih =>
    rw [runMean, runMean, ih fun i hi ↦ h i (by omega),
      ih fun i hi ↦ by simpa only [add_assoc, add_comm 1 i] using h (i + 1) (by omega)]

theorem runMean_mul_left (x c : ℝ) (m : ℕ) (f : ℕ → ℝ) (j : ℕ) :
    runMean x m (fun i ↦ c * f i) j = c * runMean x m f j := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih => rw [runMean, runMean, ih, ih]; ring

private theorem pow_mul_pos (m : ℕ) {d : ℕ} (hd : 0 < d) : (0 : ℝ) < ((m * d : ℕ) : ℝ) ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have : 0 < m * d := Nat.mul_pos hm hd
    positivity

/-- What the check says about one candidate. -/
private theorem le_of_worstTwo {f : ℕ → ℕ → ℕ} {n₁ n₂ s₁ s₂ d V D : ℕ} (hd : 0 < d) (hD : 0 < D)
    (h : worstTwo f n₁ n₂ s₁ s₂ d V D = true) {o₁ m₁ o₂ m₂ : ℕ} {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ Set.Icc 0 1) (hx₂ : x₂ ∈ Set.Icc 0 1) (h₁ : o₁ + m₁ ≤ n₁) (h₂ : o₂ + m₂ ≤ n₂)
    (hs₁ : (o₁ + m₁ * x₁ : ℝ) = s₁ / d) (hs₂ : (o₂ + m₂ * x₂ : ℝ) = s₂ / d) :
    runMean x₁ m₁ (fun i ↦ runMean x₂ m₂ (fun j ↦ (f (o₁ + i) (o₂ + j) : ℝ)) 0) 0 ≤ V / D := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have key {o m s : ℕ} {x : ℝ} (hx : x ∈ Set.Icc 0 1) (hs : (o + m * x : ℝ) = s / d) :
      o * d ≤ s ∧ s ≤ (o + m) * d ∧ (((o + m) * d - s : ℕ) : ℝ) = (m * d : ℕ) * (1 - x) ∧
        ((s - o * d : ℕ) : ℝ) = (m * d : ℕ) * x := by
    have h1 : (s : ℝ) = (o + m * x) * d := by rw [hs]; field_simp
    have h2 : o * d ≤ s := by
      have : ((o * d : ℕ) : ℝ) ≤ s := by
        push_cast
        nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hx.1) hd'.le]
      exact_mod_cast this
    have h3 : s ≤ (o + m) * d := by
      have : (s : ℝ) ≤ (((o + m) * d : ℕ) : ℝ) := by
        push_cast
        nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sub_nonneg.2 hx.2)) hd'.le]
      exact_mod_cast this
    refine ⟨h2, h3, ?_, ?_⟩
    · rw [Nat.cast_sub h3, h1]
      push_cast
      ring
    · rw [Nat.cast_sub h2, h1]
      push_cast
      ring
  obtain ⟨a1, a2, a3, a4⟩ := key hx₁ hs₁
  obtain ⟨b1, b2, b3, b4⟩ := key hx₂ hs₂
  simp only [worstTwo, List.all_eq_true, List.mem_range, withValues_eq, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at h
  have h4 := (h o₂ (by omega) m₂ (by omega)).resolve_left (by simp [feasible, b1, b2])
  have h5 := (h4 o₁ (by omega) m₁ (by omega)).resolve_left (by simp [feasible, a1, a2])
  have h6 : (evalBlock ((o₁ + m₁) * d - s₁) (s₁ - o₁ * d) m₁ (fun j ↦
      ((List.range (n₁ + 1)).map fun k ↦ evalBlock ((o₂ + m₂) * d - s₂) (s₂ - o₂ * d) m₂
        fun j ↦ f k (o₂ + j)).getD (o₁ + j) 0) : ℝ) =
      ((m₁ * d : ℕ) : ℝ) ^ m₁ * (((m₂ * d : ℕ) : ℝ) ^ m₂ *
        runMean x₁ m₁ (fun i ↦ runMean x₂ m₂ (fun j ↦ (f (o₁ + i) (o₂ + j) : ℝ)) 0) 0) := by
    rw [cast_evalBlock a3 a4, ← runMean_mul_left x₁ (((m₂ * d : ℕ) : ℝ) ^ m₂)]
    congr 1
    refine runMean_congr _ fun i hi ↦ ?_
    have h7 : o₁ + (0 + i) < n₁ + 1 := by omega
    rw [← cast_evalBlock b3 b4, List.getD_eq_getElem _ _ (by simpa using h7)]
    simp
  have h8 := pow_mul_pos m₁ hd
  have h9 := pow_mul_pos m₂ hd
  have h10 : (0 : ℝ) < D := by exact_mod_cast hD
  have h11 := (Nat.cast_le (α := ℝ)).2 h5
  rw [Nat.cast_mul, h6] at h11
  push_cast at h8 h9 h11
  rw [le_div_iff₀ h10]
  refine le_of_mul_le_mul_left ?_ (mul_pos h8 h9)
  linarith

/-! ### Two-stage designs -/

section TwoStage

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- Score of a trial from its success counts in stage one (`b i = false`) and stage two. -/
def stageScore (b : ι → Bool) (f : ℕ → ℕ → ℕ) (s : Finset ι) : ℝ :=
  f (tally b s false) (tally b s true)

theorem meanScore_stageScore_eq_countMean (b : ι → Bool) (f : ℕ → ℕ → ℕ) (p : ι → ℝ) :
    meanScore p (stageScore b f) =
      countMean b (fun k ↦ (f (k false) (k true) : ℝ)) p
        (({i | b i = false} : Finset ι) ∪ (({i | b i = true} : Finset ι) ∪ ∅)) 0 := by
  have h : ({i | b i = false} : Finset ι) ∪ (({i | b i = true} : Finset ι) ∪ ∅) = univ := by
    ext i
    cases hb : b i <;> simp [hb]
  rw [h, countMean, meanScore]
  simp only [zero_add]
  rfl

private theorem disjoint_stages (b : ι → Bool) :
    Disjoint ({i | b i = false} : Finset ι) (({i | b i = true} : Finset ι) ∪ ∅) := by
  rw [union_empty]
  exact disjoint_filter.2 fun i _ h1 h2 ↦ by simp [h1] at h2

/-- Expected score when all patients of one stage have the same chance. -/
theorem meanScore_stageScore_const {b : ι → Bool} (f : ℕ → ℕ → ℕ) {p : ι → ℝ} {x y : ℝ}
    (hx : ∀ i, b i = false → p i = x) (hy : ∀ i, b i = true → p i = y) :
    meanScore p (stageScore b f) = runMean x #{i | b i = false}
      (fun i ↦ runMean y #{i | b i = true} (fun j ↦ (f i j : ℝ)) 0) 0 := by
  rw [meanScore_stageScore_eq_countMean,
    countMean_union (fun i hi ↦ ⟨(mem_filter.1 hi).2, hx i (mem_filter.1 hi).2⟩)
      (disjoint_stages b)]
  congr 1
  ext i
  rw [countMean_union (fun i hi ↦ ⟨(mem_filter.1 hi).2, hy i (mem_filter.1 hi).2⟩)
    (disjoint_empty_right _)]
  simp

/-- **Worst case of a two-stage design.** If the finite check passes, then no response chances with
the given average in each stage have an expected score above `V / D`. -/
theorem meanScore_le_of_worstTwo {b : ι → Bool} {f : ℕ → ℕ → ℕ} {n₁ n₂ s₁ s₂ d V D : ℕ}
    (hd : 0 < d) (hD : 0 < D) (h : worstTwo f n₁ n₂ s₁ s₂ d V D = true)
    (hn₁ : #{i | b i = false} = n₁) (hn₂ : #{i | b i = true} = n₂) {p : ι → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (h₁ : ∑ i with b i = false, p i = s₁ / d)
    (h₂ : ∑ i with b i = true, p i = s₂ / d) : meanScore p (stageScore b f) ≤ V / D := by
  have hsym : BlockSymmetric b (stageScore b f) :=
    blockSymmetric_tally b fun k ↦ (f (k false) (k true) : ℝ)
  obtain ⟨q, hq, hsum, hle, heq⟩ := exists_equal_inside hsym hp
  refine hle.trans ?_
  have hE (c : Bool) : ∀ i ∈ ({i | b i = c} : Finset ι), ∀ j ∈ ({i | b i = c} : Finset ι),
      q i ∈ Set.Ioo 0 1 → q j ∈ Set.Ioo 0 1 → q i = q j := fun i hi j hj ↦
    heq i j ((mem_filter.1 hi).2.trans (mem_filter.1 hj).2.symm)
  obtain ⟨o₁, m₁, x₁, hx₁, hc₁, hs₁, he₁⟩ := exists_runMean_of_block
    (h := fun k ↦ (f (k false) (k true) : ℝ)) (fun i hi ↦ (mem_filter.1 hi).2)
    (disjoint_stages b) hq (hE false)
  obtain ⟨o₂, m₂, x₂, hx₂, hc₂, hs₂, he₂⟩ := exists_runMean_of_block
    (h := fun k ↦ (f (k false) (k true) : ℝ)) (fun i hi ↦ (mem_filter.1 hi).2)
    (disjoint_empty_right ({i | b i = true} : Finset ι)) hq (hE true)
  rw [hsum, h₁] at hs₁
  rw [hsum, h₂] at hs₂
  rw [meanScore_stageScore_eq_countMean, he₁]
  simp only [he₂, countMean_empty]
  have := le_of_worstTwo hd hD h hx₁ hx₂ (hc₁.trans hn₁.le) (hc₂.trans hn₂.le) hs₁ hs₂
  simpa using this

omit [DecidableEq ι] [Fintype ι] in
theorem tally_mono {κ : Type*} [DecidableEq κ] (b : ι → κ) (c : κ) :
    Monotone fun s : Finset ι ↦ tally b s c :=
  fun _ _ h ↦ card_le_card (filter_subset_filter _ h)

omit [DecidableEq ι] in
/-- Chances can be raised within `[0, 1]` until each stage reaches a given larger sum. -/
theorem exists_raise {κ : Type*} [DecidableEq κ] (b : ι → κ) {p : ι → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc 0 1) {S : κ → ℝ} (hS : ∀ c, ∑ i with b i = c, p i ≤ S c)
    (hS' : ∀ c, S c ≤ #{i | b i = c}) :
    ∃ q : ι → ℝ, (∀ i, q i ∈ Set.Icc 0 1) ∧ (∀ i, p i ≤ q i) ∧
      ∀ c, ∑ i with b i = c, q i = S c := by
  let G (c : κ) : ℝ := #{i | b i = c} - ∑ i with b i = c, p i
  let t (c : κ) : ℝ := (S c - ∑ i with b i = c, p i) / G c
  have hG (c : κ) : 0 ≤ G c := by linarith [hS c, hS' c]
  have ht0 (c : κ) : 0 ≤ t c := div_nonneg (sub_nonneg.2 (hS c)) (hG c)
  have ht1 (c : κ) : t c ≤ 1 := div_le_one_of_le₀ (by linarith [hS' c]) (hG c)
  refine ⟨fun i ↦ p i + t (b i) * (1 - p i), fun i ↦ ⟨?_, ?_⟩, fun i ↦ ?_, fun c ↦ ?_⟩
  · have := mul_nonneg (ht0 (b i)) (sub_nonneg.2 (hp i).2)
    linarith [(hp i).1]
  · have := mul_le_mul_of_nonneg_right (ht1 (b i)) (sub_nonneg.2 (hp i).2)
    linarith
  · have := mul_nonneg (ht0 (b i)) (sub_nonneg.2 (hp i).2)
    linarith
  · have h1 : ∑ i with b i = c, (p i + t (b i) * (1 - p i)) =
        ∑ i with b i = c, p i + t c * G c := by
      have h2 : ∑ i with b i = c, t (b i) * (1 - p i) = ∑ i with b i = c, t c * (1 - p i) :=
        sum_congr rfl fun i hi ↦ by rw [(mem_filter.1 hi).2]
      rw [sum_add_distrib, h2, ← mul_sum, sum_sub_distrib]
      simp [G]
    rw [h1]
    rcases (hG c).eq_or_lt with h0 | h0
    · have h2 : S c = ∑ i with b i = c, p i := by linarith [hS c, hS' c]
      rw [← h0, h2]
      ring
    · rw [div_mul_cancel₀ _ h0.ne']
      ring

/-- The same bound when the stage averages are only known to be at most the given ones, for a
score that grows with both counts. -/
theorem meanScore_le_of_worstTwo_of_le {b : ι → Bool} {f : ℕ → ℕ → ℕ} {n₁ n₂ s₁ s₂ d V D : ℕ}
    (hf : ∀ i i' j j', i ≤ i' → j ≤ j' → f i j ≤ f i' j')
    (hd : 0 < d) (hD : 0 < D) (h : worstTwo f n₁ n₂ s₁ s₂ d V D = true)
    (hn₁ : #{i | b i = false} = n₁) (hn₂ : #{i | b i = true} = n₂) (hs₁ : s₁ ≤ n₁ * d)
    (hs₂ : s₂ ≤ n₂ * d) {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (h₁ : ∑ i with b i = false, p i ≤ s₁ / d) (h₂ : ∑ i with b i = true, p i ≤ s₂ / d) :
    meanScore p (stageScore b f) ≤ V / D := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨q, hq, hpq, hsum⟩ := exists_raise b hp
    (S := fun c ↦ if c then (s₂ / d : ℝ) else s₁ / d)
    (by rintro (_ | _) <;> simpa) (by
      rintro (_ | _)
      · simp only [hn₁, Bool.false_eq_true, ite_false]
        rw [div_le_iff₀ hd']
        exact_mod_cast hs₁
      · simp only [hn₂, ite_true]
        rw [div_le_iff₀ hd']
        exact_mod_cast hs₂)
  refine (meanOn_mono hp hq hpq univ fun s t hst ↦ ?_).trans
    (meanScore_le_of_worstTwo hd hD h hn₁ hn₂ hq (by simpa using hsum false)
      (by simpa using hsum true))
  exact Nat.cast_le.2 (hf _ _ _ _ (tally_mono b false hst) (tally_mono b true hst))

/-- A design written `r₁/n₁ r/n`: go on to stage two after more than `r₁` responses, and call the
drug active after more than `r` responses in all. The score is `1` when it is called active. -/
def callsActive (r₁ r k₁ k₂ : ℕ) : ℕ := if r₁ < k₁ ∧ r < k₁ + k₂ then 1 else 0

theorem callsActive_mono (r₁ r : ℕ) (i i' j j' : ℕ) (hi : i ≤ i') (hj : j ≤ j') :
    callsActive r₁ r i j ≤ callsActive r₁ r i' j' := by
  unfold callsActive
  split_ifs <;> omega

end TwoStage

end CancerLib.Trials
