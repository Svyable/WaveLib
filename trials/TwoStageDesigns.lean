-- SPDX-License-Identifier: 0BSD
import CancerLib.Trials.TwoStageWorstCase

/-!
# Which averages protect the error level of a two-stage trial

Three two-stage designs, planned at a 5% error level, are checked for patients with
unequal response chances.

* `meanScore_le_equal_*`: if the average chance within each stage is at most the planned `p₀`, the
  chance of calling the drug active is never larger than for equal chances.
* `exists_drift_above`: it is not enough that the average over all patients is `p₀`. In the design
  `3/13 12/43` at `p₀ = 1/5`, a stage one average of `3/10` and a stage two average of `47/300`
  give more than 6.7% instead of 5%.
* `randomOrder_le_*`: the average over all patients is enough when stage one is a random group of
  the patients.

These are statements about a mathematical model. They are not advice on how to run a trial.
-/

namespace CancerLib.Trials

open Finset MeasureTheory ProbabilityTheory
open scoped Nat

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-! ### Equal chances are the worst case -/

/-- The weight of `f` under equal chances within each stage. -/
def equalTwo (f : ℕ → ℕ → ℕ) (n₁ n₂ w₁ u₁ w₂ u₂ : ℕ) : ℕ :=
  evalBlock w₁ u₁ n₁ fun k ↦ evalBlock w₂ u₂ n₂ (f k)

theorem cast_equalTwo (f : ℕ → ℕ → ℕ) (n₁ n₂ : ℕ) {w₁ u₁ w₂ u₂ : ℕ} {t₁ x₁ t₂ x₂ : ℝ}
    (hw₁ : (w₁ : ℝ) = t₁ * (1 - x₁)) (hu₁ : (u₁ : ℝ) = t₁ * x₁)
    (hw₂ : (w₂ : ℝ) = t₂ * (1 - x₂)) (hu₂ : (u₂ : ℝ) = t₂ * x₂) :
    (equalTwo f n₁ n₂ w₁ u₁ w₂ u₂ : ℝ) = t₁ ^ n₁ * (t₂ ^ n₂ *
      runMean x₁ n₁ (fun i ↦ runMean x₂ n₂ (fun j ↦ (f i j : ℝ)) 0) 0) := by
  rw [equalTwo, cast_evalBlock hw₁ hu₁, ← runMean_mul_left x₁ (t₂ ^ n₂)]
  simp only [cast_evalBlock hw₂ hu₂]

/-- If the finite check passes at the value for equal chances, then no unequal chances with stage
averages of at most `a / d` do worse than everyone having chance `a / d`. -/
theorem meanScore_le_equal {b : ι → Bool} {f : ℕ → ℕ → ℕ} {n₁ n₂ a d : ℕ}
    (hf : ∀ i i' j j', i ≤ i' → j ≤ j' → f i j ≤ f i' j') (hd : 0 < d) (had : a ≤ d)
    (h : worstTwo f n₁ n₂ (n₁ * a) (n₂ * a) d (equalTwo f n₁ n₂ (d - a) a (d - a) a)
      (d ^ (n₁ + n₂)) = true)
    (hn₁ : #{i | b i = false} = n₁) (hn₂ : #{i | b i = true} = n₂) {p : ι → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (h₁ : ∑ i with b i = false, p i ≤ n₁ * (a / d))
    (h₂ : ∑ i with b i = true, p i ≤ n₂ * (a / d)) :
    meanScore p (stageScore b f) ≤ meanScore (fun _ ↦ (a / d : ℝ)) (stageScore b f) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine (meanScore_le_of_worstTwo_of_le hf hd (Nat.pow_pos hd) h hn₁ hn₂
    (Nat.mul_le_mul_left _ had) (Nat.mul_le_mul_left _ had) hp (h₁.trans_eq ?_)
    (h₂.trans_eq ?_)).trans_eq ?_
  · push_cast; ring
  · push_cast; ring
  · have hu : (a : ℝ) = d * (a / d) := by field_simp
    have hw : ((d - a : ℕ) : ℝ) = d * (1 - a / d) := by
      rw [Nat.cast_sub had]
      field_simp
    rw [meanScore_stageScore_const f (x := a / d) (y := a / d) (fun _ _ ↦ rfl) fun _ _ ↦ rfl,
      cast_equalTwo f n₁ n₂ hw hu hw hu, hn₁, hn₂, Nat.cast_pow, pow_add, ← mul_assoc]
    exact mul_div_cancel_left₀ _ (by positivity)

section Designs

variable {b : ι → Bool} {p : ι → ℝ}

set_option maxRecDepth 100000 in
/-- Design `0/9 2/17` at `p₀ = 1/20`. -/
theorem meanScore_le_equal_9_17 (hn₁ : #{i | b i = false} = 9) (hn₂ : #{i | b i = true} = 8)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (h₁ : ∑ i with b i = false, p i ≤ 9 * (1 / 20))
    (h₂ : ∑ i with b i = true, p i ≤ 8 * (1 / 20)) :
    meanScore p (stageScore b (callsActive 0 2)) ≤
      meanScore (fun _ ↦ (1 / 20 : ℝ)) (stageScore b (callsActive 0 2)) := by
  have := meanScore_le_equal (a := 1) (d := 20) (callsActive_mono 0 2) (by norm_num) (by norm_num)
    (by decide +kernel) hn₁ hn₂ hp (by exact_mod_cast h₁) (by exact_mod_cast h₂)
  exact_mod_cast this

set_option maxRecDepth 100000 in
/-- Design `1/10 5/29` at `p₀ = 1/10`. -/
theorem meanScore_le_equal_10_29 (hn₁ : #{i | b i = false} = 10) (hn₂ : #{i | b i = true} = 19)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (h₁ : ∑ i with b i = false, p i ≤ 10 * (1 / 10))
    (h₂ : ∑ i with b i = true, p i ≤ 19 * (1 / 10)) :
    meanScore p (stageScore b (callsActive 1 5)) ≤
      meanScore (fun _ ↦ (1 / 10 : ℝ)) (stageScore b (callsActive 1 5)) := by
  have := meanScore_le_equal (a := 1) (d := 10) (callsActive_mono 1 5) (by norm_num) (by norm_num)
    (by decide +kernel) hn₁ hn₂ hp (by exact_mod_cast h₁) (by exact_mod_cast h₂)
  exact_mod_cast this

set_option maxRecDepth 100000 in
/-- Design `3/13 12/43` at `p₀ = 1/5`. -/
theorem meanScore_le_equal_13_43 (hn₁ : #{i | b i = false} = 13) (hn₂ : #{i | b i = true} = 30)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (h₁ : ∑ i with b i = false, p i ≤ 13 * (1 / 5))
    (h₂ : ∑ i with b i = true, p i ≤ 30 * (1 / 5)) :
    meanScore p (stageScore b (callsActive 3 12)) ≤
      meanScore (fun _ ↦ (1 / 5 : ℝ)) (stageScore b (callsActive 3 12)) := by
  have := meanScore_le_equal (a := 1) (d := 5) (callsActive_mono 3 12) (by norm_num) (by norm_num)
    (by decide +kernel) hn₁ hn₂ hp (by exact_mod_cast h₁) (by exact_mod_cast h₂)
  exact_mod_cast this

/-- Under equal chances `1/5` the design `3/13 12/43` keeps its 5% level. -/
theorem meanScore_equal_lt_13_43 (hn₁ : #{i | b i = false} = 13)
    (hn₂ : #{i | b i = true} = 30) :
    meanScore (fun _ ↦ (1 / 5 : ℝ)) (stageScore b (callsActive 3 12)) < 1 / 20 := by
  have h1 := cast_equalTwo (callsActive 3 12) 13 30 (w₁ := 4) (u₁ := 1) (w₂ := 4) (u₂ := 1)
    (t₁ := 5) (x₁ := 1 / 5) (t₂ := 5) (x₂ := 1 / 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h2 : equalTwo (callsActive 3 12) 13 30 4 1 4 1 * 20 < 5 ^ 13 * 5 ^ 30 := by decide +kernel
  generalize equalTwo (callsActive 3 12) 13 30 4 1 4 1 = E at h1 h2
  have h3 : (E : ℝ) * 20 < 5 ^ 13 * 5 ^ 30 := by exact_mod_cast h2
  rw [meanScore_stageScore_const _ (x := 1 / 5) (y := 1 / 5) (fun _ _ ↦ rfl) fun _ _ ↦ rfl, hn₁,
    hn₂]
  rw [h1] at h3
  have h4 : (0 : ℝ) < 5 ^ 13 * 5 ^ 30 := by positivity
  refine lt_of_mul_lt_mul_left ?_ h4.le
  linarith

/-- For independent patients the design `3/13 12/43` calls a drug active with probability below
5%, however the response chances differ between patients, as long as their average within each
stage is at most `1/5`. -/
theorem measureReal_callsActive_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i))
    (hind : iIndepSet A μ) (hn₁ : #{i | b i = false} = 13) (hn₂ : #{i | b i = true} = 30)
    (h₁ : ∑ i with b i = false, μ.real (A i) ≤ 13 * (1 / 5))
    (h₂ : ∑ i with b i = true, μ.real (A i) ≤ 30 * (1 / 5)) [∀ i ω, Decidable (ω ∈ A i)] :
    μ.real {ω | 3 < #{i | ω ∈ A i ∧ b i = false} ∧
      12 < #{i | ω ∈ A i ∧ b i = false} + #{i | ω ∈ A i ∧ b i = true}} < 1 / 20 := by
  classical
  have h := measureReal_successes hA hind fun s : Finset ι ↦
    3 < tally b s false ∧ 12 < tally b s false + tally b s true
  have h' : meanScore (fun i ↦ μ.real (A i)) (stageScore b (callsActive 3 12)) =
      μ.real {ω | 3 < tally b {i | ω ∈ A i} false ∧
        12 < tally b {i | ω ∈ A i} false + tally b {i | ω ∈ A i} true} := by
    rw [h]
    congr 1
    ext s
    simp only [stageScore, callsActive]
    split_ifs <;> simp
  refine lt_of_eq_of_lt ?_ ((meanScore_le_equal_13_43 hn₁ hn₂
    (fun i ↦ ⟨measureReal_nonneg, measureReal_le_one⟩) h₁ h₂).trans_lt
      (meanScore_equal_lt_13_43 hn₁ hn₂))
  rw [h']
  congr 1
  ext ω
  simp only [tally, Set.mem_ofPred_eq, filter_filter]
  convert Iff.rfl

end Designs

/-! ### A change between the stages breaks the level -/

/-- **The overall average does not protect the level.** In the design `3/13 12/43`, 43 patients
with average chance exactly `1/5` can lead to a false call with probability above 6.7%. -/
theorem exists_drift_above : ∃ p : Fin 43 → ℝ, (∀ i, p i ∈ Set.Icc 0 1) ∧ ∑ i, p i = 43 * (1 / 5) ∧
    67 / 1000 < meanScore p (stageScore (fun i ↦ decide (13 ≤ i.val)) (callsActive 3 12)) := by
  let b : Fin 43 → Bool := fun i ↦ decide (13 ≤ i.val)
  have hn₁ : #{i | b i = false} = 13 := by decide +kernel
  have hn₂ : #{i | b i = true} = 30 := by decide +kernel
  refine ⟨fun i ↦ if b i then 47 / 300 else 3 / 10, fun i ↦ ?_, ?_, ?_⟩
  · dsimp only
    split_ifs <;> constructor <;> norm_num
  · have h : (univ.filter fun i ↦ ¬b i = true) = univ.filter fun i ↦ b i = false := by
      ext i; simp
    rw [sum_ite, sum_const, sum_const, h, hn₁, hn₂]
    norm_num
  · have h1 := cast_equalTwo (callsActive 3 12) 13 30 (w₁ := 7) (u₁ := 3) (w₂ := 253) (u₂ := 47)
      (t₁ := 10) (x₁ := 3 / 10) (t₂ := 300) (x₂ := 47 / 300) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have h2 : 67 * (10 ^ 13 * 300 ^ 30) < equalTwo (callsActive 3 12) 13 30 7 3 253 47 * 1000 := by
      decide +kernel
    generalize equalTwo (callsActive 3 12) 13 30 7 3 253 47 = E at h1 h2
    have h3 : (67 : ℝ) * (10 ^ 13 * 300 ^ 30) < E * 1000 := by exact_mod_cast h2
    change _ < meanScore _ (stageScore b _)
    rw [meanScore_stageScore_const _ (x := 3 / 10) (y := 47 / 300) (fun i hi ↦ by simp [hi])
      fun i hi ↦ by simp [hi], hn₁, hn₂]
    rw [h1] at h3
    have h4 : (0 : ℝ) < 10 ^ 13 * 300 ^ 30 := by positivity
    refine lt_of_mul_lt_mul_left ?_ h4.le
    linarith

/-! ### Random order restores it -/

/-- Number of ways to choose `k` of `n`, in a form that is quick to evaluate. -/
def choices (n k : ℕ) : ℕ := n.descFactorial k / k !

/-- Sum of `f` over all choices of a stage one group of `n₁` among `n` patients, `k` of whom
respond. -/
def overGroups (f : ℕ → ℕ → ℕ) (n₁ n k : ℕ) : ℕ :=
  ((List.range (n₁ + 1)).map fun j ↦
    choices k j * choices (n - k) (n₁ - j) * f j (k - j)).sum

theorem card_groups (s : Finset ι) (m j : ℕ) (hj : j ≤ m) :
    #{e ∈ powersetCard m (univ : Finset ι) | #(s ∩ e) = j} =
      (#s).choose j * (Fintype.card ι - #s).choose (m - j) := by
  rw [← card_compl, ← card_powersetCard, ← card_powersetCard, ← card_product]
  refine card_nbij' (fun e ↦ (s ∩ e, sᶜ ∩ e)) (fun x ↦ x.1 ∪ x.2) ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨h1, h2⟩ := mem_filter.1 he
    have h3 : #(s ∩ e) + #(sᶜ ∩ e) = #e := by
      rw [inter_comm s, inter_comm sᶜ, ← sdiff_eq_inter_compl, card_inter_add_card_sdiff]
    have h4 := (mem_powersetCard.1 h1).2
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard, inter_subset_left, true_and]
    omega
  · intro x hx
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at hx
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
    have h5 : Disjoint x.1 x.2 := disjoint_of_subset_left h1
      (disjoint_of_subset_right h3 disjoint_compl_right)
    have h6 : s ∩ x.2 = ∅ := disjoint_iff_inter_eq_empty.1
      (disjoint_of_subset_right h3 disjoint_compl_right)
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard, subset_univ, true_and,
      card_union_of_disjoint h5, inter_union_distrib_left, inter_eq_right.2 h1, h6, union_empty]
    omega
  · intro e _
    simp only [← union_inter_distrib_right, union_compl, univ_inter]
  · intro x hx
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at hx
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
    have h6 : s ∩ x.2 = ∅ := disjoint_iff_inter_eq_empty.1
      (disjoint_of_subset_right h3 disjoint_compl_right)
    have h7 : sᶜ ∩ x.1 = ∅ := disjoint_iff_inter_eq_empty.1
      (disjoint_of_subset_right h1 disjoint_compl_left)
    simp only [inter_union_distrib_left, inter_eq_right.2 h1, inter_eq_right.2 h3, h6, h7,
      union_empty, empty_union]

/-- The stage of each patient when `e` is the stage one group. -/
def stageOf (e : Finset ι) (i : ι) : Bool := decide (i ∉ e)

/-- Summed over all possible stage one groups, the score only depends on how many patients
respond. -/
theorem sum_stageScore (f : ℕ → ℕ → ℕ) (n₁ : ℕ) (s : Finset ι) :
    ∑ e ∈ powersetCard n₁ univ, stageScore (stageOf e) f s =
      (overGroups f n₁ (Fintype.card ι) #s : ℝ) := by
  have h1 (e : Finset ι) : stageScore (stageOf e) f s = (f #(s ∩ e) (#s - #(s ∩ e)) : ℝ) := by
    have h2 : tally (stageOf e) s false = #(s ∩ e) := by
      simp [tally, stageOf, filter_mem_eq_inter]
    have h3 : tally (stageOf e) s true = #s - #(s ∩ e) := by
      rw [← card_sdiff_add_card_inter s e, Nat.add_sub_cancel, tally, sdiff_eq_filter]
      simp [stageOf]
    rw [stageScore, h2, h3]
  simp only [h1]
  rw [← Nat.cast_sum]
  congr 1
  rw [← sum_fiberwise_of_maps_to (t := range (n₁ + 1)) (g := fun e ↦ #(s ∩ e)) fun e he ↦ ?_]
  · refine (sum_congr rfl fun j hj ↦ ?_ : _ = ∑ j ∈ range (n₁ + 1),
      choices #s j * choices (Fintype.card ι - #s) (n₁ - j) * f j (#s - j)).trans rfl
    rw [sum_congr rfl fun e he ↦ by rw [(mem_filter.1 he).2], sum_const,
      card_groups s n₁ j (by simpa [Nat.lt_succ_iff] using hj), smul_eq_mul, choices, choices,
      ← Nat.choose_eq_descFactorial_div_factorial, ← Nat.choose_eq_descFactorial_div_factorial]
  · rw [mem_range, Nat.lt_succ_iff, ← (mem_powersetCard.1 he).2]
    exact card_le_card inter_subset_right

/-- **Random order.** If stage one is a uniformly random group of `n₁` of the `n` patients, then
the average over all patients is enough. -/
theorem randomOrder_le {f : ℕ → ℕ → ℕ} {n₁ n s d V D : ℕ} (hd : 0 < d) (hD : 0 < D)
    (hn : Fintype.card ι = n) (hn₁ : n₁ ≤ n)
    (h : worstTwo (fun k _ ↦ overGroups f n₁ n k) n 0 s 0 d (n.choose n₁ * V) D = true)
    {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1) (hsum : ∑ i, p i = s / d) :
    (∑ e ∈ powersetCard n₁ univ, meanScore p (stageScore (stageOf e) f)) / n.choose n₁ ≤
      V / D := by
  have h1 : ∑ e ∈ powersetCard n₁ univ, meanScore p (stageScore (stageOf e) f) =
      meanScore p (stageScore (fun _ ↦ false) fun k _ ↦ overGroups f n₁ n k) := by
    simp only [meanScore, meanOn]
    rw [sum_comm]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [← mul_sum, sum_stageScore, hn]
    simp [stageScore, tally]
  have h2 := meanScore_le_of_worstTwo (b := fun _ : ι ↦ false) hd hD h (by simpa using hn)
    (by simp) hp (by simpa using hsum) (by simp)
  have h3 : (0 : ℝ) < n.choose n₁ := by exact_mod_cast Nat.choose_pos hn₁
  rw [h1, div_le_iff₀ h3]
  refine h2.trans_eq ?_
  push_cast
  ring

set_option maxRecDepth 100000 in
/-- In random order the design `3/13 12/43` keeps its 5% level whenever the average chance of the
43 patients is `1/5`. -/
theorem randomOrder_le_13_43 (hn : Fintype.card ι = 43) {p : ι → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (hsum : ∑ i, p i = 43 * (1 / 5)) :
    (∑ e ∈ powersetCard 13 univ, meanScore p (stageScore (stageOf e) (callsActive 3 12))) /
      Nat.choose 43 13 ≤ 1 / 20 := by
  have h43 : Nat.choose 43 13 = choices 43 13 := Nat.choose_eq_descFactorial_div_factorial 43 13
  have := randomOrder_le (f := callsActive 3 12) (n₁ := 13) (s := 43) (d := 5) (V := 1) (D := 20)
    (by norm_num) (by norm_num) hn (by norm_num) (by rw [h43]; decide +kernel) hp
    (by rw [hsum]; norm_num)
  exact_mod_cast this

end CancerLib.Trials
