-- SPDX-License-Identifier: 0BSD
import CancerLib.Trials.TwoStageDesigns
import EnergyLib.Foundations.Reliability

/-!
# Loss of load when only the average outage rate of each class is known

A fleet has two classes of units. All units of a class have the same capacity, every unit is either
fully running or out, and outages are independent. Planning studies often give every unit of a class
the average outage rate of the class. Here the rates of single units are unknown.

* `measureReal_shortage`: for independent outages, the probability that the running capacity is
  below demand is `lossOfLoad`, the sum `lossOfLoadWeight` of EnergyLib over all sets of outages.
* `lossOfLoad_le_equal`: a finite check in natural numbers shows that no rates with the given class
  averages have a larger loss of load than equal rates.
* `lossOfLoad_le_2000`, `lossOfLoad_lt_2000`: with six 400 MW units at 10% on average and ten
  100 MW units at 5% on average, the check passes at a demand of 2000 MW.
* `exists_hidden_risk_2200`: at 2200 MW it does not. Equal rates give less than 0.72%, and some
  rates with the same averages give more than 0.85%. `lossOfLoad_le_2200` is the matching bound.

The theorem on unequal chances is `CancerLib.Trials`, where the same check is used for clinical
trials. These are statements about a model with one demand level, independent outages and no
network. They are not a capacity accreditation or an assessment of a real system.
-/

open Finset MeasureTheory ProbabilityTheory CancerLib.Trials EnergyLib.Foundations.Reliability

namespace EnergyLib.FleetOutage

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- Running capacity when the units in `s` are out. -/
def available (capacity : ι → ℕ) (s : Finset ι) : ℕ := ∑ i ∈ sᶜ, capacity i

/-- Probability that exactly the units in `s` are out, for independent outages at rates `p`. -/
noncomputable def outageWeight (p : ι → ℝ) (s : Finset ι) : ℝ :=
  ∏ i, if i ∈ s then p i else 1 - p i

/-- Loss of load probability, with every set of outages as one scenario. -/
noncomputable def lossOfLoad (capacity : ι → ℕ) (demand : ℕ) (p : ι → ℝ) : ℝ :=
  lossOfLoadWeight (Fintype.card (Finset ι))
    (fun k ↦ outageWeight p ((Fintype.equivFin (Finset ι)).symm k))
    fun k ↦ demand - available capacity ((Fintype.equivFin (Finset ι)).symm k)

theorem lossOfLoad_eq_meanScore (capacity : ι → ℕ) (demand : ℕ) (p : ι → ℝ) :
    lossOfLoad capacity demand p =
      meanScore p fun s ↦ if available capacity s < demand then 1 else 0 := by
  have h := (Fintype.equivFin (Finset ι)).symm.sum_comp fun s ↦
    if (0 : ℝ) < demand - available capacity s then outageWeight p s else 0
  rw [lossOfLoad, lossOfLoadWeight, h, meanScore, meanOn, powerset_univ]
  refine sum_congr rfl fun s _ ↦ ?_
  by_cases h1 : available capacity s < demand
  · have h2 : (available capacity s : ℝ) < demand := by exact_mod_cast h1
    simp [h1, h2, outageWeight]
  · have h2 : ¬(available capacity s : ℝ) < demand := by exact_mod_cast h1
    simp [h1, h2]

open Classical in
/-- For independent outages `A i`, the probability of a shortage is `lossOfLoad`. -/
theorem measureReal_shortage {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i))
    (hind : iIndepSet A μ) (capacity : ι → ℕ) (demand : ℕ) :
    μ.real {ω | available capacity {i | ω ∈ A i} < demand} =
      lossOfLoad capacity demand fun i ↦ μ.real (A i) := by
  rw [lossOfLoad_eq_meanScore]
  refine (measureReal_successes hA hind fun s ↦ available capacity s < demand).trans ?_
  congr 1
  ext s
  by_cases h : available capacity s < demand <;> simp [h]

/-- Whether `k₁` units of `c₁` and `k₂` units of `c₂` out leave `n₁` and `n₂` such units short of
the demand. -/
def shortfall (n₁ n₂ c₁ c₂ demand k₁ k₂ : ℕ) : ℕ :=
  if n₁ * c₁ + n₂ * c₂ < demand + (c₁ * k₁ + c₂ * k₂) then 1 else 0

theorem shortfall_mono (n₁ n₂ c₁ c₂ demand : ℕ) (i i' j j' : ℕ) (hi : i ≤ i') (hj : j ≤ j') :
    shortfall n₁ n₂ c₁ c₂ demand i j ≤ shortfall n₁ n₂ c₁ c₂ demand i' j' := by
  have h1 := Nat.mul_le_mul_left c₁ hi
  have h2 := Nat.mul_le_mul_left c₂ hj
  unfold shortfall
  split_ifs <;> omega

section TwoClasses

variable {b : ι → Bool} {n₁ n₂ : ℕ} {p : ι → ℝ}

/-- Capacity `c₁` for the units with `b i = false` and `c₂` for the others. -/
def capacityOf (b : ι → Bool) (c₁ c₂ : ℕ) (i : ι) : ℕ := if b i then c₂ else c₁

theorem sum_capacityOf (c₁ c₂ : ℕ) (s : Finset ι) :
    ∑ i ∈ s, capacityOf b c₁ c₂ i = c₁ * tally b s false + c₂ * tally b s true := by
  simp only [capacityOf, sum_ite, sum_const, tally, smul_eq_mul, Bool.not_eq_true]
  ring

/-- With two classes only the number of units out in each class matters. -/
theorem lossOfLoad_eq_stageScore (hn₁ : #{i | b i = false} = n₁) (hn₂ : #{i | b i = true} = n₂)
    (c₁ c₂ demand : ℕ) (p : ι → ℝ) : lossOfLoad (capacityOf b c₁ c₂) demand p =
      meanScore p (stageScore b (shortfall n₁ n₂ c₁ c₂ demand)) := by
  rw [lossOfLoad_eq_meanScore]
  congr 1
  ext s
  have h1 : available (capacityOf b c₁ c₂) s + (c₁ * tally b s false + c₂ * tally b s true) =
      n₁ * c₁ + n₂ * c₂ := by
    rw [available, ← sum_capacityOf, sum_compl_add_sum, sum_capacityOf, tally, tally, hn₁, hn₂]
    ring
  have h2 : available (capacityOf b c₁ c₂) s < demand ↔
      n₁ * c₁ + n₂ * c₂ < demand + (c₁ * tally b s false + c₂ * tally b s true) := by omega
  simp only [stageScore, shortfall, h2]
  split_ifs <;> simp

/-- **When class averages are enough.** If the finite check passes, no outage rates with class
averages of at most `a₁ / d` and `a₂ / d` have a larger loss of load than equal rates. -/
theorem lossOfLoad_le_equal {a₁ a₂ d c₁ c₂ demand : ℕ} (hd : 0 < d) (had₁ : a₁ ≤ d)
    (had₂ : a₂ ≤ d)
    (h : worstTwo (shortfall n₁ n₂ c₁ c₂ demand) n₁ n₂ (n₁ * a₁) (n₂ * a₂) d
      (equalTwo (shortfall n₁ n₂ c₁ c₂ demand) n₁ n₂ (d - a₁) a₁ (d - a₂) a₂)
      (d ^ n₁ * d ^ n₂) = true)
    (hn₁ : #{i | b i = false} = n₁) (hn₂ : #{i | b i = true} = n₂)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (h₁ : ∑ i with b i = false, p i ≤ n₁ * (a₁ / d))
    (h₂ : ∑ i with b i = true, p i ≤ n₂ * (a₂ / d)) :
    lossOfLoad (capacityOf b c₁ c₂) demand p ≤
      lossOfLoad (capacityOf b c₁ c₂) demand fun i ↦ if b i then a₂ / d else a₁ / d := by
  rw [lossOfLoad_eq_stageScore hn₁ hn₂, lossOfLoad_eq_stageScore hn₁ hn₂]
  exact meanScore_le_equal (shortfall_mono n₁ n₂ c₁ c₂ demand) hd had₁ had₂ h hn₁ hn₂
    (fun i hi ↦ by simp [hi]) (fun i hi ↦ by simp [hi]) hp h₁ h₂

/-- The value of the loss of load for equal rates `1/10` and `1/20` in the example fleet. -/
theorem cast_equal (hn₁ : #{i | b i = false} = 6) (hn₂ : #{i | b i = true} = 10) (demand : ℕ) :
    (equalTwo (shortfall 6 10 400 100 demand) 6 10 9 1 19 1 : ℝ) = 10 ^ 6 * (20 ^ 10 *
      lossOfLoad (capacityOf b 400 100) demand fun i ↦ if b i then 1 / 20 else 1 / 10) := by
  rw [lossOfLoad_eq_stageScore hn₁ hn₂, meanScore_stageScore_const _ (x := 1 / 10) (y := 1 / 20)
    (fun i hi ↦ by simp [hi]) (fun i hi ↦ by simp [hi]), hn₁, hn₂]
  exact_mod_cast cast_equalTwo (shortfall 6 10 400 100 demand) 6 10 (w₁ := 9) (u₁ := 1) (w₂ := 19)
    (u₂ := 1) (t₁ := 10) (x₁ := 1 / 10) (t₂ := 20) (x₂ := 1 / 20) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

set_option maxRecDepth 100000 in
private theorem check_2000 : worstTwo (shortfall 6 10 400 100 2000) 6 10 (6 * 2) (10 * 1) 20
    (equalTwo (shortfall 6 10 400 100 2000) 6 10 (20 - 2) 2 (20 - 1) 1)
    (20 ^ 6 * 20 ^ 10) = true := by
  decide +kernel

/-- Six 400 MW units with average rate at most 10% and ten 100 MW units with average rate at most
5%, at a demand of 2000 MW: equal rates are the worst case. -/
theorem lossOfLoad_le_2000 (hn₁ : #{i | b i = false} = 6) (hn₂ : #{i | b i = true} = 10)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (h₁ : ∑ i with b i = false, p i ≤ 6 * (1 / 10))
    (h₂ : ∑ i with b i = true, p i ≤ 10 * (1 / 20)) :
    lossOfLoad (capacityOf b 400 100) 2000 p ≤
      lossOfLoad (capacityOf b 400 100) 2000 fun i ↦ if b i then 1 / 20 else 1 / 10 := by
  refine (lossOfLoad_le_equal (by norm_num) (by norm_num) (by norm_num) check_2000 hn₁ hn₂ hp
    (h₁.trans_eq (by norm_num)) (h₂.trans_eq (by norm_num))).trans_eq ?_
  congr 1
  ext i
  cases b i <;> norm_num

/-- So the loss of load in that fleet is below 0.15%, whatever the rates of the single units. -/
theorem lossOfLoad_lt_2000 (hn₁ : #{i | b i = false} = 6) (hn₂ : #{i | b i = true} = 10)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (h₁ : ∑ i with b i = false, p i ≤ 6 * (1 / 10))
    (h₂ : ∑ i with b i = true, p i ≤ 10 * (1 / 20)) :
    lossOfLoad (capacityOf b 400 100) 2000 p < 3 / 2000 := by
  refine (lossOfLoad_le_2000 hn₁ hn₂ hp h₁ h₂).trans_lt ?_
  have h3 := cast_equal hn₁ hn₂ 2000
  have h4 : equalTwo (shortfall 6 10 400 100 2000) 6 10 9 1 19 1 * 2000 <
      3 * (10 ^ 6 * 20 ^ 10) := by decide +kernel
  generalize equalTwo (shortfall 6 10 400 100 2000) 6 10 9 1 19 1 = E at h3 h4
  exact lt_div_of_weight (by positivity) (by positivity) (by norm_num) h3 (by exact_mod_cast h4)

set_option maxRecDepth 100000 in
private theorem check_2200 :
    worstTwo (shortfall 6 10 400 100 2200) 6 10 12 10 20 43 5000 = true := by
  decide +kernel

/-- At 2200 MW no rates with these class averages exceed 0.86%. -/
theorem lossOfLoad_le_2200 (hn₁ : #{i | b i = false} = 6) (hn₂ : #{i | b i = true} = 10)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (h₁ : ∑ i with b i = false, p i ≤ 6 * (1 / 10))
    (h₂ : ∑ i with b i = true, p i ≤ 10 * (1 / 20)) :
    lossOfLoad (capacityOf b 400 100) 2200 p ≤ 43 / 5000 := by
  rw [lossOfLoad_eq_stageScore hn₁ hn₂]
  exact_mod_cast meanScore_le_of_worstTwo_of_le (shortfall_mono 6 10 400 100 2200) (by norm_num)
    (by norm_num) check_2200 hn₁ hn₂ (by norm_num) (by norm_num) hp
    (h₁.trans_eq (by norm_num)) (h₂.trans_eq (by norm_num))

end TwoClasses

/-- The example fleet: units 0 to 5 have 400 MW and units 6 to 15 have 100 MW. -/
def small (i : Fin 16) : Bool := decide (6 ≤ i.val)

/-- Nine of the small units never fail, and the last one is out half of the time. -/
noncomputable def hiddenRates (i : Fin 16) : ℝ :=
  if small i then if i = 15 then 1 / 2 else 0 else 1 / 10

theorem lossOfLoad_hiddenRates :
    17 / 2000 < lossOfLoad (capacityOf small 400 100) 2200 hiddenRates := by
  have hn₁ : #{i | small i = false} = 6 := by decide +kernel
  have hn₂ : #{i | small i = true} = 10 := by decide +kernel
  have hN : #{i : Fin 16 | small i = true ∧ i ≠ 15} = 9 := by decide +kernel
  have hU : ({i | small i = true} : Finset (Fin 16)) ∪ ∅ =
      {i | small i = true ∧ i ≠ 15} ∪ ({15} ∪ ∅) := by decide +kernel
  have hd₁ : Disjoint ({i | small i = false} : Finset (Fin 16))
      ({i | small i = true ∧ i ≠ 15} ∪ ({15} ∪ ∅)) := by decide +kernel
  have hd₂ : Disjoint ({i | small i = true ∧ i ≠ 15} : Finset (Fin 16)) ({15} ∪ ∅) := by
    decide +kernel
  have h₁ : ∀ i ∈ ({i | small i = false} : Finset (Fin 16)),
      small i = false ∧ hiddenRates i = 1 / 10 := fun i hi ↦ by
    have := (mem_filter.1 hi).2
    simp [hiddenRates, this]
  have h₂ : ∀ i ∈ ({i | small i = true ∧ i ≠ 15} : Finset (Fin 16)),
      small i = true ∧ hiddenRates i = 0 := fun i hi ↦ by
    have := (mem_filter.1 hi).2
    simp [hiddenRates, this.1, this.2]
  have h₃ : ∀ i ∈ ({15} : Finset (Fin 16)), small i = true ∧ hiddenRates i = 1 / 2 := fun i hi ↦ by
    have h15 : small 15 = true := by decide +kernel
    rw [mem_singleton.1 hi]
    simp [hiddenRates, h15]
  rw [lossOfLoad_eq_stageScore hn₁ hn₂, meanScore_stageScore_eq_countMean, hU,
    countMean_union h₁ hd₁, hn₁]
  simp only [countMean_union h₂ hd₂, countMean_union h₃ (disjoint_empty_right _), hN, runMean_zero,
    card_singleton, countMean_empty]
  norm_num [runMean, shortfall, Pi.single_apply]

/-- **Class averages can hide risk.** At 2200 MW equal rates give a loss of load below 0.72%. Other
rates with the same average in each class give more than 0.85%. -/
theorem exists_hidden_risk_2200 :
    lossOfLoad (capacityOf small 400 100) 2200 (fun i ↦ if small i then 1 / 20 else 1 / 10) <
        9 / 1250 ∧
      ∃ p : Fin 16 → ℝ, (∀ i, p i ∈ Set.Icc 0 1) ∧
        ∑ i with small i = false, p i = 6 * (1 / 10) ∧
        ∑ i with small i = true, p i = 10 * (1 / 20) ∧
        17 / 2000 < lossOfLoad (capacityOf small 400 100) 2200 p := by
  have hn₁ : #{i | small i = false} = 6 := by decide +kernel
  have hn₂ : #{i | small i = true} = 10 := by decide +kernel
  refine ⟨?_, hiddenRates, fun i ↦ ?_, ?_, ?_, lossOfLoad_hiddenRates⟩
  · have h3 := cast_equal hn₁ hn₂ 2200
    have h4 : equalTwo (shortfall 6 10 400 100 2200) 6 10 9 1 19 1 * 1250 <
        9 * (10 ^ 6 * 20 ^ 10) := by decide +kernel
    generalize equalTwo (shortfall 6 10 400 100 2200) 6 10 9 1 19 1 = E at h3 h4
    exact lt_div_of_weight (by positivity) (by positivity) (by norm_num) h3 (by exact_mod_cast h4)
  · unfold hiddenRates
    split_ifs <;> constructor <;> norm_num
  · rw [sum_congr rfl fun i hi ↦ show hiddenRates i = 1 / 10 by
      simp [hiddenRates, (mem_filter.1 hi).2], sum_const, hn₁]
    norm_num
  · rw [sum_congr rfl fun i hi ↦ show hiddenRates i = if i = 15 then 1 / 2 else 0 by
      simp [hiddenRates, (mem_filter.1 hi).2], sum_ite_eq']
    have h15 : small 15 = true := by decide +kernel
    norm_num [h15]

end EnergyLib.FleetOutage
