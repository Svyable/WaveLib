-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Foundations.Reliability
public import MathFinLib.Probability.Laws.AveragedLoss

/-!
# Unserved energy when only the average outage rate of each class is known, for each weather state

Units of a class have the same capacity. In every weather state each unit is either fully running
or out, independently of the others, at a rate that depends on the unit and on the state. Planning
studies often give all units of a class the average outage rate of the class.

* `isGreatest_meanUnserved`: in one state, among all rates with given class averages, equal rates
  have the largest expected unserved energy, for every fleet and every demand.
* `scenarioEUE_le_classAverage`: class averages in every weather state never understate
  `scenarioEUE`, the expected unserved energy of EnergyLib.
* `three_units`: three 100 MW units, a demand of 200 MW and one cold hour in ten. The class average
  in each state gives 1.78 MWh an hour where the exact value is 1.37. One average rate over all
  hours for each unit gives 1.20, which is too low. So average over units, not over weather.
* `unequal_capacity_not_safe`: units of different capacity may not share a class.
* `shortage_chance_not_safe`: the chance of a shortage has no such guarantee. Two units at 20% and
  60% that are both needed fall short 68% of the time, and 64% at the average rate.

The theorem on averages is `MathFinLib.lossMean_le_gradeMean`, used there for the loans of a rating
grade: a unit is a loan and its capacity is the size of the loan. These are statements about a model
without a network, storage, partial outages or repair times. They are not an adequacy assessment of
a real system.
-/

@[expose] public section

open Finset EnergyLib.Foundations.Reliability MathFinLib

namespace EnergyLib.OutageClasses

noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
  {cap : ι → ℝ} {cls : ι → κ} {demand : ℝ} {rate : ι → ℝ}

/-- The demand that the running units cannot serve when the units in `s` are out. -/
def unserved (cap : ι → ℝ) (demand : ℝ) (s : Finset ι) : ℝ := max 0 (demand - ∑ i ∈ sᶜ, cap i)

/-- The probability that exactly the units in `s` are out, for independent outages. -/
def outageWeight (rate : ι → ℝ) (s : Finset ι) : ℝ := ∏ i, if i ∈ s then rate i else 1 - rate i

/-- Expected unserved demand in one state. -/
def meanUnserved (cap : ι → ℝ) (demand : ℝ) (rate : ι → ℝ) : ℝ :=
  ∑ s, outageWeight rate s * unserved cap demand s

/-- The chance that the running capacity is below demand in one state. -/
def shortageChance (cap : ι → ℝ) (demand : ℝ) (rate : ι → ℝ) : ℝ :=
  ∑ s, outageWeight rate s * if 0 < unserved cap demand s then 1 else 0

/-- The weights of all sets of outages add up to one. -/
theorem sum_outageWeight (rate : ι → ℝ) : ∑ s, outageWeight rate s = 1 := by
  have h := prod_add rate (fun i ↦ 1 - rate i) univ
  simp only [add_sub_cancel, prod_const_one, powerset_univ] at h
  rw [h]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [outageWeight, prod_ite, filter_mem_eq_inter, univ_inter, filter_notMem_eq_sdiff]

/-- Units that are out are losses on top of the margin `demand - capacity`. -/
theorem meanUnserved_eq_lossMean (cap : ι → ℝ) (demand : ℝ) (rate : ι → ℝ) :
    meanUnserved cap demand rate =
      lossMean (fun x ↦ max 0 x) cap rate univ (demand - ∑ i, cap i) := by
  rw [meanUnserved, lossMean, powerset_univ]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [outageWeight, unserved, ← sum_add_sum_compl s cap]
  congr 2
  ring

theorem incrementMono_max : IncrementMono fun x : ℝ ↦ max 0 x :=
  ((convexOn_const 0 convex_univ).sup (convexOn_id convex_univ)).incrementMono

/-- **Class averages are safe in one state.** Replacing every outage rate by the average of its
class does not lower the expected unserved demand. -/
theorem meanUnserved_le_classAverage (hcap : ∀ i, 0 ≤ cap i)
    (hcls : ∀ i j, cls i = cls j → cap i = cap j) (hrate : ∀ i, rate i ∈ Set.Icc 0 1) :
    meanUnserved cap demand rate ≤ meanUnserved cap demand (gradeMean cls rate) := by
  simp only [meanUnserved_eq_lossMean]
  exact lossMean_le_gradeMean incrementMono_max hcap hcls hrate _

/-- **Equal rates are the exact worst case.** Among all outage rates with the class averages of
`rate`, the averages themselves have the largest expected unserved demand. -/
theorem isGreatest_meanUnserved (hcap : ∀ i, 0 ≤ cap i)
    (hcls : ∀ i j, cls i = cls j → cap i = cap j) (hrate : ∀ i, rate i ∈ Set.Icc 0 1) :
    IsGreatest {u | ∃ r : ι → ℝ, (∀ i, r i ∈ Set.Icc 0 1) ∧
        gradeMean cls r = gradeMean cls rate ∧ u = meanUnserved cap demand r}
      (meanUnserved cap demand (gradeMean cls rate)) := by
  refine ⟨⟨gradeMean cls rate, gradeMean_mem_Icc hrate, ?_, rfl⟩, ?_⟩
  · funext i
    have h : ∑ j with cls j = cls i, gradeMean cls rate j =
        ∑ j with cls j = cls i, gradeMean cls rate i :=
      sum_congr rfl fun j hj ↦ gradeMean_eq_of_eq (mem_filter.1 hj).2
    rw [gradeMean, h, sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ (card_grade_pos cls i).ne']
  · rintro _ ⟨r, hr, hm, rfl⟩
    rw [← hm]
    exact meanUnserved_le_classAverage hcap hcls hr

/-- **Class averages in every weather state never understate expected unserved energy.** The
demand, the outage rates and the class averages may all depend on the state. -/
theorem scenarioEUE_le_classAverage {n : ℕ} {weight load : Fin n → ℝ} {rates : Fin n → ι → ℝ}
    (hw : ∀ k, 0 ≤ weight k) (hcap : ∀ i, 0 ≤ cap i)
    (hcls : ∀ i j, cls i = cls j → cap i = cap j) (hrate : ∀ k i, rates k i ∈ Set.Icc 0 1) :
    scenarioEUE n weight (fun k ↦ meanUnserved cap (load k) (rates k)) ≤
      scenarioEUE n weight fun k ↦ meanUnserved cap (load k) (gradeMean cls (rates k)) :=
  sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_left (meanUnserved_le_classAverage hcap hcls (hrate k)) (hw k)

/-! ### Three units in mild and cold hours -/

/-- Outage rates of three units: 5% each in a mild hour, 5%, 10% and 45% in a cold one. -/
def exampleRates : Fin 2 → Fin 3 → ℝ :=
  ![fun _ ↦ 1 / 20, ![1 / 20, 1 / 10, 9 / 20]]

/-- Nine hours in ten are mild. -/
def exampleWeight : Fin 2 → ℝ := ![9 / 10, 1 / 10]

private lemma meanUnserved_three (r : Fin 3 → ℝ) :
    meanUnserved (fun _ ↦ 100) 200 r =
      100 * (r 0 * r 1 * (1 - r 2) + r 0 * (1 - r 1) * r 2 + (1 - r 0) * r 1 * r 2) +
        200 * (r 0 * r 1 * r 2) := by
  have hu : (univ : Finset (Fin 3)) = insert 0 (insert 1 (insert 2 ∅)) := by decide
  rw [meanUnserved_eq_lossMean, hu]
  have h (i : Fin 3) (T : Finset (Fin 3)) (hi : i ∉ T) (x : ℝ) :=
    lossMean_insert (fun x ↦ max 0 x) (fun _ ↦ (100 : ℝ)) r hi x
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_empty]
  simp only [h 0 (insert 1 (insert 2 ∅)) (by decide), h 1 (insert 2 ∅) (by decide),
    h 2 ∅ (by decide), lossMean_empty]
  norm_num
  ring

/-- **Average over units, not over weather.** Three 100 MW units serve 200 MW. The exact expected
unserved energy is 1.36625 MWh an hour. The class average in each state gives 1.78375, on the safe
side. If each unit gets its average rate over all hours instead, the result is 1.19525, too low. -/
theorem three_units :
    scenarioEUE 2 exampleWeight (fun k ↦ meanUnserved (fun _ ↦ 100) 200 (exampleRates k)) =
        1093 / 800 ∧
      scenarioEUE 2 exampleWeight (fun k ↦ meanUnserved (fun _ ↦ 100) 200
        (gradeMean (fun _ ↦ ()) (exampleRates k))) = 1427 / 800 ∧
      meanUnserved (fun _ ↦ 100) 200
        (fun i ↦ scenarioEUE 2 exampleWeight fun k ↦ exampleRates k i) = 4781 / 4000 := by
  have hm (r : Fin 3 → ℝ) (i : Fin 3) :
      gradeMean (fun _ ↦ ()) r i = (r 0 + r 1 + r 2) / 3 := by
    simp [gradeMean, Fin.sum_univ_three]
  simp only [scenarioEUE, Fin.sum_univ_two, meanUnserved_three, hm]
  simp only [exampleWeight, exampleRates, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  norm_num

/-! ### Units of different capacity in one class -/

/-- **The capacities within a class have to be equal.** A 3 MW unit that is out and a 1 MW unit that
always runs leave 3 MW of a demand of 4 MW unserved. With the average rate for both it is 2 MW. -/
theorem unequal_capacity_not_safe :
    meanUnserved ![3, 1] 4 ![1, 0] = 3 ∧
      meanUnserved ![3, 1] 4 (gradeMean (fun _ : Fin 2 ↦ ()) ![1, 0]) = 2 := by
  have hm (i : Fin 2) : gradeMean (fun _ : Fin 2 ↦ ()) ![(1 : ℝ), 0] i = 1 / 2 := by
    simp [gradeMean, Fin.sum_univ_two]
  have hu : (univ : Finset (Fin 2)) = insert 0 (insert 1 ∅) := by decide
  simp only [meanUnserved_eq_lossMean, Fin.sum_univ_two]
  rw [hu]
  simp only [lossMean_insert _ _ _ (show (0 : Fin 2) ∉ insert 1 ∅ by decide),
    lossMean_insert _ _ _ (show (1 : Fin 2) ∉ (∅ : Finset (Fin 2)) by decide), lossMean_empty, hm]
  constructor <;> norm_num

/-! ### The chance of a shortage -/

/-- **The chance of a shortage is not safe.** Two 1 MW units, both needed, are out 20% and 60% of
the time. They fall short with probability 68%, and with 64% if both get the average rate. -/
theorem shortage_chance_not_safe :
    shortageChance (fun _ : Fin 2 ↦ 1) 2 ![1 / 5, 3 / 5] = 17 / 25 ∧
      shortageChance (fun _ : Fin 2 ↦ 1) 2 (gradeMean (fun _ ↦ ()) ![1 / 5, 3 / 5]) =
        16 / 25 := by
  have key (r : Fin 2 → ℝ) :
      shortageChance (fun _ : Fin 2 ↦ 1) 2 r = 1 - (1 - r 0) * (1 - r 1) := by
    have hu : (univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
    have h1 : ({0}ᶜ : Finset (Fin 2)) = {1} := by decide
    have h2 : ({1}ᶜ : Finset (Fin 2)) = {0} := by decide
    have h3 : ({0, 1}ᶜ : Finset (Fin 2)) = ∅ := by decide
    rw [shortageChance, hu, sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_singleton]
    simp only [outageWeight, unserved, Fin.prod_univ_two, h1, h2, h3, compl_empty,
      Fin.sum_univ_two, sum_singleton, sum_empty]
    norm_num
    ring
  rw [key, key]
  constructor
  · norm_num
  · simp [gradeMean, Fin.sum_univ_two]
    norm_num

end

end EnergyLib.OutageClasses
