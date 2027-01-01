-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.Production
public import AgriLib.FarmFinance
public import EnergyLib.Planning.PriceCertificate

/-!
# Whole fields under water, labour and other limits

A field is planted or it is not. A linear production plan (`Production.productionFeasible`) may
plant part of a field, so its margin can be out of reach. With nonnegative input needs, some plan
of whole fields comes within `V` per scarce resource of every plan that may split fields, where
`V` bounds the margin of one field. How many fields there are does not matter, so the share of
margin lost shrinks as the farm grows.

* `margin_le_shadowBound`: nonnegative resource prices bound the margin of every plan that plants
  each field at most once.
* `exists_whole_plan`: a plan of whole fields, with prices that prove how little it can lose.
* `whole_plan_near_target`: if some split plan earns `R`, whole fields earn more than
  `R` less `V` per resource.
* `four_fields`: four fields, water and labour, and prices that settle both questions.

The selection theorem is `EnergyLib.PriceCertificate`. Margins, input needs and limits are taken as
known; weather, rotation and fields that depend on one another are left out.
-/

@[expose] public section

open AgriLib.Production AgriLib.FarmFinance EnergyLib.PriceCertificate

namespace AgriLib.WholeFields

noncomputable section

variable {R C : Type*} [Fintype R] [Fintype C]
variable (intensity : R → C → ℝ) (capacity : R → ℝ) (salePrice unitCost : C → ℝ)

/-- A plan that fits every resource and plants each field at most once, possibly in part. -/
def SplitPlan (activity : C → ℝ) : Prop :=
  productionFeasible intensity activity capacity ∧ ∀ c, activity c ≤ 1

/-- A plan of whole fields: each is fully planted or left out. -/
def WholePlan (activity : C → ℝ) : Prop :=
  productionFeasible intensity activity capacity ∧ ∀ c, activity c = 0 ∨ activity c = 1

/-- The bound on margin that a price on each resource gives. -/
def shadowBound (price : R → ℝ) : ℝ :=
  priceBound (fun c => salePrice c - unitCost c) intensity capacity price

omit [Fintype R] in
/-- A plan that may split fields is a feasible choice of shares. -/
theorem splitPlan_iff_shareFeasible (activity : C → ℝ) :
    SplitPlan intensity capacity activity ↔ ShareFeasible intensity capacity activity := by
  simp only [SplitPlan, productionFeasible, remainingResource, inputRequirement, sub_nonneg,
    ShareFeasible]
  exact ⟨fun h => ⟨fun c => ⟨h.1.1 c, h.2 c⟩, h.1.2⟩,
    fun h => ⟨⟨fun c => (h.1 c).1, h.2⟩, fun c => (h.1 c).2⟩⟩

omit [Fintype R] in
/-- A plan of whole fields is in particular a plan that may split fields. -/
theorem WholePlan.splitPlan {activity : C → ℝ} (h : WholePlan intensity capacity activity) :
    SplitPlan intensity capacity activity :=
  ⟨h.1, fun c => by rcases h.2 c with h | h <;> rw [h]; exact zero_le_one⟩

/-- Nonnegative resource prices bound the margin of every plan, split or whole. -/
theorem margin_le_shadowBound {activity : C → ℝ} (h : SplitPlan intensity capacity activity)
    {price : R → ℝ} (hprice : ∀ r, 0 ≤ price r) :
    contributionMargin activity salePrice unitCost
      ≤ shadowBound intensity capacity salePrice unitCost price :=
  share_le_priceBound _ intensity capacity
    ((splitPlan_iff_shareFeasible intensity capacity activity).mp h) hprice

/-- Some plan of whole fields and some resource prices prove that the plan earns within `V` per
resource of every plan, even one that may split fields. -/
theorem exists_whole_plan [Nonempty R] (hintensity : ∀ r c, 0 ≤ intensity r c)
    (hcapacity : ∀ r, 0 ≤ capacity r) {V : ℝ} (hV : 0 < V)
    (hmargin : ∀ c, salePrice c - unitCost c ≤ V) :
    ∃ (activity : C → ℝ) (price : R → ℝ), WholePlan intensity capacity activity ∧
      (∀ r, 0 ≤ price r) ∧
      shadowBound intensity capacity salePrice unitCost price
        < contributionMargin activity salePrice unitCost + Fintype.card R * V := by
  classical
  obtain ⟨s, price, hs, hprice, hlt⟩ := exists_certificate
    (fun c => salePrice c - unitCost c) intensity capacity hintensity hcapacity hV hmargin
  refine ⟨fun c => if c ∈ s then 1 else 0, price, ⟨⟨fun c => ?_, fun r => ?_⟩, fun c => ?_⟩,
    hprice, ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · simpa [remainingResource, inputRequirement] using hs r
  · dsimp only
    split_ifs <;> simp
  · simpa [shadowBound, contributionMargin] using hlt

/-- If some plan that may split fields earns `target`, a plan of whole fields earns more than
`target` less `V` per resource. -/
theorem whole_plan_near_target [Nonempty R] (hintensity : ∀ r c, 0 ≤ intensity r c)
    (hcapacity : ∀ r, 0 ≤ capacity r) {V : ℝ} (hV : 0 < V)
    (hmargin : ∀ c, salePrice c - unitCost c ≤ V) {split : C → ℝ}
    (hsplit : SplitPlan intensity capacity split) :
    ∃ activity : C → ℝ, WholePlan intensity capacity activity ∧
      contributionMargin split salePrice unitCost - Fintype.card R * V
        < contributionMargin activity salePrice unitCost := by
  obtain ⟨activity, price, hwhole, hprice, hlt⟩ := exists_whole_plan intensity capacity salePrice
    unitCost hintensity hcapacity hV hmargin
  have h := margin_le_shadowBound intensity capacity salePrice unitCost hsplit hprice
  exact ⟨activity, hwhole, by linarith⟩

/-- Sale value of four fields in the worked example, in hundreds of dollars. -/
def fieldSale : Fin 4 → ℝ := ![20, 12, 15, 9]

/-- Variable cost of the four fields, in hundreds of dollars. -/
def fieldCost : Fin 4 → ℝ := ![7, 7, 8, 5]

/-- Water (thousand cubic metres) and labour (days) that each field needs. -/
def fieldNeed : Fin 2 → Fin 4 → ℝ := ![![2, 4, 5, 4], ![9, 6, 3, 4]]

/-- Water and labour available. -/
def fieldLimit : Fin 2 → ℝ := ![12, 18]

/-- **Worked example.** Splitting two fields earns `25.5`. Prices of `1 / 2` on water and on labour
prove that no plan earns more. Planting the first three fields whole earns `25`, the most that whole
fields can earn. -/
theorem four_fields :
    (WholePlan fieldNeed fieldLimit ![1, 1, 1, 0] ∧
        contributionMargin ![1, 1, 1, 0] fieldSale fieldCost = 25) ∧
      (SplitPlan fieldNeed fieldLimit ![1, 1 / 2, 1, 3 / 4] ∧
        contributionMargin ![1, 1 / 2, 1, 3 / 4] fieldSale fieldCost = 51 / 2) ∧
      (∀ activity, SplitPlan fieldNeed fieldLimit activity →
        contributionMargin activity fieldSale fieldCost ≤ 51 / 2) ∧
      ∀ activity, WholePlan fieldNeed fieldLimit activity →
        contributionMargin activity fieldSale fieldCost ≤ 25 := by
  have hbound : ∀ activity, SplitPlan fieldNeed fieldLimit activity →
      contributionMargin activity fieldSale fieldCost ≤ 51 / 2 := fun activity h => by
    refine (margin_le_shadowBound fieldNeed fieldLimit fieldSale fieldCost h
      (price := fun _ => 1 / 2) fun _ => by norm_num).trans_eq ?_
    norm_num [shadowBound, priceBound, fieldNeed, fieldLimit, fieldSale, fieldCost,
      Fin.sum_univ_succ]
  refine ⟨⟨⟨⟨fun c => ?_, fun r => ?_⟩, fun c => ?_⟩, ?_⟩,
    ⟨⟨⟨fun c => ?_, fun r => ?_⟩, fun c => ?_⟩, ?_⟩, hbound, fun activity h => ?_⟩
  · fin_cases c <;> norm_num
  · fin_cases r <;> norm_num [remainingResource, inputRequirement, fieldNeed, fieldLimit,
      Fin.sum_univ_succ]
  · fin_cases c <;> norm_num
  · norm_num [contributionMargin, fieldSale, fieldCost, Fin.sum_univ_succ]
  · fin_cases c <;> norm_num
  · fin_cases r <;> norm_num [remainingResource, inputRequirement, fieldNeed, fieldLimit,
      Fin.sum_univ_succ]
  · fin_cases c <;> norm_num
  · norm_num [contributionMargin, fieldSale, fieldCost, Fin.sum_univ_succ]
  · have hb := hbound activity h.splitPlan
    have hsum : contributionMargin activity fieldSale fieldCost
        = 13 * activity 0 + 5 * activity 1 + 7 * activity 2 + 4 * activity 3 := by
      rw [contributionMargin, Fin.sum_univ_four]
      norm_num [fieldSale, fieldCost]
    rw [hsum] at hb ⊢
    rcases h.2 0 with h0 | h0 <;> rcases h.2 1 with h1 | h1 <;>
      rcases h.2 2 with h2 | h2 <;> rcases h.2 3 with h3 | h3 <;>
      rw [h0, h1, h2, h3] at hb ⊢ <;> linarith

end

end AgriLib.WholeFields
