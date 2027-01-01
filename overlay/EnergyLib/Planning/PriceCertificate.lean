-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Foundations.Planning
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Price certificates for indivisible projects under several budgets

Each project is done or not done, project `i` is worth `v i`, and doing it takes `cost k i` from
budget `k`. Finding the best affordable set is hard in general. A price `y k ≥ 0` on each budget
gives a bound on every affordable set that anyone can check by adding up:
`priceBound v cost budget y = ∑ k, y k * budget k + ∑ i, max 0 (v i - ∑ k, y k * cost k i)`.

* `value_le_priceBound`: every affordable set is worth at most the price bound.
* `exists_certificate`: if costs and budgets are nonnegative and no project is worth more than `V`,
  some affordable set and some prices prove a loss below `V` times the number of budgets, however
  many projects there are.
* `certificate_constant_iff`: the number of budgets is the best possible constant.
* `unlocking_has_no_constant`: with one negative cost (a project that makes room for others) no
  constant works, already with two budgets.
* `exists_portfolio`: the guarantee for `Planning.investmentFeasible` portfolios.
* `retrofit_example`: six retrofits, two budgets and two prices that prove a choice is the best.

The ingredients are classical: a linear program has a solution with at most as many fractional
entries as constraints (Dantzig), rounding those down is the standard argument for knapsacks with
several budgets (Lemma 3 and Corollary 4 of D. Pritchard, arXiv:1005.3324), and the prices are
linear programming duality. Values and costs are taken as known numbers; nothing here says how to
measure them.
-/

@[expose] public section

open scoped BigOperators

namespace EnergyLib.PriceCertificate

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable (v : ι → ℝ) (cost : κ → ι → ℝ) (budget : κ → ℝ)

/-- Doing every project in `s` stays within every budget. -/
def Affordable (s : Finset ι) : Prop :=
  ∀ k, ∑ i ∈ s, cost k i ≤ budget k

/-- Shares of projects between none and all of each, within every budget. -/
def ShareFeasible (x : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∀ k, ∑ i, cost k i * x i ≤ budget k

/-- Price of all budgets plus what each project is worth beyond the price of its inputs. -/
def priceBound (y : κ → ℝ) : ℝ :=
  ∑ k, y k * budget k + ∑ i, max 0 (v i - ∑ k, y k * cost k i)

/-- The projects that are only partly done. -/
def fractional (x : ι → ℝ) : Finset ι :=
  Finset.univ.filter fun i => 0 < x i ∧ x i < 1

/-- The projects that are fully done. -/
def rounded (x : ι → ℝ) : Finset ι :=
  Finset.univ.filter fun i => x i = 1

/-- Nonnegative prices bound the value of every feasible choice of shares. -/
theorem share_le_priceBound {x : ι → ℝ} (hx : ShareFeasible cost budget x)
    {y : κ → ℝ} (hy : ∀ k, 0 ≤ y k) :
    ∑ i, v i * x i ≤ priceBound v cost budget y := by
  have h₁ : ∑ k, y k * ∑ i, cost k i * x i ≤ ∑ k, y k * budget k :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hx.2 k) (hy k)
  have h₂ : ∑ k, y k * ∑ i, cost k i * x i = ∑ i, (∑ k, y k * cost k i) * x i := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have h₃ : ∑ i, (v i - ∑ k, y k * cost k i) * x i
      ≤ ∑ i, max 0 (v i - ∑ k, y k * cost k i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    calc (v i - ∑ k, y k * cost k i) * x i
        ≤ max 0 (v i - ∑ k, y k * cost k i) * x i :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (hx.1 i).1
      _ ≤ max 0 (v i - ∑ k, y k * cost k i) * 1 :=
          mul_le_mul_of_nonneg_left (hx.1 i).2 (le_max_left _ _)
      _ = _ := mul_one _
  have h₄ : ∑ i, (v i - ∑ k, y k * cost k i) * x i
      = ∑ i, v i * x i - ∑ i, (∑ k, y k * cost k i) * x i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold priceBound
  linarith

/-- Nonnegative prices bound the value of every affordable set of whole projects. -/
theorem value_le_priceBound {s : Finset ι} (hs : Affordable cost budget s)
    {y : κ → ℝ} (hy : ∀ k, 0 ≤ y k) :
    ∑ i ∈ s, v i ≤ priceBound v cost budget y := by
  classical
  have h := share_le_priceBound v cost budget (x := fun i => if i ∈ s then 1 else 0)
    ⟨fun i => by dsimp only; split_ifs <;> norm_num, fun k => by simpa using hs k⟩ hy
  simpa using h

/-- With more partly done projects than budgets, one of them can be completed or dropped
without changing any spending or losing value. -/
theorem exists_fewer_fractional {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (h : Fintype.card κ < (fractional x).card) :
    ∃ x' : ι → ℝ, (∀ i, 0 ≤ x' i ∧ x' i ≤ 1) ∧
      (∀ k, ∑ i, cost k i * x' i = ∑ i, cost k i * x i) ∧
      ∑ i, v i * x i ≤ ∑ i, v i * x' i ∧ (fractional x').card < (fractional x).card := by
  classical
  have key : ∃ d : ι → ℝ, d ≠ 0 ∧ (∀ i, i ∉ fractional x → d i = 0) ∧
      ∀ k, ∑ i, cost k i * d i = 0 := by
    let T : (ι → ℝ) →ₗ[ℝ] (κ → ℝ) × ({i // i ∉ fractional x} → ℝ) :=
      (Matrix.mulVecLin (Matrix.of cost)).prod (LinearMap.funLeft ℝ ℝ Subtype.val)
    have hT : LinearMap.ker T ≠ ⊥ := by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      have h₁ : Fintype.card {i // i ∉ fractional x}
          = Fintype.card ι - (fractional x).card := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe]
      have h₂ : (fractional x).card ≤ Fintype.card ι := Finset.card_le_univ _
      rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
        Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, h₁]
      omega
    obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT
    have hd' : T d = 0 := hd
    refine ⟨d, hd0, fun i hi => ?_, fun k => ?_⟩
    · exact congrFun (congrArg Prod.snd hd') ⟨i, hi⟩
    · exact congrFun (congrArg Prod.fst hd') k
  obtain ⟨d, hd0, hoff, hcost, hval⟩ : ∃ d : ι → ℝ, d ≠ 0 ∧
      (∀ i, i ∉ fractional x → d i = 0) ∧ (∀ k, ∑ i, cost k i * d i = 0) ∧
      0 ≤ ∑ i, v i * d i := by
    obtain ⟨d, h0, h1, h2⟩ := key
    rcases le_total 0 (∑ i, v i * d i) with h3 | h3
    · exact ⟨d, h0, h1, h2, h3⟩
    · refine ⟨-d, neg_ne_zero.mpr h0, fun i hi => by simp [h1 i hi], fun k => ?_, ?_⟩
      · simp [h2 k]
      · simpa using h3
  have hmem : ∀ i, d i ≠ 0 → 0 < x i ∧ x i < 1 := fun i hi => by
    by_contra hcon
    exact hi (hoff i (by simpa [fractional] using hcon))
  let τ : ι → ℝ := fun i => if 0 < d i then (1 - x i) / d i else x i / (-d i)
  have hne : (Finset.univ.filter fun i => d i ≠ 0).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hd0
    exact ⟨i, by simpa using hi⟩
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image _ τ hne
  have hj0 : d j ≠ 0 := (Finset.mem_filter.mp hj).2
  have hτ : ∀ i, d i ≠ 0 → τ j ≤ τ i := fun i hi => hmin i (by simpa using hi)
  have hpos : 0 ≤ τ j := by
    obtain ⟨h₁, h₂⟩ := hmem j hj0
    simp only [τ]
    split_ifs with hs
    · exact div_nonneg (by linarith) hs.le
    · exact div_nonneg h₁.le (by linarith [not_lt.mp hs])
  have hup : ∀ i, 0 < d i → τ j * d i ≤ 1 - x i := fun i hi => by
    have := hτ i hi.ne'
    simp only [τ, ite_eq_left hi] at this ⊢
    exact (le_div_iff₀ hi).mp this
  have hdown : ∀ i, d i < 0 → τ j * (-d i) ≤ x i := fun i hi => by
    have := hτ i hi.ne
    simp only [τ, ite_eq_right (not_lt.mpr hi.le)] at this ⊢
    exact (le_div_iff₀ (by linarith)).mp this
  refine ⟨fun i => x i + τ j * d i, fun i => ?_, fun k => ?_, ?_, ?_⟩
  · rcases lt_trichotomy (d i) 0 with hi | hi | hi
    · have h₁ := hdown i hi
      have h₂ : τ j * d i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpos hi.le
      constructor <;> linarith [(hx i).1, (hx i).2]
    · simpa [hi] using hx i
    · have h₁ := hup i hi
      have h₂ : 0 ≤ τ j * d i := mul_nonneg hpos hi.le
      constructor <;> linarith [(hx i).1, (hx i).2]
  · have : ∑ i, cost k i * (x i + τ j * d i)
        = ∑ i, cost k i * x i + τ j * ∑ i, cost k i * d i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hcost k, mul_zero, add_zero]
  · have : ∑ i, v i * (x i + τ j * d i) = ∑ i, v i * x i + τ j * ∑ i, v i * d i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    linarith [mul_nonneg hpos hval]
  · refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi => ?_, fun heq => ?_⟩)
    · by_contra hcon
      have h₀ := hoff i hcon
      simp only [fractional, Finset.mem_filter, Finset.mem_univ, true_and, h₀, mul_zero,
        add_zero] at hi hcon
      exact hcon hi
    · have hjx : j ∈ fractional x := by simpa [fractional] using hmem j hj0
      rw [← heq] at hjx
      simp only [fractional, Finset.mem_filter, Finset.mem_univ, true_and] at hjx
      rcases lt_or_gt_of_ne hj0 with hs | hs
      · have : τ j * d j = -x j := by
          simp only [τ, ite_eq_right (not_lt.mpr hs.le)]
          field_simp
        linarith [hjx.1]
      · have : τ j * d j = 1 - x j := by
          simp only [τ, ite_eq_left hs]
          field_simp
        linarith [hjx.2]

/-- Any choice of shares can be changed, with the same spending and no loss of value, so that at
most one project per budget is partly done. -/
theorem exists_few_fractional (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ∃ x' : ι → ℝ, (∀ i, 0 ≤ x' i ∧ x' i ≤ 1) ∧
      (∀ k, ∑ i, cost k i * x' i = ∑ i, cost k i * x i) ∧
      ∑ i, v i * x i ≤ ∑ i, v i * x' i ∧ (fractional x').card ≤ Fintype.card κ := by
  induction hn : (fractional x).card using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases h : (fractional x).card ≤ Fintype.card κ
    · exact ⟨x, hx, fun _ => rfl, le_rfl, h⟩
    · obtain ⟨y, hy, hyc, hyv, hlt⟩ := exists_fewer_fractional v cost hx (not_le.mp h)
      obtain ⟨z, hz, hzc, hzv, hzn⟩ := ih _ (hn ▸ hlt) y hy rfl
      exact ⟨z, hz, fun k => (hzc k).trans (hyc k), hyv.trans hzv, hzn⟩

omit [Fintype κ] in
/-- Dropping every partly done project keeps nonnegative costs within budget. -/
theorem affordable_rounded (hcost : ∀ k i, 0 ≤ cost k i) {x : ι → ℝ}
    (hx : ShareFeasible cost budget x) : Affordable cost budget (rounded x) := by
  intro k
  refine le_trans ?_ (hx.2 k)
  rw [rounded, Finset.sum_filter]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with h
  · rw [h, mul_one]
  · exact mul_nonneg (hcost k i) (hx.1 i).1

/-- Dropping at most one project per budget loses less than `V` per budget. -/
theorem share_lt_rounded_add [Nonempty κ] {V : ℝ} (hV : 0 < V) (hv : ∀ i, v i ≤ V)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (h : (fractional x).card ≤ Fintype.card κ) :
    ∑ i, v i * x i < ∑ i ∈ rounded x, v i + Fintype.card κ * V := by
  have hsplit : ∑ i, v i * x i = ∑ i ∈ rounded x, v i + ∑ i ∈ fractional x, v i * x i := by
    rw [rounded, fractional, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases eq_or_lt_of_le (hx i).2 with h₁ | h₁
    · simp [h₁]
    · rcases eq_or_lt_of_le (hx i).1 with h₀ | h₀
      · simp [← h₀]
      · simp [h₀, h₁, h₁.ne]
  have hκ : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  rw [hsplit, add_lt_add_iff_left]
  rcases (fractional x).eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty]
    positivity
  · calc ∑ i ∈ fractional x, v i * x i < ∑ _i ∈ fractional x, V := by
          refine Finset.sum_lt_sum_of_nonempty hne fun i hi => ?_
          simp only [fractional, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have h₁ : v i * x i ≤ V * x i := mul_le_mul_of_nonneg_right (hv i) hi.1.le
          have h₂ : V * x i < V * 1 := mul_lt_mul_of_pos_left hi.2 hV
          linarith
      _ = (fractional x).card * V := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Fintype.card κ * V := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hV.le

/-- Linear programming duality in the form needed here: a number above the value of every
feasible choice of shares is above some price bound. -/
theorem exists_priceBound_lt {x₀ : ι → ℝ} (hx₀ : ShareFeasible cost budget x₀) {L : ℝ}
    (hL : ∀ x, ShareFeasible cost budget x → ∑ i, v i * x i < L) :
    ∃ y : κ → ℝ, (∀ k, 0 ≤ y k) ∧ priceBound v cost budget y < L := by
  classical
  let T : (ι → ℝ) → (κ → ℝ) × ℝ := fun x => (fun k => ∑ i, cost k i * x i, ∑ i, v i * x i)
  have hTlin : IsLinearMap ℝ T := by
    constructor
    · intro x y
      ext <;> simp [T, mul_add, Finset.sum_add_distrib]
    · intro c x
      ext <;> simp [T, Finset.mul_sum, mul_left_comm]
  have hTcont : Continuous T := by fun_prop
  let K : Set ((κ → ℝ) × ℝ) := T '' Set.Icc 0 1
  let Q : Set ((κ → ℝ) × ℝ) := Set.Iic budget ×ˢ Set.Ici L
  have hdisj : Disjoint K Q := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hq
    exact absurd hq.2 (not_le.mpr (hL x ⟨fun i => ⟨hx.1 i, hx.2 i⟩, fun k => hq.1 k⟩))
  obtain ⟨f, u, w, hu, huw, hw⟩ := geometric_hahn_banach_compact_closed
    ((convex_Icc (0 : ι → ℝ) 1).is_linear_image hTlin)
    ((isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).image hTcont)
    ((convex_Iic budget).prod (convex_Ici L)) (isClosed_Iic.prod isClosed_Ici) hdisj
  let a : κ → ℝ := fun k => f (Pi.single k 1, 0)
  let l : ℝ := f (0, 1)
  have hf : ∀ z t, f (z, t) = ∑ k, z k * a k + t * l := by
    intro z t
    have h₁ : ((z, t) : (κ → ℝ) × ℝ)
        = ∑ k, z k • ((Pi.single k 1, 0) : (κ → ℝ) × ℝ) + t • ((0, 1) : (κ → ℝ) × ℝ) := by
      ext j
      · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum]
    rw [h₁, map_add, map_sum]
    simp only [map_smul, smul_eq_mul, a, l]
  have hQ : w < f (budget, L) := hw _ ⟨le_refl budget, le_refl L⟩
  have ha : ∀ k, a k ≤ 0 := by
    intro k
    by_contra hk
    push Not at hk
    have hN : 0 ≤ (f (budget, L) - w) / a k := div_nonneg (by linarith) hk.le
    have hmem : ((budget - ((f (budget, L) - w) / a k) • Pi.single k 1, L) : (κ → ℝ) × ℝ) ∈ Q := by
      refine ⟨fun j => ?_, le_refl L⟩
      have : 0 ≤ ((f (budget, L) - w) / a k) * (Pi.single k (1 : ℝ) : κ → ℝ) j := by
        refine mul_nonneg hN ?_
        rw [Pi.single_apply]
        split_ifs <;> norm_num
      simpa using this
    have h₁ := hw _ hmem
    have h₂ : ((budget - ((f (budget, L) - w) / a k) • Pi.single k 1, L) : (κ → ℝ) × ℝ)
        = (budget, L) - ((f (budget, L) - w) / a k) • ((Pi.single k 1, 0) : (κ → ℝ) × ℝ) := by
      ext <;> simp
    rw [h₂, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hk.ne'] at h₁
    linarith
  have hl : 0 ≤ l := by
    by_contra hk
    push Not at hk
    have hN : 0 ≤ (f (budget, L) - w) / (-l) := div_nonneg (by linarith) (by linarith)
    have h₁ := hw (budget, L + (f (budget, L) - w) / (-l))
      ⟨le_refl budget, by simpa using hN⟩
    rw [hf, add_mul, ← add_assoc, ← hf] at h₁
    have h₂ : (f (budget, L) - w) / (-l) * l = -(f (budget, L) - w) := by
      field_simp [hk.ne]
    linarith
  have hKlt : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
      ∑ k, (∑ i, cost k i * x i) * a k + (∑ i, v i * x i) * l
        < ∑ k, budget k * a k + L * l := by
    intro x hx
    have h₁ := hu (T x) ⟨x, ⟨fun i => (hx i).1, fun i => (hx i).2⟩, rfl⟩
    rw [hf] at h₁ hQ
    linarith
  have hl0 : 0 < l := by
    rcases hl.lt_or_eq with h | h
    · exact h
    · exfalso
      have h₁ := hKlt x₀ hx₀.1
      rw [← h, mul_zero, mul_zero, add_zero, add_zero] at h₁
      exact absurd h₁ (not_lt.mpr (Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonpos_right (hx₀.2 k) (ha k)))
  refine ⟨fun k => -a k / l, fun k => div_nonneg (by linarith [ha k]) hl, ?_⟩
  let x : ι → ℝ := fun i => if 0 < v i - ∑ k, -a k / l * cost k i then 1 else 0
  have h₁ := hKlt x fun i => by simp only [x]; split_ifs <;> norm_num
  have hmax : ∑ i, max 0 (v i - ∑ k, -a k / l * cost k i)
      = ∑ i, v i * x i + (∑ k, (∑ i, cost k i * x i) * a k) / l := by
    have h₂ : (∑ k, (∑ i, cost k i * x i) * a k) / l
        = -∑ i, (∑ k, -a k / l * cost k i) * x i := by
      simp only [Finset.sum_mul, Finset.sum_div]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h₂, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [x]
    split_ifs with h
    · rw [max_eq_right h.le]
      ring
    · rw [max_eq_left (not_lt.mp h)]
      ring
  have hb : ∑ k, -a k / l * budget k = -(∑ k, budget k * a k) / l := by
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h₃ : (∑ k, (∑ i, cost k i * x i) * a k) / l + ∑ i, v i * x i
      < (∑ k, budget k * a k) / l + L := by
    have := div_lt_div_of_pos_right h₁ hl0
    rwa [add_div, add_div, mul_div_cancel_right₀ _ hl0.ne', mul_div_cancel_right₀ _ hl0.ne']
      at this
  unfold priceBound
  rw [hmax, hb, neg_div]
  linarith

omit [Fintype κ] in
/-- A feasible choice of shares of the greatest value exists. -/
theorem exists_best_share {x₀ : ι → ℝ} (hx₀ : ShareFeasible cost budget x₀) :
    ∃ x, ShareFeasible cost budget x ∧
      ∀ z, ShareFeasible cost budget z → ∑ i, v i * z i ≤ ∑ i, v i * x i := by
  have hcomp : IsCompact {x : ι → ℝ | ShareFeasible cost budget x} := by
    refine (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).of_isClosed_subset ?_
      fun x hx => ⟨fun i => (hx.1 i).1, fun i => (hx.1 i).2⟩
    simp only [ShareFeasible, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun i => IsClosed.inter ?_ ?_)
      (isClosed_iInter fun k => ?_)
    · exact isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_le (by fun_prop) (by fun_prop)
  obtain ⟨x, hx, hmax⟩ := hcomp.exists_isMaxOn ⟨x₀, hx₀⟩
    (f := fun x => ∑ i, v i * x i) (by fun_prop)
  exact ⟨x, hx, fun z hz => hmax hz⟩

/-- **A certificate always exists.** With nonnegative costs and budgets and no project worth more
than `V`, some affordable set and some prices prove that the set loses less than `V` per budget
against every affordable set. The number of projects does not enter. -/
theorem exists_certificate [Nonempty κ] (hcost : ∀ k i, 0 ≤ cost k i) (hbudget : ∀ k, 0 ≤ budget k)
    {V : ℝ} (hV : 0 < V) (hv : ∀ i, v i ≤ V) :
    ∃ (s : Finset ι) (y : κ → ℝ), Affordable cost budget s ∧ (∀ k, 0 ≤ y k) ∧
      priceBound v cost budget y < ∑ i ∈ s, v i + Fintype.card κ * V := by
  have h₀ : ShareFeasible cost budget 0 :=
    ⟨fun i => by simp, fun k => by simpa using hbudget k⟩
  obtain ⟨x, hx, hbest⟩ := exists_best_share v cost budget h₀
  obtain ⟨x', hx', hspend, hval, hcard⟩ := exists_few_fractional v cost x hx.1
  have hfeas : ShareFeasible cost budget x' := ⟨hx', fun k => (hspend k).trans_le (hx.2 k)⟩
  obtain ⟨y, hy, hlt⟩ := exists_priceBound_lt v cost budget h₀
    (L := ∑ i ∈ rounded x', v i + Fintype.card κ * V) fun z hz =>
      ((hbest z hz).trans hval).trans_lt (share_lt_rounded_add v hV hv hx' hcard)
  exact ⟨rounded x', y, affordable_rounded cost budget hcost hfeas, hy, hlt⟩

omit [Fintype ι] in
/-- **The number of budgets is the best constant.** A certified loss below `c * V` is possible for
every finite list of projects exactly when `c` is at least the number of budgets. -/
theorem certificate_constant_iff [Nonempty κ] (c : ℝ) :
    (∀ (n : ℕ) (v : Fin n → ℝ) (cost : κ → Fin n → ℝ) (budget : κ → ℝ) (V : ℝ),
      (∀ k i, 0 ≤ cost k i) → (∀ k, 0 ≤ budget k) → 0 < V → (∀ i, v i ≤ V) →
      ∃ (s : Finset (Fin n)) (y : κ → ℝ), Affordable cost budget s ∧ (∀ k, 0 ≤ y k) ∧
        priceBound v cost budget y < ∑ i ∈ s, v i + c * V) ↔ (Fintype.card κ : ℝ) ≤ c := by
  classical
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have hm : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
    let e := Fintype.equivFin κ
    let b : ℝ := max 0 (c / Fintype.card κ)
    have hb0 : 0 ≤ b := le_max_left _ _
    have hb1 : b < 1 := max_lt one_pos ((div_lt_one hm).mpr hc)
    have hbc : c ≤ Fintype.card κ * b := by
      have := le_max_right 0 (c / (Fintype.card κ : ℝ))
      rwa [div_le_iff₀' hm] at this
    obtain ⟨s, y, hs, hy, hlt⟩ := h (Fintype.card κ) (fun _ => 1)
      (fun k i => if e k = i then 1 else 0) (fun _ => b) 1
      (fun k i => by split_ifs <;> norm_num) (fun _ => hb0) one_pos (fun _ => le_rfl)
    have hempty : s = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun i hi => ?_
      have h₁ := hs (e.symm i)
      simp only [Equiv.apply_symm_apply, Finset.sum_ite_eq, ite_eq_left hi] at h₁
      linarith
    have h₂ := share_le_priceBound (fun _ : Fin (Fintype.card κ) => (1 : ℝ))
      (fun (k : κ) i => if e k = i then (1 : ℝ) else 0) (fun _ => b) (x := fun _ => b)
      ⟨fun _ => ⟨hb0, hb1.le⟩, fun k => by simp⟩ hy
    rw [hempty, Finset.sum_empty] at hlt
    simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h₂
    linarith
  · intro hc n v cost budget V hcost hbudget hV hv
    obtain ⟨s, y, hs, hy, hlt⟩ := exists_certificate v cost budget hcost hbudget hV hv
    exact ⟨s, y, hs, hy, hlt.trans_le (by gcongr)⟩

/-- **Nonnegative costs are needed.** One project that frees room for `n` others, each worth `1`,
can be too dear by itself. Already with two budgets no affordable set does anything, while every
price bound stays above `n / 2`. -/
theorem unlocking_has_no_constant (n : ℕ) :
    ∃ (v : Option (Fin n) → ℝ) (cost : Fin 2 → Option (Fin n) → ℝ) (budget : Fin 2 → ℝ),
      (∀ k, 0 ≤ budget k) ∧ (∀ i, v i ≤ 1) ∧
      ∀ s y, Affordable cost budget s → (∀ k, 0 ≤ y k) →
        ∑ i ∈ s, v i + n / 2 ≤ priceBound v cost budget y := by
  classical
  let v : Option (Fin n) → ℝ := fun i => i.elim 0 fun _ => 1
  let cost : Fin 2 → Option (Fin n) → ℝ :=
    ![fun i => i.elim 1 fun _ => 0, fun i => i.elim (-n) fun _ => 1]
  refine ⟨v, cost, ![1 / 2, 0], fun k => ?_, fun i => ?_, fun s y hs hy => ?_⟩
  · fin_cases k <;> norm_num
  · cases i <;> simp [v]
  · have hnone : none ∉ s := fun hmem => by
      have h₁ := hs 0
      have h₂ : cost 0 none ≤ ∑ i ∈ s, cost 0 i :=
        Finset.single_le_sum (f := cost 0) (fun i _ => by cases i <;> simp [cost]) hmem
      simp [cost] at h₁ h₂
      linarith
    have hzero : ∑ i ∈ s, v i ≤ 0 := by
      have h₁ := hs 1
      have h₂ : ∑ i ∈ s, cost 1 i = ∑ i ∈ s, v i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        cases i with
        | none => exact absurd hi hnone
        | some i => simp [cost, v]
      rw [h₂] at h₁
      simpa using h₁
    have hhalf := share_le_priceBound v cost ![1 / 2, 0] (x := fun _ => 1 / 2)
      ⟨fun _ => by norm_num, fun k => by
        fin_cases k
        · simp [cost, Fintype.sum_option]
        · simp [cost, Fintype.sum_option]⟩ hy
    have hsum : ∑ i, v i * (1 / 2 : ℝ) = n / 2 := by
      simp [v, Fintype.sum_option]
      ring
    linarith

/-- Value of six retrofits in the worked example, in whole thousands of dollars a year. -/
def retrofitValue : Fin 6 → ℤ := ![10, 20, 5, 15, 4, 13]

/-- Capital (ten thousand dollars) and crew weeks for the six retrofits. -/
def retrofitCost : Fin 2 → Fin 6 → ℝ := ![![2, 5, 4, 6, 6, 5], ![9, 1, 7, 9, 1, 2]]

/-- The capital and crew budgets in the worked example. -/
def retrofitBudget : Fin 2 → ℝ := ![19, 21]

/-- **Worked example.** Retrofits `0, 1, 3, 5` are affordable and worth `58`. Prices of `1 / 2` on
capital and `1` on crew time bound every affordable set by `58.5`. Values are whole numbers, so
this choice is the best one. -/
theorem retrofit_example :
    Affordable retrofitCost retrofitBudget {0, 1, 3, 5} ∧
      ∑ i ∈ ({0, 1, 3, 5} : Finset (Fin 6)), retrofitValue i = 58 ∧
      ∀ s, Affordable retrofitCost retrofitBudget s → ∑ i ∈ s, retrofitValue i ≤ 58 := by
  refine ⟨fun k => ?_, by decide, fun s hs => ?_⟩
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    fin_cases k <;> norm_num [retrofitCost, retrofitBudget]
  · have h := value_le_priceBound (fun i => (retrofitValue i : ℝ)) retrofitCost retrofitBudget hs
      (y := ![1 / 2, 1]) fun k => by fin_cases k <;> norm_num
    have hb : priceBound (fun i => (retrofitValue i : ℝ)) retrofitCost retrofitBudget
        ![1 / 2, 1] = 117 / 2 := by
      norm_num [priceBound, retrofitValue, retrofitCost, retrofitBudget, Fin.sum_univ_succ]
    rw [hb] at h
    have h' : ((∑ i ∈ s, retrofitValue i : ℤ) : ℝ) < ((59 : ℤ) : ℝ) := by
      push_cast
      linarith
    have := Int.cast_lt.mp h'
    omega

open EnergyLib.Foundations.Planning in
/-- The certificate for a portfolio of `n` indivisible investments under several budgets, such as
capital, crew hours and outage days: a portfolio within every budget, and prices whose bound holds
for every portfolio within every budget and exceeds this one by less than `V` per budget. -/
theorem exists_portfolio [Nonempty κ] {n : ℕ} (value : Fin n → ℝ) (cost : κ → Fin n → ℝ)
    (budget : κ → ℝ) (hcost : ∀ k i, 0 ≤ cost k i) (hbudget : ∀ k, 0 ≤ budget k)
    {V : ℝ} (hV : 0 < V) (hv : ∀ i, value i ≤ V) :
    ∃ (selected : Fin n → Bool) (y : κ → ℝ),
      (∀ k, investmentFeasible n selected (cost k) (budget k)) ∧ (∀ k, 0 ≤ y k) ∧
      (∀ other : Fin n → Bool, (∀ k, investmentFeasible n other (cost k) (budget k)) →
        (∑ i, if other i then value i else 0) ≤ priceBound value cost budget y) ∧
      priceBound value cost budget y
        < (∑ i, if selected i then value i else 0) + Fintype.card κ * V := by
  classical
  obtain ⟨s, y, hs, hy, hlt⟩ := exists_certificate value cost budget hcost hbudget hV hv
  refine ⟨fun i => decide (i ∈ s), y, fun k => ?_, hy, fun other hother => ?_, ?_⟩
  · simpa [investmentFeasible] using hs k
  · rw [← Finset.sum_filter]
    refine value_le_priceBound value cost budget (fun k => ?_) hy
    rw [Finset.sum_filter]
    exact hother k
  · simpa using hlt

end

end EnergyLib.PriceCertificate
