-- SPDX-License-Identifier: 0BSD
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# What sharing fairly costs in total output

Several plants share lines that cannot carry everything, so some output has to be cut. Cutting for
the largest total can shut a plant down completely. Two usual fair rules are *proportional
fairness* (no other feasible plan raises the sum of relative changes, or, the same on a convex set,
the product of the outputs is largest) and *equal percentages* (every plant runs at the same share
of what it could do alone, as large as possible). Here `U` is the set of outputs that can be
delivered, `M j` is the most plant `j` can deliver alone, `L` is at least every `M j` and `n` is the
number of plants.

* `isProportionallyFair_iff_isMaxOn`, `exists_isProportionallyFair`,
  `IsProportionallyFair.unique`: on a convex set proportional fairness is the same as the largest
  product; on a compact one there is exactly one such plan.
* `IsProportionallyFair.best_le`: every plant keeps at least `M j / n`.
* `IsProportionallyFair.total_ge`: the total is at least `(2√(∑ M / L) - 1) / n` of any feasible
  total. `proportional_sharp`: this is attained for every square number of equal plants.
* `equalShare_total_ge`: equal percentages keep at least `4 (∑ M / L) / (n + 1)²` of any feasible
  total. `equal_sharp`: attained for every odd number of equal plants.
* `equal_guarantee_le`: proportional fairness never has the weaker guarantee.
* `exists_fair_curtailment`: both facts for plants behind shared lines.
* `no_guarantee_without_convexity`: with plants that are only on or off, the plan with the largest
  product can lose all but any given share of the total.

The bounds are those of D. Bertsimas, V. F. Farias and N. Trichakis, *The price of fairness*,
Operations Research 59 (2011); Cao, Ding and Granot (arXiv:2311.18339) give the exact worst case for
every `n` and every `M`, which is sharper than `total_ge` when the square root is not a whole
number. Proportional fairness and the line network of the sharp examples are from F. Kelly (1997,
1998). The guarantees compare delivered totals only; they say nothing about prices or about what a
plant earns.
-/

@[expose] public section

open scoped BigOperators

namespace EnergyLib.FairShares

noncomputable section

variable {ι : Type*} [Fintype ι] {U : Set (ι → ℝ)} {M z u : ι → ℝ} {L : ℝ}

/-- No feasible plan raises the sum of relative changes from `z`. -/
def IsProportionallyFair (U : Set (ι → ℝ)) (z : ι → ℝ) : Prop :=
  z ∈ U ∧ (∀ j, 0 < z j) ∧ ∀ u ∈ U, ∑ j, u j / z j ≤ Fintype.card ι

/-- `t` is the largest common share of the best values `M` that is feasible. -/
def IsEqualShare (U : Set (ι → ℝ)) (M : ι → ℝ) (t : ℝ) : Prop :=
  IsGreatest {t : ℝ | (fun j => t * M j) ∈ U} t

/-! ### Proportional fairness -/

/-- Every plant keeps at least one `n`-th of anything it could get. -/
theorem IsProportionallyFair.best_le (h0 : ∀ u ∈ U, ∀ j, 0 ≤ u j)
    (h : IsProportionallyFair U z) (hu : u ∈ U) (j : ι) : u j ≤ Fintype.card ι * z j := by
  have h₁ : u j / z j ≤ ∑ i, u i / z i :=
    Finset.single_le_sum (f := fun i => u i / z i)
      (fun i _ => div_nonneg (h0 u hu i) (h.2.1 i).le) (Finset.mem_univ j)
  exact (div_le_iff₀ (h.2.1 j)).1 (h₁.trans (h.2.2 u hu))

/-- There is at most one proportionally fair plan. -/
theorem IsProportionallyFair.unique {w : ι → ℝ} (hz : IsProportionallyFair U z)
    (hw : IsProportionallyFair U w) : z = w := by
  have hterm : ∀ j, w j / z j + z j / w j - 2 = (w j - z j) ^ 2 / (z j * w j) := fun j => by
    have := (hz.2.1 j).ne'
    have := (hw.2.1 j).ne'
    field_simp
    ring
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ w j / z j + z j / w j - 2 := fun j _ => by
    rw [hterm]
    exact div_nonneg (sq_nonneg _) (mul_pos (hz.2.1 j) (hw.2.1 j)).le
  have hsum : ∑ j, (w j / z j + z j / w j - 2) ≤ 0 := by
    have h₁ := hz.2.2 w hw.1
    have h₂ := hw.2.2 z hz.1
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    linarith
  funext j
  have h₀ := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm hsum (Finset.sum_nonneg hnn)) j
    (Finset.mem_univ j)
  rw [hterm, div_eq_zero_iff] at h₀
  rcases h₀ with h₀ | h₀
  · have := pow_eq_zero_iff (two_ne_zero) |>.1 h₀
    linarith
  · exact absurd h₀ (mul_pos (hz.2.1 j) (hw.2.1 j)).ne'

/-- A proportionally fair plan has the largest product of outputs. -/
theorem IsProportionallyFair.isMaxOn (h0 : ∀ u ∈ U, ∀ j, 0 ≤ u j)
    (h : IsProportionallyFair U z) : IsMaxOn (fun u : ι → ℝ => ∏ j, u j) U z := by
  intro u hu
  change ∏ j, u j ≤ ∏ j, z j
  have hP : 0 < ∏ j, z j := Finset.prod_pos fun j _ => h.2.1 j
  have h₁ : ∏ j, u j / z j ≤ 1 := by
    calc ∏ j, u j / z j ≤ ∏ j, Real.exp (u j / z j - 1) :=
          Finset.prod_le_prod₀ (fun j _ => div_nonneg (h0 u hu j) (h.2.1 j).le) fun j _ => by
            have := Real.add_one_le_exp (u j / z j - 1)
            linarith
      _ = Real.exp (∑ j, (u j / z j - 1)) := (Real.exp_sum _ _).symm
      _ ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have := h.2.2 u hu
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          linarith
  rw [Finset.prod_div_distrib, div_le_one hP] at h₁
  exact h₁

/-- On a convex set, a positive plan with the largest product is proportionally fair. -/
theorem isProportionallyFair_of_isMaxOn (hconv : Convex ℝ U) (hz : z ∈ U) (hpos : ∀ j, 0 < z j)
    (hmax : IsMaxOn (fun u : ι → ℝ => ∏ j, u j) U z) : IsProportionallyFair U z := by
  classical
  refine ⟨hz, hpos, fun u hu => ?_⟩
  have hP : 0 < ∏ j, z j := Finset.prod_pos fun j _ => hpos j
  have hderiv : HasDerivAt (fun t : ℝ => ∏ j, (z j + t * (u j - z j)))
      (∑ j, (∏ k ∈ Finset.univ.erase j, (z k + 0 * (u k - z k))) • (u j - z j)) 0 :=
    HasDerivAt.fun_finsetProd fun j _ => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u j - z j)).const_add (z j)
  have hloc : IsLocalMaxOn (fun t : ℝ => ∏ j, (z j + t * (u j - z j))) (Set.Icc 0 1) 0 := by
    refine Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => ?_
    have hm : (fun j => z j + t * (u j - z j)) ∈ U := by
      have := hconv hz hu (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
      convert this using 1
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simpa using hmax hm
  have hcone : (1 : ℝ) ∈ posTangentConeAt (Set.Icc (0 : ℝ) 1) 0 := by
    have := sub_mem_posTangentConeAt_of_segment_subset (x := (0 : ℝ)) (y := 1) (s := Set.Icc 0 1)
      (by rw [segment_eq_Icc zero_le_one])
    simpa using this
  have hle := hloc.hasFDerivWithinAt_nonpos hderiv.hasFDerivAt.hasFDerivWithinAt hcone
  have hsum : ∑ j, (∏ k ∈ Finset.univ.erase j, (z k + 0 * (u k - z k))) • (u j - z j)
      = (∏ j, z j) * (∑ j, u j / z j - Fintype.card ι) := by
    have hc : (Fintype.card ι : ℝ) = ∑ _j : ι, (1 : ℝ) := by simp
    rw [hc, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h₁ := Finset.mul_prod_erase Finset.univ z (Finset.mem_univ j)
    have h₂ := (hpos j).ne'
    simp only [zero_mul, add_zero, smul_eq_mul]
    rw [← h₁]
    field_simp
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hle
  rw [hsum] at hle
  have := nonpos_of_mul_nonpos_right hle hP
  linarith

/-- On a convex set of nonnegative plans, proportional fairness is the largest product. -/
theorem isProportionallyFair_iff_isMaxOn (hconv : Convex ℝ U) (h0 : ∀ u ∈ U, ∀ j, 0 ≤ u j)
    (hz : z ∈ U) (hpos : ∀ j, 0 < z j) :
    IsProportionallyFair U z ↔ IsMaxOn (fun u : ι → ℝ => ∏ j, u j) U z :=
  ⟨fun h => h.isMaxOn h0, isProportionallyFair_of_isMaxOn hconv hz hpos⟩

/-- A compact convex set with one plan where every plant runs has a proportionally fair plan. -/
theorem exists_isProportionallyFair (hcomp : IsCompact U) (hconv : Convex ℝ U)
    (h0 : ∀ u ∈ U, ∀ j, 0 ≤ u j) (hpos : ∃ u ∈ U, ∀ j, 0 < u j) :
    ∃ z, IsProportionallyFair U z := by
  obtain ⟨v, hv, hvpos⟩ := hpos
  obtain ⟨z, hz, hmax⟩ := hcomp.exists_isMaxOn ⟨v, hv⟩
    (f := fun u : ι → ℝ => ∏ j, u j)
    (continuous_finsetProd _ fun j _ => continuous_apply j).continuousOn
  have hP : 0 < ∏ j, z j := (Finset.prod_pos fun j _ => hvpos j).trans_le (hmax hv)
  refine ⟨z, isProportionallyFair_of_isMaxOn hconv hz (fun j => ?_) hmax⟩
  refine (h0 z hz j).lt_of_ne fun h => hP.ne' ?_
  exact Finset.prod_eq_zero (Finset.mem_univ j) h.symm

/-- The comparison for one plant, whose sum over all plants is the guarantee. -/
theorem single_plant_bound {n S m x y : ℝ} (hn : 0 < n) (hL : 0 < L) (hS : 0 ≤ S) (hy : 0 < y)
    (h0 : 0 ≤ x) (hx : x ≤ m) (hm : m ≤ n * y) (hmL : m ≤ L) :
    m / n ≤ y + S / n ^ 2 * (x / y) - (2 * √(S / L) - 1) / n * x := by
  obtain ⟨q, hq, hq0⟩ : ∃ q, √(S / L) = q ∧ 0 ≤ q := ⟨_, rfl, Real.sqrt_nonneg _⟩
  have hSq : S = q ^ 2 * L := by
    rw [← hq, Real.sq_sqrt (div_nonneg hS hL.le)]
    field_simp
  have hE : 0 ≤ (n * y) ^ 2 - n * y * m + q ^ 2 * L * x - 2 * q * x * (n * y) + x * (n * y) := by
    rcases (h0.trans hx).eq_or_lt with h | h
    · have : x = 0 := le_antisymm (h ▸ hx) h0
      subst this
      rw [← h]
      nlinarith [sq_nonneg (n * y)]
    · refine (mul_nonneg_iff_of_pos_left h).1 ?_
      have e : m * ((n * y) ^ 2 - n * y * m + q ^ 2 * L * x - 2 * q * x * (n * y) + x * (n * y))
          = x * (q * m - n * y) ^ 2 + (m - x) * (n * y * (n * y - m))
            + q ^ 2 * m * x * (L - m) := by ring
      rw [e]
      have h₁ : 0 ≤ x * (q * m - n * y) ^ 2 := mul_nonneg h0 (sq_nonneg _)
      have h₂ : 0 ≤ (m - x) * (n * y * (n * y - m)) :=
        mul_nonneg (sub_nonneg.2 hx) (mul_nonneg (mul_pos hn hy).le (sub_nonneg.2 hm))
      have h₃ : 0 ≤ q ^ 2 * m * x * (L - m) :=
        mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg q) h.le) h0) (sub_nonneg.2 hmL)
      linarith
  rw [hq, hSq, ← sub_nonneg]
  have e : y + q ^ 2 * L / n ^ 2 * (x / y) - (2 * q - 1) / n * x - m / n
      = ((n * y) ^ 2 - n * y * m + q ^ 2 * L * x - 2 * q * x * (n * y) + x * (n * y))
        / (n ^ 2 * y) := by
    field_simp
    ring
  rw [e]
  exact div_nonneg hE (by positivity)

/-- **What proportional fairness costs.** If every best value `M j` is reached by some feasible plan
and none exceeds `L`, the fair total is at least `(2√(∑ M / L) - 1) / n` of any feasible total. -/
theorem IsProportionallyFair.total_ge (h0 : ∀ u ∈ U, ∀ j, 0 ≤ u j)
    (hM : ∀ u ∈ U, ∀ j, u j ≤ M j) (hatt : ∀ j, ∃ u ∈ U, u j = M j) (hML : ∀ j, M j ≤ L)
    (hL : 0 < L) (h : IsProportionallyFair U z) (hu : u ∈ U) :
    (2 * √((∑ j, M j) / L) - 1) / Fintype.card ι * ∑ j, u j ≤ ∑ j, z j := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hM0 : ∀ j, 0 ≤ M j := fun j => (h0 u hu j).trans (hM u hu j)
  have hS : 0 ≤ ∑ j, M j := Finset.sum_nonneg fun j _ => hM0 j
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
    single_plant_bound hn hL hS (h.2.1 j) (h0 u hu j) (hM u hu j)
      (by obtain ⟨v, hv, hvj⟩ := hatt j; exact hvj ▸ h.best_le h0 hv j) (hML j)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_div] at hsum
  have h₁ : (∑ j, M j) / (Fintype.card ι : ℝ) ^ 2 * ∑ j, u j / z j
      ≤ (∑ j, M j) / (Fintype.card ι : ℝ) := by
    calc (∑ j, M j) / (Fintype.card ι : ℝ) ^ 2 * ∑ j, u j / z j
        ≤ (∑ j, M j) / (Fintype.card ι : ℝ) ^ 2 * Fintype.card ι :=
          mul_le_mul_of_nonneg_left (h.2.2 u hu) (by positivity)
      _ = (∑ j, M j) / (Fintype.card ι : ℝ) := by field_simp
  linarith

/-! ### Equal percentages -/

/-- On a convex set where output can always be lowered, a feasible plan `u` forces the common share
to be at least `1 / (n + 1 - ∑ u j / M j)`. -/
theorem IsEqualShare.one_le_mul (hconv : Convex ℝ U)
    (hdown : ∀ u ∈ U, ∀ y : ι → ℝ, (∀ j, 0 ≤ y j ∧ y j ≤ u j) → y ∈ U)
    (h0 : ∀ u ∈ U, ∀ j, 0 ≤ u j) (hM : ∀ u ∈ U, ∀ j, u j ≤ M j) (hatt : ∀ j, ∃ u ∈ U, u j = M j)
    (hpos : ∀ j, 0 < M j) {t : ℝ} (ht : IsEqualShare U M t) (hu : u ∈ U) :
    1 ≤ t * (Fintype.card ι + 1 - ∑ j, u j / M j) := by
  classical
  have hle : ∀ j, u j / M j ≤ 1 := fun j => (div_le_one (hpos j)).2 (hM u hu j)
  have hD : 1 ≤ (Fintype.card ι : ℝ) + 1 - ∑ j, u j / M j := by
    have : ∑ j, u j / M j ≤ ∑ _j : ι, (1 : ℝ) := Finset.sum_le_sum fun j _ => hle j
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at this
    linarith
  obtain ⟨D, hDdef⟩ : ∃ D, (Fintype.card ι : ℝ) + 1 - ∑ j, u j / M j = D := ⟨_, rfl⟩
  rw [hDdef] at hD ⊢
  have hD0 : 0 < D := by linarith
  have hsingle : ∀ j, (Pi.single j (M j) : ι → ℝ) ∈ U := fun j => by
    obtain ⟨v, hv, hvj⟩ := hatt j
    refine hdown v hv _ fun i => ?_
    rcases eq_or_ne i j with rfl | hij
    · simp [(hpos i).le, hvj]
    · simp [hij, h0 v hv i]
  have hmem : (fun j => D⁻¹ * M j) ∈ U := by
    have := hconv.sum_mem (t := (Finset.univ : Finset (Option ι)))
      (w := fun o => o.elim D⁻¹ fun j => D⁻¹ * (1 - u j / M j))
      (z := fun o => o.elim u fun j => Pi.single j (M j))
      (by
        rintro (_ | j) -
        · exact (inv_pos.2 hD0).le
        · exact mul_nonneg (inv_pos.2 hD0).le (sub_nonneg.2 (hle j)))
      (by
        rw [Fintype.sum_option]
        simp only [Option.elim_none, Option.elim_some]
        rw [← Finset.mul_sum, Finset.sum_sub_distrib]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        have : (Fintype.card ι : ℝ) - ∑ j, u j / M j = D - 1 := by linarith
        rw [this]
        field_simp
        ring)
      (by
        rintro (_ | j) -
        · exact hu
        · exact hsingle j)
    convert this using 1
    funext i
    rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj.symm])
      (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]
    have := (hpos i).ne'
    field_simp
    ring
  have h₁ : D⁻¹ ≤ t := ht.2 hmem
  calc (1 : ℝ) = D⁻¹ * D := (inv_mul_cancel₀ hD0.ne').symm
    _ ≤ t * D := mul_le_mul_of_nonneg_right h₁ hD0.le

/-- **What equal percentages cost.** The common share keeps at least `4 (∑ M / L) / (n + 1)²` of any
feasible total. -/
theorem equalShare_total_ge (hconv : Convex ℝ U)
    (hdown : ∀ u ∈ U, ∀ y : ι → ℝ, (∀ j, 0 ≤ y j ∧ y j ≤ u j) → y ∈ U)
    (h0 : ∀ u ∈ U, ∀ j, 0 ≤ u j) (hM : ∀ u ∈ U, ∀ j, u j ≤ M j) (hatt : ∀ j, ∃ u ∈ U, u j = M j)
    (hpos : ∀ j, 0 < M j) (hML : ∀ j, M j ≤ L) (hL : 0 < L) {t : ℝ} (ht : IsEqualShare U M t)
    (hu : u ∈ U) :
    4 * ((∑ j, M j) / L) / (Fintype.card ι + 1) ^ 2 * ∑ j, u j ≤ ∑ j, t * M j := by
  have h₁ := ht.one_le_mul hconv hdown h0 hM hatt hpos hu
  obtain ⟨S, hS⟩ : ∃ S, ∑ j, u j / M j = S := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun j _ => div_nonneg (h0 u hu j) (hpos j).le
  have hSn : S ≤ Fintype.card ι := by
    have : ∑ j, u j / M j ≤ ∑ _j : ι, (1 : ℝ) :=
      Finset.sum_le_sum fun j _ => (div_le_one (hpos j)).2 (hM u hu j)
    simpa [hS] using this
  have huS : ∑ j, u j ≤ L * S := by
    rw [← hS, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hj := div_nonneg (h0 u hu j) (hpos j).le
    calc u j = M j * (u j / M j) := by have := (hpos j).ne'; field_simp
      _ ≤ L * (u j / M j) := mul_le_mul_of_nonneg_right (hML j) hj
  rw [hS] at h₁
  have hn : (0 : ℝ) < Fintype.card ι + 1 := by positivity
  have hD : (0 : ℝ) < Fintype.card ι + 1 - S := by linarith
  have ht0 : 0 < t := pos_of_mul_pos_left (by linarith) hD.le
  have hMs : 0 ≤ ∑ j, M j := Finset.sum_nonneg fun j _ => (hpos j).le
  have h₂ : 4 * S / (Fintype.card ι + 1) ^ 2 ≤ t := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h₁ hS0,
      mul_nonneg ht0.le (sq_nonneg ((Fintype.card ι : ℝ) + 1 - 2 * S))]
  calc 4 * ((∑ j, M j) / L) / ((Fintype.card ι : ℝ) + 1) ^ 2 * ∑ j, u j
      ≤ 4 * ((∑ j, M j) / L) / ((Fintype.card ι : ℝ) + 1) ^ 2 * (L * S) :=
        mul_le_mul_of_nonneg_left huS (by positivity)
    _ = (∑ j, M j) * (4 * S / ((Fintype.card ι : ℝ) + 1) ^ 2) := by field_simp
    _ ≤ (∑ j, M j) * t := mul_le_mul_of_nonneg_left h₂ hMs
    _ = ∑ j, t * M j := by rw [← Finset.mul_sum, mul_comm]

/-- Proportional fairness never has the weaker of the two guarantees. Here `m` is `∑ M / L`. -/
theorem equal_guarantee_le {n m : ℝ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    4 * m / (n + 1) ^ 2 ≤ (2 * √m - 1) / n := by
  obtain ⟨q, hq, hq0⟩ : ∃ q, √m = q ∧ 0 ≤ q := ⟨_, rfl, Real.sqrt_nonneg _⟩
  have hmq : m = q ^ 2 := by rw [← hq, Real.sq_sqrt (by linarith)]
  have hq1 : 1 ≤ q := by nlinarith
  rw [hq, div_le_div_iff₀ (by nlinarith) (by linarith), hmq]
  obtain ⟨d, hd⟩ : ∃ d, n = q ^ 2 + d := ⟨n - q ^ 2, by ring⟩
  have hd0 : 0 ≤ d := by rw [hmq] at hmn; linarith
  have e : (2 * q - 1) * (n + 1) ^ 2 - 4 * q ^ 2 * n
      = (q - 1) ^ 3 * (2 * q ^ 2 + q + 1) + d * (2 * (q - 1) * (2 * q ^ 2 - q + 1))
        + (2 * q - 1) * d ^ 2 := by
    rw [hd]
    ring
  have hq' : 0 ≤ q - 1 := by linarith
  have h₁ : 0 ≤ (q - 1) ^ 3 * (2 * q ^ 2 + q + 1) := by positivity
  have h₂ : 0 ≤ d * (2 * (q - 1) * (2 * q ^ 2 - q + 1)) :=
    mul_nonneg hd0 (mul_nonneg (by linarith) (by nlinarith))
  have h₃ : 0 ≤ (2 * q - 1) * d ^ 2 := mul_nonneg (by linarith) (sq_nonneg d)
  linarith

/-! ### Plants behind shared lines -/

variable {κ : Type*}

/-- Outputs within each plant's capacity `cap` that keep every line `l` within its limit `F l`, when
plant `j` puts `a l j` of its output on line `l`. -/
def Deliverable (a : κ → ι → ℝ) (F : κ → ℝ) (cap : ι → ℝ) : Set (ι → ℝ) :=
  {u | (∀ j, 0 ≤ u j ∧ u j ≤ cap j) ∧ ∀ l, ∑ j, a l j * u j ≤ F l}

variable {a : κ → ι → ℝ} {F : κ → ℝ} {cap : ι → ℝ}

theorem convex_deliverable : Convex ℝ (Deliverable a F cap) := by
  intro u hu v hv s t hs ht hst
  refine ⟨fun j => ?_, fun l => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h₁ := hu.1 j
    have h₂ := hv.1 j
    refine ⟨add_nonneg (mul_nonneg hs h₁.1) (mul_nonneg ht h₂.1), ?_⟩
    calc s * u j + t * v j ≤ s * cap j + t * cap j :=
          add_le_add (mul_le_mul_of_nonneg_left h₁.2 hs) (mul_le_mul_of_nonneg_left h₂.2 ht)
      _ = cap j := by rw [← add_mul, hst, one_mul]
  · calc ∑ j, a l j * (s • u + t • v) j = s * ∑ j, a l j * u j + t * ∑ j, a l j * v j := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
      _ ≤ s * F l + t * F l :=
          add_le_add (mul_le_mul_of_nonneg_left (hu.2 l) hs) (mul_le_mul_of_nonneg_left (hv.2 l) ht)
      _ = F l := by rw [← add_mul, hst, one_mul]

theorem isCompact_deliverable : IsCompact (Deliverable a F cap) := by
  have hbox : IsCompact (Set.univ.pi fun j => Set.Icc (0 : ℝ) (cap j)) :=
    isCompact_univ_pi fun j => isCompact_Icc
  have hcl : IsClosed {u : ι → ℝ | ∀ l, ∑ j, a l j * u j ≤ F l} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun l => isClosed_le
      (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j))
      continuous_const
  convert hbox.inter_right hcl using 1
  ext u
  change _ ↔ u ∈ Set.univ.pi _ ∧ ∀ l, ∑ j, a l j * u j ≤ F l
  rw [Set.mem_univ_pi]
  rfl

/-- Output can always be lowered when no plant relieves a line. -/
theorem deliverable_of_le (ha : ∀ l j, 0 ≤ a l j) (hu : u ∈ Deliverable a F cap) {y : ι → ℝ}
    (hy : ∀ j, 0 ≤ y j ∧ y j ≤ u j) : y ∈ Deliverable a F cap :=
  ⟨fun j => ⟨(hy j).1, (hy j).2.trans (hu.1 j).2⟩, fun l =>
    (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hy j).2 (ha l j)).trans (hu.2 l)⟩

/-- A plant that fits on every line alone can run at capacity with the others off. -/
theorem single_mem_deliverable [DecidableEq ι] (hcap : ∀ j, 0 < cap j)
    (halone : ∀ l j, a l j * cap j ≤ F l) (j : ι) :
    (Pi.single j (cap j) : ι → ℝ) ∈ Deliverable a F cap := by
  refine ⟨fun i => ?_, fun l => ?_⟩
  · rcases eq_or_ne i j with rfl | hij
    · simp [(hcap i).le]
    · simp [hij, (hcap i).le]
  · rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi])
      (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same]
    exact halone l j

/-- **Fair curtailment.** If each plant could run at full capacity with the others off, there is a
way to cut output that leaves every plant at least one `n`-th of its capacity and the total at least
`(2√(∑ cap / L) - 1) / n` of anything the lines can deliver. -/
theorem exists_fair_curtailment [Nonempty ι] (hcap : ∀ j, 0 < cap j) (hL : ∀ j, cap j ≤ L)
    (halone : ∀ l j, a l j * cap j ≤ F l) :
    ∃ z, IsProportionallyFair (Deliverable a F cap) z ∧
      (∀ j, cap j / Fintype.card ι ≤ z j) ∧
      ∀ u ∈ Deliverable a F cap,
        (2 * √((∑ j, cap j) / L) - 1) / Fintype.card ι * ∑ j, u j ≤ ∑ j, z j := by
  classical
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have h0 : ∀ u ∈ Deliverable a F cap, ∀ j, 0 ≤ u j := fun u hu j => (hu.1 j).1
  have hatt : ∀ j, ∃ u ∈ Deliverable a F cap, u j = cap j := fun j =>
    ⟨_, single_mem_deliverable hcap halone j, Pi.single_eq_same _ _⟩
  have hstart : (fun j => cap j / Fintype.card ι) ∈ Deliverable a F cap := by
    have hn1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
    refine ⟨fun j => ⟨(div_pos (hcap j) hn).le, div_le_self (hcap j).le hn1⟩, fun l => ?_⟩
    calc ∑ j, a l j * (cap j / Fintype.card ι) = (∑ j, a l j * cap j) / Fintype.card ι := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (∑ _j : ι, F l) / Fintype.card ι :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => halone l j) hn.le
      _ = F l := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp
  obtain ⟨z, hz⟩ := exists_isProportionallyFair isCompact_deliverable convex_deliverable h0
    ⟨_, hstart, fun j => div_pos (hcap j) hn⟩
  refine ⟨z, hz, fun j => ?_, fun u hu =>
    hz.total_ge h0 (fun u hu j => (hu.1 j).2) hatt hL
      ((hcap (Classical.arbitrary ι)).trans_le (hL _)) hu⟩
  rw [div_le_iff₀ hn, mul_comm]
  obtain ⟨v, hv, hvj⟩ := hatt j
  exact hvj ▸ hz.best_le h0 hv j

/-- Four equal plants: fair cutting keeps at least three quarters of the best total. -/
theorem four_equal_plants (hcard : Fintype.card ι = 4) {c : ℝ} (hc : 0 < c)
    (halone : ∀ l j, a l j * c ≤ F l) :
    ∃ z, IsProportionallyFair (Deliverable a F fun _ => c) z ∧ (∀ j, c / 4 ≤ z j) ∧
      ∀ u ∈ Deliverable a F fun _ => c, 3 / 4 * ∑ j, u j ≤ ∑ j, z j := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨z, hz, h₁, h₂⟩ := exists_fair_curtailment (L := c) (fun _ => hc) (fun _ => le_rfl) halone
  refine ⟨z, hz, fun j => by simpa [hcard] using h₁ j, fun u hu => ?_⟩
  have h₃ := h₂ u hu
  have hs : √((∑ _j : ι, c) / c) = 2 := by
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_div_assoc, div_self hc.ne',
      show ((4 : ℕ) : ℝ) * 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hs, hcard] at h₃
  norm_num at h₃
  exact h₃

/-! ### The guarantees cannot be improved -/

section Sharp

variable [DecidableEq ι] (A : Finset ι)

/-- One line per plant in `A`; each of these plants uses only its own line, and every other plant
uses all of them. -/
def segmentLoad (i : A) (j : ι) : ℝ :=
  if j = i ∨ j ∉ A then 1 else 0

/-- Plants of capacity one behind `#A` lines of capacity one in a row. -/
def Segments : Set (ι → ℝ) :=
  Deliverable (segmentLoad A) (fun _ => 1) fun _ => 1

theorem segment_sum (u : ι → ℝ) (i : A) :
    ∑ j, segmentLoad A i j * u j = u i + ∑ j ∈ Aᶜ, u j := by
  have hi : (i : ι) ∉ Aᶜ := by simp
  rw [← Finset.sum_insert hi]
  simp only [segmentLoad, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp

omit [Fintype ι] in
/-- In the line network every plant alone can run at full capacity. -/
theorem segment_alone (i : A) (j : ι) : segmentLoad A i j * 1 ≤ 1 := by
  unfold segmentLoad
  split_ifs <;> norm_num

/-- Running only the plants in `A` is feasible. -/
theorem indicator_mem_segments : (fun j => if j ∈ A then (1 : ℝ) else 0) ∈ Segments A := by
  refine ⟨fun j => ?_, fun i => ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · rw [segment_sum]
    have : ∑ j ∈ Aᶜ, (if j ∈ A then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [Finset.mem_compl.1 hj]
    simp [this]

variable {A}

theorem sum_ite_mem (x y : ℝ) :
    ∑ j, (if j ∈ A then x else y) = A.card * x + (Aᶜ).card * y := by
  rw [← Finset.sum_add_sum_compl A]
  congr 1
  · rw [Finset.sum_congr rfl (g := fun _ => x) fun j hj => by simp [hj], Finset.sum_const,
      nsmul_eq_mul]
  · rw [Finset.sum_congr rfl (g := fun _ => y) fun j hj => by simp [Finset.mem_compl.1 hj],
      Finset.sum_const, nsmul_eq_mul]

/-- **The proportional guarantee is attained.** With `k²` equal plants, `k` of them on a line of
their own and the others using all `k` lines, the fair plan keeps exactly the guaranteed share. -/
theorem proportional_sharp (hA : A.Nonempty) (hcard : Fintype.card ι = A.card ^ 2) :
    ∃ z, IsProportionallyFair (Segments A) z ∧ ∃ u ∈ Segments A, 0 < ∑ j, u j ∧
      ∑ j, z j = (2 * √((∑ _j : ι, (1 : ℝ)) / 1) - 1) / Fintype.card ι * ∑ j, u j := by
  obtain ⟨k, hk⟩ : ∃ k : ℝ, (A.card : ℝ) = k := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := hk ▸ Nat.one_le_cast.2 hA.card_pos
  have hk0 : 0 < k := by linarith
  have hn : (Fintype.card ι : ℝ) = k ^ 2 := by rw [hcard, Nat.cast_pow, hk]
  have hc : ((Aᶜ).card : ℝ) = k ^ 2 - k := by
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ A), hn, hk]
  refine ⟨fun j => if j ∈ A then 1 / k else 1 / k ^ 2, ⟨⟨fun j => ?_, fun i => ?_⟩, fun j => ?_,
    fun u hu => ?_⟩, _, indicator_mem_segments A, ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact ⟨by positivity, (div_le_one hk0).2 hk1⟩
    · exact ⟨by positivity, (div_le_one (by positivity)).2 (one_le_pow₀ hk1)⟩
  · rw [segment_sum, Finset.sum_congr rfl (g := fun _ => 1 / k ^ 2)
      fun j hj => by simp [Finset.mem_compl.1 hj], Finset.sum_const, nsmul_eq_mul, hc]
    simp only [Finset.coe_mem, ite_true]
    apply le_of_eq
    field_simp
    ring
  · dsimp only
    split_ifs <;> positivity
  · obtain ⟨T, hT⟩ : ∃ T, ∑ j ∈ Aᶜ, u j = T := ⟨_, rfl⟩
    have hline : ∀ i ∈ A, u i ≤ 1 - T := fun i hi => by
      have := hu.2 ⟨i, hi⟩
      rw [segment_sum, hT] at this
      linarith
    have hAsum : ∑ i ∈ A, u i ≤ k * (1 - T) := by
      have := Finset.sum_le_sum hline
      rwa [Finset.sum_const, nsmul_eq_mul, hk] at this
    have h₁ : ∑ j ∈ A, u j / (if j ∈ A then 1 / k else 1 / k ^ 2) = k * ∑ j ∈ A, u j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [hj, ite_true]
      field_simp
    have h₂ : ∑ j ∈ Aᶜ, u j / (if j ∈ A then 1 / k else 1 / k ^ 2) = k ^ 2 * T := by
      rw [← hT, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_compl.1 hj, ite_false]
      field_simp
    rw [← Finset.sum_add_sum_compl A, h₁, h₂, hn]
    calc k * ∑ j ∈ A, u j + k ^ 2 * T ≤ k * (k * (1 - T)) + k ^ 2 * T := by
          have := mul_le_mul_of_nonneg_left hAsum hk0.le
          linarith
      _ = k ^ 2 := by ring
  · rw [sum_ite_mem, hk]
    linarith
  · have hs : √((∑ _j : ι, (1 : ℝ)) / 1) = k := by
      rw [div_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hn,
        Real.sqrt_sq hk0.le]
    rw [hs, sum_ite_mem, sum_ite_mem, hk, hc, hn]
    field_simp
    ring

/-- **The guarantee for equal percentages is attained.** With `2k - 1` equal plants, `k` of them
on a line of their own, the largest common share is `1 / k` and keeps exactly the guaranteed
total. -/
theorem equal_sharp (hA : A.Nonempty) (hcard : Fintype.card ι + 1 = 2 * A.card) :
    IsEqualShare (Segments A) (fun _ => 1) (1 / A.card) ∧ ∃ u ∈ Segments A, 0 < ∑ j, u j ∧
      ∑ _j : ι, 1 / (A.card : ℝ) * 1
        = 4 * ((∑ _j : ι, (1 : ℝ)) / 1) / (Fintype.card ι + 1) ^ 2 * ∑ j, u j := by
  obtain ⟨k, hk⟩ : ∃ k : ℝ, (A.card : ℝ) = k := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := hk ▸ Nat.one_le_cast.2 hA.card_pos
  have hk0 : 0 < k := by linarith
  have hn : (Fintype.card ι : ℝ) = 2 * k - 1 := by
    have : (Fintype.card ι : ℝ) + 1 = 2 * A.card := by exact_mod_cast hcard
    rw [hk] at this
    linarith
  have hc : ((Aᶜ).card : ℝ) = k - 1 := by
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ A), hn, hk]
    ring
  rw [hk]
  refine ⟨⟨⟨fun j => ?_, fun i => ?_⟩, fun t ht => ?_⟩, _, indicator_mem_segments A, ?_, ?_⟩
  · beta_reduce
    rw [mul_one]
    exact ⟨by positivity, (div_le_one hk0).2 hk1⟩
  · rw [segment_sum, Finset.sum_const, nsmul_eq_mul, hc]
    apply le_of_eq
    field_simp
    ring
  · obtain ⟨i, hi⟩ := hA
    have h := ht.2 ⟨i, hi⟩
    rw [segment_sum, Finset.sum_const, nsmul_eq_mul, hc] at h
    rw [le_div_iff₀ hk0]
    linarith
  · rw [sum_ite_mem, hk]
    linarith
  · rw [sum_ite_mem, Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      nsmul_eq_mul, hk, hn]
    field_simp
    ring

end Sharp

/-- **Convexity is needed.** With two plants that can only be switched between three settings, the
plan with the largest product can keep less than any given share `c` of the best total. -/
theorem no_guarantee_without_convexity {c : ℝ} (hc : 0 < c) :
    ∃ U : Set (Fin 2 → ℝ), U.Finite ∧ (∀ u ∈ U, ∀ j, 0 ≤ u j ∧ u j ≤ 1) ∧
      (∀ j, ∃ u ∈ U, u j = 1) ∧ ∃ z ∈ U, (∀ j, 0 < z j) ∧
        IsMaxOn (fun u : Fin 2 → ℝ => ∏ j, u j) U z ∧ ∃ u ∈ U, ∑ j, z j < c * ∑ j, u j := by
  obtain ⟨e, he0, he1, hec⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ 2 * e < c :=
    ⟨min 1 (c / 3), lt_min one_pos (by positivity), min_le_left _ _, by
      have := min_le_right 1 (c / 3)
      linarith⟩
  refine ⟨{![1, 0], ![0, 1], ![e, e]}, by simp, ?_, ?_, ![e, e], by simp, ?_, ?_, ![1, 0],
    by simp, ?_⟩
  · rintro u (rfl | rfl | rfl) j <;> fin_cases j <;> simp [he0.le, he1]
  · intro j
    fin_cases j
    · exact ⟨![1, 0], by simp, by simp⟩
    · exact ⟨![0, 1], by simp, by simp⟩
  · intro j
    fin_cases j <;> simpa using he0
  · rintro u (rfl | rfl | rfl) <;> simp [Fin.prod_univ_two, he0.le, mul_nonneg]
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith

end

end EnergyLib.FairShares
