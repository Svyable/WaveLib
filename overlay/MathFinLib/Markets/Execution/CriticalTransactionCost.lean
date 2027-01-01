/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathFinLib.Markets.Execution.PropagatorNoManipulation
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

namespace MathFinLib.Propagator

open Finset Matrix Filter Topology

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} {G : ℝ → ℝ} {p r D θ c : ℝ}

/-! ### Kernels at repeated dates -/

private theorem sum_fiber_mul {κ : Type*} [Fintype κ] (f : κ → Fin n) (x : κ → ℝ) (H : Fin n → ℝ) :
    ∑ a, (∑ i, if f i = a then x i else 0) * H a = ∑ i, x i * H (f i) := by
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ by rw [sum_ite_eq]; simp

/-- Without price manipulation the quadratic form of the kernel is nonnegative also when dates
repeat. -/
theorem NoPriceManipulation.sum_mul_nonneg {κ : Type*} [Fintype κ] (h : NoPriceManipulation G)
    (t x : κ → ℝ) : 0 ≤ ∑ i, ∑ j, x i * x j * G |t i - t j| := by
  classical
  let s := univ.image t
  let e : s ≃ Fin s.card := s.equivFin
  let u : Fin s.card → ℝ := fun k ↦ (e.symm k : ℝ)
  have hu : Function.Injective u := Subtype.val_injective.comp e.symm.injective
  let f : κ → Fin s.card := fun i ↦ e ⟨t i, mem_image_of_mem t (mem_univ i)⟩
  have hf (i : κ) : u (f i) = t i := by simp [u, f]
  let y : Fin s.card → ℝ := fun a ↦ ∑ i, if f i = a then x i else 0
  have key := h _ u hu y
  rw [impactCost_eq_half_quadForm G hu, quadForm_propagatorMatrix] at key
  have hsum : ∑ a, ∑ b, y a * y b * G |u a - u b| = ∑ i, ∑ j, x i * x j * G |t i - t j| := by
    calc ∑ a, ∑ b, y a * y b * G |u a - u b|
        = ∑ a, y a * ∑ b, y b * G |u a - u b| := by
          simp only [mul_sum, mul_assoc]
      _ = ∑ i, x i * ∑ b, y b * G |u (f i) - u b| :=
          sum_fiber_mul f x fun a ↦ ∑ b, y b * G |u a - u b|
      _ = ∑ i, x i * ∑ j, x j * G |u (f i) - u (f j)| :=
          sum_congr rfl fun i _ ↦ by rw [sum_fiber_mul f x fun b ↦ G |u (f i) - u b|]
      _ = ∑ i, ∑ j, x i * x j * G |t i - t j| := by
          simp only [hf, mul_sum, mul_assoc]
  rw [hsum] at key
  linarith

/-! ### The response matrix -/

/-- The matrix with diagonal `D` and entries `G |tᵢ - tⱼ|` weighted by `p` for the earlier dates
`j < i` and by `r` for the later ones. -/
noncomputable def responseMatrix (G : ℝ → ℝ) (p r D : ℝ) (t : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if j = i then D else (if j < i then p else r) * G |t i - t j|

theorem responseMatrix_mulVec_apply (t x : ι → ℝ) (i : ι) :
    (responseMatrix G p r D t *ᵥ x) i =
      ∑ j, (if j = i then D else (if j < i then p else r) * G |t i - t j|) * x j := rfl

/-- The quadratic form of the response matrix sees only the mean weight `(p + r) / 2`. -/
theorem sum_mul_responseMatrix_mulVec (t x : ι → ℝ) :
    ∑ i, x i * (responseMatrix G p r D t *ᵥ x) i =
      (p + r) / 2 * ∑ i, ∑ j, x i * x j * G |t i - t j| +
        (D - (p + r) / 2 * G 0) * ∑ i, x i ^ 2 := by
  let f : ι → ι → ℝ := fun i j ↦
    x i * ((if j = i then D else (if j < i then p else r) * G |t i - t j|) * x j)
  have h1 : ∑ i, x i * (responseMatrix G p r D t *ᵥ x) i = ∑ i, ∑ j, f i j := by
    simp only [responseMatrix_mulVec_apply, mul_sum, f]
  have h2 : ∑ i, ∑ j, f i j = ∑ i, ∑ j, f j i := sum_comm
  have h3 (i j : ι) : f i j + f j i = (p + r) * (x i * x j * G |t i - t j|) +
      if j = i then (2 * D - (p + r) * G 0) * x i ^ 2 else 0 := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [f, if_neg h.ne, if_neg h.ne', if_pos h, if_neg h.not_gt, abs_sub_comm (t j)]
      ring
    · simp only [f, if_true, sub_self, abs_zero]
      ring
    · simp only [f, if_neg h.ne, if_neg h.ne', if_pos h, if_neg h.not_gt, abs_sub_comm (t j)]
      ring
  have h4 : ∑ i, ∑ j, f i j + ∑ i, ∑ j, f j i =
      (p + r) * ∑ i, ∑ j, x i * x j * G |t i - t j| +
        (2 * D - (p + r) * G 0) * ∑ i, x i ^ 2 := by
    simp only [← sum_add_distrib, h3]
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, mul_sum]
  rw [h1]
  linarith

private theorem isUnit_det_of_pos {M : Matrix ι ι ℝ}
    (h : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, x i * (M *ᵥ x) i) : IsUnit M.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨x, hx, hMx⟩ := exists_mulVec_eq_zero_iff.2 h0
  have := h x hx
  simp [hMx] at this

private theorem sum_sq_pos {x : ι → ℝ} (hx : x ≠ 0) : 0 < ∑ i, x i ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  exact sum_pos' (fun j _ ↦ sq_nonneg _) ⟨i, mem_univ i, by positivity [show x i ≠ 0 from hi]⟩

theorem sum_mul_responseMatrix_mulVec_pos (h : NoPriceManipulation G) (hpr : 0 ≤ p + r)
    (hD : (p + r) / 2 * G 0 < D) (t : ι → ℝ) {x : ι → ℝ} (hx : x ≠ 0) :
    0 < ∑ i, x i * (responseMatrix G p r D t *ᵥ x) i := by
  rw [sum_mul_responseMatrix_mulVec]
  have h1 := h.sum_mul_nonneg t x
  have h2 := sum_sq_pos hx
  have h3 : 0 < (D - (p + r) / 2 * G 0) * ∑ i, x i ^ 2 := mul_pos (sub_pos.2 hD) h2
  have h4 : 0 ≤ (p + r) / 2 * ∑ i, ∑ j, x i * x j * G |t i - t j| :=
    mul_nonneg (by linarith) h1
  linarith

theorem isUnit_det_responseMatrix (h : NoPriceManipulation G) (hpr : 0 ≤ p + r)
    (hD : (p + r) / 2 * G 0 < D) (t : ι → ℝ) : IsUnit (responseMatrix G p r D t).det :=
  isUnit_det_of_pos fun _ hx ↦ sum_mul_responseMatrix_mulVec_pos h hpr hD t hx

private theorem mulVec_inv_one {M : Matrix ι ι ℝ} (hM : IsUnit M.det) :
    M *ᵥ (M⁻¹ *ᵥ 1) = (1 : ι → ℝ) := by
  rw [mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec]

private theorem inv_mulVec_one_eq {M : Matrix ι ι ℝ} (hM : IsUnit M.det) {x : ι → ℝ}
    (hx : M *ᵥ x = 1) : M⁻¹ *ᵥ (1 : ι → ℝ) = x := by
  rw [← hx, mulVec_mulVec, nonsing_inv_mul _ hM, one_mulVec]

private theorem continuousAt_inv_mulVec_one {M : Matrix ι ι ℝ} (hM : IsUnit M.det) (i : ι) :
    ContinuousAt (fun A : Matrix ι ι ℝ ↦ (A⁻¹ *ᵥ (1 : ι → ℝ)) i) M := by
  have h : (fun A : Matrix ι ι ℝ ↦ (A⁻¹ *ᵥ (1 : ι → ℝ)) i) =
      fun A ↦ (A.det)⁻¹ * (A.adjugate *ᵥ (1 : ι → ℝ)) i := by
    funext A
    rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [h]
  have h1 : Continuous fun A : Matrix ι ι ℝ ↦ A.det := continuous_id.matrix_det
  have h2 : Continuous fun A : Matrix ι ι ℝ ↦ (A.adjugate *ᵥ (1 : ι → ℝ)) i :=
    (continuous_apply i).comp (continuous_id.matrix_adjugate.matrix_mulVec continuous_const)
  exact (h1.continuousAt.inv₀ hM.ne_zero).mul h2.continuousAt

/-! ### Grids with a negative entry -/

/-- On some finite grid of dates the solution of `M x = 1`, for the response matrix `M`, has a
negative entry. -/
def HasNegativeTrade (G : ℝ → ℝ) (p r D : ℝ) : Prop :=
  ∃ (n : ℕ) (t : Fin n → ℝ), StrictMono t ∧ (∀ i, 0 ≤ t i) ∧
    ∃ x : Fin n → ℝ, responseMatrix G p r D t *ᵥ x = 1 ∧ ∃ i, x i < 0

private theorem hasNegativeTrade_of_index {t x : ι → ℝ} (ht : StrictMono t) (h0 : ∀ i, 0 ≤ t i)
    (hx : responseMatrix G p r D t *ᵥ x = 1) {i : ι} (hi : x i < 0) :
    HasNegativeTrade G p r D := by
  let e := Fintype.orderIsoFinOfCardEq ι rfl
  refine ⟨_, t ∘ e, ht.comp e.strictMono, fun k ↦ h0 _, x ∘ e, ?_, e.symm i, by simpa using hi⟩
  ext k
  have h := congrFun hx (e k)
  rw [responseMatrix_mulVec_apply] at h ⊢
  rw [Pi.one_apply] at h ⊢
  rw [← h, ← e.toEquiv.sum_comp]
  refine sum_congr rfl fun l _ ↦ ?_
  simp [e.injective.eq_iff]

/-- Trades inside a cluster of `m` simultaneous dates add up like one date whose diagonal entry is
`(p - r qᵐ) / (1 - qᵐ) · a`. -/
private theorem sum_cluster (a : ℝ) {q : ℝ} (hq : D * (1 - q) = (p - r * q) * a) {m k : ℕ}
    (hk : k < m) :
    (1 - q) * ∑ l ∈ range m, (if l = k then D else (if l < k then p else r) * a) * q ^ l =
      (p - r * q ^ m) * a := by
  let H : ℕ → ℝ := fun l ↦ if l ≤ k then -(p * a * q ^ l) else -(r * a * q ^ l)
  have hH (l : ℕ) : (1 - q) * ((if l = k then D else (if l < k then p else r) * a) * q ^ l) =
      H (l + 1) - H l := by
    rcases lt_trichotomy l k with h | rfl | h
    · simp only [H, if_neg h.ne, if_pos h, if_pos h.le, if_pos (Nat.succ_le_of_lt h)]
      ring
    · simp only [H, if_true, le_refl, if_neg (Nat.not_succ_le_self _)]
      linear_combination q ^ l * hq
    · simp only [H, if_neg h.ne', if_neg h.not_gt, if_neg (not_le.2 h),
        if_neg (not_le.2 (h.trans (Nat.lt_succ_self _)))]
      ring
  rw [mul_sum, sum_congr rfl fun l _ ↦ hH l, sum_range_sub]
  simp only [H, if_neg (not_le.2 hk), Nat.zero_le, if_true, pow_zero]
  ring

/-- **Clustering dates lowers the diagonal.** A solution on a grid `s` with the diagonal
`D' = (p - r qᵐ) / (1 - qᵐ) · G 0`, split geometrically over `m` simultaneous dates at each point,
solves the equations with the diagonal `D`. -/
theorem responseMatrix_cluster_mulVec {N m : ℕ} (s : Fin N → ℝ) {q D' : ℝ}
    (hq : D * (1 - q) = (p - r * q) * G 0) (hq1 : 1 - q ≠ 0) (hqm : 1 - q ^ m ≠ 0)
    (hD' : D' * (1 - q ^ m) = (p - r * q ^ m) * G 0) {y : Fin N → ℝ}
    (hy : responseMatrix G p r D' s *ᵥ y = 1) :
    responseMatrix G p r D (fun z : Fin N ×ₗ Fin m ↦ s (ofLex z).1) *ᵥ
      (fun z ↦ y (ofLex z).1 * (q ^ ((ofLex z).2 : ℕ) * ((1 - q) / (1 - q ^ m)))) = 1 := by
  funext z
  obtain ⟨⟨i, k⟩, rfl⟩ := toLex.surjective z
  have row := congrFun hy i
  rw [responseMatrix_mulVec_apply] at row ⊢
  rw [Pi.one_apply] at row ⊢
  rw [← row, ← toLex.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ ↦ ?_
  rcases eq_or_ne j i with rfl | hji
  · have hS := sum_cluster (G 0) hq k.isLt
    rw [← Fin.sum_univ_eq_sum_range
      (fun l ↦ (if l = (k : ℕ) then D else (if l < (k : ℕ) then p else r) * G 0) * q ^ l)] at hS
    have hterm (l : Fin m) :
        (if toLex (j, l) = toLex (j, k) then D else
          (if toLex (j, l) < toLex (j, k) then p else r) *
            G |s (ofLex (toLex (j, k))).1 - s (ofLex (toLex (j, l))).1|) *
          (y (ofLex (toLex (j, l))).1 *
            (q ^ ((ofLex (toLex (j, l))).2 : ℕ) * ((1 - q) / (1 - q ^ m)))) =
        y j * ((1 - q) / (1 - q ^ m)) *
          ((if (l : ℕ) = (k : ℕ) then D else (if (l : ℕ) < (k : ℕ) then p else r) * G 0) *
            q ^ (l : ℕ)) := by
      have h1 : toLex (j, l) = toLex (j, k) ↔ (l : ℕ) = k := by
        simp [Fin.ext_iff]
      have h2 : toLex (j, l) < toLex (j, k) ↔ (l : ℕ) < k := by
        simp [Prod.Lex.toLex_lt_toLex]
      simp only [h1, h2, ofLex_toLex, sub_self, abs_zero]
      ring
    simp only [hterm, ← mul_sum, if_true]
    have hS' : (1 - q) / (1 - q ^ m) *
        ∑ l : Fin m, (if (l : ℕ) = (k : ℕ) then D else
          (if (l : ℕ) < (k : ℕ) then p else r) * G 0) * q ^ (l : ℕ) = D' := by
      rw [div_mul_eq_mul_div, hS, div_eq_iff hqm, hD']
    rw [mul_assoc, hS', mul_comm]
  · have hterm (l : Fin m) :
        (if toLex (j, l) = toLex (i, k) then D else
          (if toLex (j, l) < toLex (i, k) then p else r) *
            G |s (ofLex (toLex (i, k))).1 - s (ofLex (toLex (j, l))).1|) *
          (y (ofLex (toLex (j, l))).1 *
            (q ^ ((ofLex (toLex (j, l))).2 : ℕ) * ((1 - q) / (1 - q ^ m)))) =
        (if j < i then p else r) * G |s i - s j| * y j * ((1 - q) / (1 - q ^ m)) *
          q ^ (l : ℕ) := by
      have h1 : toLex (j, l) ≠ toLex (i, k) := by
        simp [hji]
      have h2 : toLex (j, l) < toLex (i, k) ↔ j < i := by
        simp [Prod.Lex.toLex_lt_toLex, hji]
      simp only [h1, h2, ofLex_toLex, if_false]
      ring
    have hgeom := mul_neg_geom_sum q m
    rw [← Fin.sum_univ_eq_sum_range (fun l ↦ q ^ l)] at hgeom
    have hS' : (1 - q) / (1 - q ^ m) * ∑ l : Fin m, q ^ (l : ℕ) = 1 := by
      rw [div_mul_eq_mul_div, hgeom, div_self hqm]
    simp only [hterm, ← mul_sum, if_neg hji]
    rw [mul_assoc, hS', mul_one]

private theorem continuous_responseMatrix_times (hG : Continuous fun u ↦ G |u|) {τ : ℝ → ι → ℝ}
    (hτ : ∀ i, Continuous fun ε ↦ τ ε i) :
    Continuous fun ε ↦ responseMatrix G p r D (τ ε) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [responseMatrix, of_apply]
  split_ifs
  · exact continuous_const
  · exact continuous_const.mul (hG.comp ((hτ i).sub (hτ j)))
  · exact continuous_const.mul (hG.comp ((hτ i).sub (hτ j)))

private theorem continuous_responseMatrix_diag (t : ι → ℝ) :
    Continuous fun D ↦ responseMatrix G p r D t := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [responseMatrix, of_apply]
  split_ifs
  exacts [continuous_id, continuous_const, continuous_const]

private theorem continuous_comp_abs (hG : ContinuousOn G (Set.Ici 0)) :
    Continuous fun u ↦ G |u| :=
  hG.comp_continuous continuous_abs fun u ↦ abs_nonneg u

/-- **The critical diagonal decides.** A negative entry on any grid at the diagonal `p G 0` gives
one, on a finer grid, at every larger diagonal. -/
theorem HasNegativeTrade.of_le (H : HasNegativeTrade G p r (p * G 0)) (h : NoPriceManipulation G)
    (hG : ContinuousOn G (Set.Ici 0)) (ha : 0 < G 0) (hr : 0 ≤ r) (hrp : r < p)
    (hD : p * G 0 ≤ D) : HasNegativeTrade G p r D := by
  rcases hD.eq_or_lt with rfl | hD
  · exact H
  obtain ⟨N, s, hs, hs0, x, hx, i₀, hi₀⟩ := H
  have hra : r * G 0 < p * G 0 := mul_lt_mul_of_pos_right hrp ha
  have hden : 0 < D - r * G 0 := by linarith
  have hhalf : (p + r) / 2 * G 0 < p * G 0 := by nlinarith
  have hpr : 0 ≤ p + r := by linarith
  obtain ⟨q, hq⟩ : ∃ q, q = (D - p * G 0) / (D - r * G 0) := ⟨_, rfl⟩
  have hq0 : 0 < q := hq ▸ div_pos (by linarith) hden
  have hq1 : q < 1 := by rw [hq, div_lt_one hden]; linarith
  have hqD : D * (1 - q) = (p - r * q) * G 0 := by
    have : q * (D - r * G 0) = D - p * G 0 := by rw [hq, div_mul_cancel₀ _ hden.ne']
    linear_combination -this
  let d : ℕ → ℝ := fun m ↦ (p - r * q ^ m) * G 0 / (1 - q ^ m)
  have hd : Tendsto d atTop (𝓝 (p * G 0)) := by
    have hqm := tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
    have h1 : Tendsto (fun m ↦ (p - r * q ^ m) * G 0) atTop (𝓝 ((p - r * 0) * G 0)) :=
      ((hqm.const_mul r).const_sub p).mul_const _
    have h2 : Tendsto (fun m ↦ 1 - q ^ m) atTop (𝓝 (1 - 0)) := hqm.const_sub 1
    simpa using h1.div h2 (by norm_num)
  have hdet₀ := isUnit_det_responseMatrix h hpr hhalf s
  have hcont : ContinuousAt (fun D ↦ ((responseMatrix G p r D s)⁻¹ *ᵥ (1 : Fin N → ℝ)) i₀)
      (p * G 0) :=
    (continuousAt_inv_mulVec_one hdet₀ i₀).comp (continuous_responseMatrix_diag s).continuousAt
  have hneg : ∀ᶠ m in atTop,
      ((responseMatrix G p r (d m) s)⁻¹ *ᵥ (1 : Fin N → ℝ)) i₀ < 0 :=
    (hcont.tendsto.comp hd).eventually_lt_const (by rw [inv_mulVec_one_eq hdet₀ hx]; exact hi₀)
  obtain ⟨m, hm, hm1⟩ := (hneg.and (eventually_ge_atTop 1)).exists
  have hqm : 0 < 1 - q ^ m := sub_pos.2 (pow_lt_one₀ hq0.le hq1 (by omega))
  have hdm : d m * (1 - q ^ m) = (p - r * q ^ m) * G 0 := div_mul_cancel₀ _ hqm.ne'
  have hdge : p * G 0 ≤ d m := by
    rw [le_div_iff₀ hqm]
    nlinarith [mul_pos (sub_pos.2 hra) (pow_pos hq0 m)]
  have hy := mulVec_inv_one (isUnit_det_responseMatrix h hpr (hhalf.trans_le hdge) s)
  have hX := responseMatrix_cluster_mulVec s hqD (sub_pos.2 hq1).ne' hqm.ne' hdm hy
  have hdetB := isUnit_det_responseMatrix h hpr (hhalf.trans hD)
    (fun z : Fin N ×ₗ Fin m ↦ s (ofLex z).1)
  let τ : ℝ → Fin N ×ₗ Fin m → ℝ := fun ε z ↦ s (ofLex z).1 + ε * ((ofLex z).2 : ℕ)
  have hτc (z : Fin N ×ₗ Fin m) : Continuous fun ε ↦ τ ε z :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hτ0 : τ 0 = fun z ↦ s (ofLex z).1 := by funext z; simp [τ]
  let z₀ : Fin N ×ₗ Fin m := toLex (i₀, ⟨0, hm1⟩)
  have hgc : ContinuousAt
      (fun ε ↦ ((responseMatrix G p r D (τ ε))⁻¹ *ᵥ (1 : Fin N ×ₗ Fin m → ℝ)) z₀) 0 := by
    refine ContinuousAt.comp (f := fun ε ↦ responseMatrix G p r D (τ ε))
      (continuousAt_inv_mulVec_one ?_ z₀)
      (continuous_responseMatrix_times (continuous_comp_abs hG) hτc).continuousAt
    rw [hτ0]
    exact hdetB
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ((responseMatrix G p r D (τ ε))⁻¹ *ᵥ (1 : Fin N ×ₗ Fin m → ℝ)) z₀ < 0 := by
    refine (hgc.tendsto.eventually_lt_const ?_).filter_mono nhdsWithin_le_nhds
    rw [hτ0, inv_mulVec_one_eq hdetB hX]
    simp only [z₀, ofLex_toLex, pow_zero, one_mul]
    exact mul_neg_of_neg_of_pos hm (div_pos (sub_pos.2 hq1) hqm)
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), StrictMono (τ ε) := by
    have hpair (z z' : Fin N ×ₗ Fin m) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), z < z' → τ ε z < τ ε z' := by
      by_cases hz : z < z'
      swap
      · exact Eventually.of_forall fun ε hz' ↦ absurd hz' hz
      rcases Prod.Lex.lt_iff.1 hz with h3 | ⟨h3, h4⟩
      · have h5 : τ 0 z < τ 0 z' := by rw [hτ0]; exact hs h3
        exact (((hτc z).continuousAt.eventually_lt (hτc z').continuousAt h5).filter_mono
          nhdsWithin_le_nhds).mono fun ε hε _ ↦ hε
      · filter_upwards [self_mem_nhdsWithin] with ε hε _
        have h5 : (((ofLex z).2 : ℕ) : ℝ) < ((ofLex z').2 : ℕ) := by exact_mod_cast h4
        have h6 := mul_lt_mul_of_pos_left h5 (show (0 : ℝ) < ε from hε)
        simp only [τ, h3]
        linarith
    filter_upwards [eventually_all.2 fun z ↦ eventually_all.2 (hpair z)] with ε hε z z' hz
    exact hε z z' hz
  obtain ⟨ε, ⟨h1, h2⟩, h3⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  exact hasNegativeTrade_of_index h2
    (fun z ↦ add_nonneg (hs0 _) (mul_nonneg (le_of_lt h3) (Nat.cast_nonneg _)))
    (mulVec_inv_one (isUnit_det_responseMatrix h hpr (hhalf.trans hD) (τ ε))) h1

/-- Below the critical diagonal two dates close together suffice. -/
theorem hasNegativeTrade_of_lt (hG : ContinuousOn G (Set.Ici 0)) (ha : 0 < G 0) (hr : 0 ≤ r)
    (hrp : r < p) (hD₀ : (p + r) / 2 * G 0 ≤ D) (hD : D < p * G 0) :
    HasNegativeTrade G p r D := by
  have hc := continuous_comp_abs hG
  have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), D < p * G |ε| :=
    (hc.const_mul p).continuousAt.eventually_const_lt (by simpa using hD)
  have h2 : ∀ᶠ ε in 𝓝 (0 : ℝ), p * r * G |ε| ^ 2 < D ^ 2 := by
    refine ((hc.pow 2).const_mul (p * r)).continuousAt.eventually_lt_const ?_
    have h3 : ((p + r) / 2 * G 0) ^ 2 ≤ D ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) ha.le) hD₀ 2
    have h4 : 0 < ((p - r) / 2 * G 0) ^ 2 := pow_pos (mul_pos (by linarith) ha) 2
    simp only [abs_zero]
    nlinarith
  obtain ⟨ε, ⟨h1, h2⟩, hε⟩ :=
    (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have hε : 0 < ε := hε
  have hK : 0 < D ^ 2 - p * r * G |ε| ^ 2 := by linarith
  refine ⟨2, ![0, ε], ?_, ?_, ![(D - r * G |ε|) / (D ^ 2 - p * r * G |ε| ^ 2),
    (D - p * G |ε|) / (D ^ 2 - p * r * G |ε| ^ 2)], ?_, 1, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> simp [hε.le]
  · ext i
    rw [responseMatrix_mulVec_apply, Fin.sum_univ_two]
    fin_cases i
    · simp
      field_simp
      ring
    · simp
      field_simp
      ring
  · exact div_neg_of_neg_of_pos (by linarith) hK

/-- **Three dates at the critical diagonal.** If the kernel falls slowly over a first short time
`u` and, after a time `w`, much faster over another `u`, the grid `0, u, u + w` has a negative
entry. -/
theorem hasNegativeTrade_three_dates (h : NoPriceManipulation G) (hG₀ : ∀ s, 0 ≤ s → 0 ≤ G s)
    (ha : 0 < G 0) (hr : 0 ≤ r) (hrp : r < p) {u w : ℝ} (hu : 0 < u) (hw : 0 < w)
    (huG : G u ≤ G 0) (hwG : G (u + w) ≤ G w)
    (hlt : p * G 0 * (G 0 - G u) < r * (G w - G (u + w)) * (G u - G w)) :
    HasNegativeTrade G p r (p * G 0) := by
  have hra : r * G 0 < p * G 0 := mul_lt_mul_of_pos_right hrp ha
  have hp : 0 < p := hr.trans_lt hrp
  have hx := mulVec_inv_one (isUnit_det_responseMatrix h (by linarith : 0 ≤ p + r)
    (by nlinarith : (p + r) / 2 * G 0 < p * G 0) ![0, u, u + w])
  set x := (responseMatrix G p r (p * G 0) ![0, u, u + w])⁻¹ *ᵥ (1 : Fin 3 → ℝ)
  have ht : StrictMono ![0, u, u + w] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> linarith
  have ht0 : ∀ i, 0 ≤ ![0, u, u + w] i := by
    intro i
    fin_cases i <;> simp <;> linarith
  by_contra hno
  have hx0 (i : Fin 3) : 0 ≤ x i := by
    by_contra hi
    exact hno ⟨3, _, ht, ht0, x, hx, i, not_le.1 hi⟩
  have hau : |u + w| = u + w := abs_of_pos (by linarith)
  have e0 := congrFun hx 0
  have e1 := congrFun hx 1
  have e2 := congrFun hx 2
  rw [responseMatrix_mulVec_apply, Fin.sum_univ_three] at e0 e1 e2
  simp [abs_of_pos hu, abs_of_pos hw, hau] at e0 e1 e2
  sorry

end MathFinLib.Propagator
