/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: 0BSD
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # The best possible error of a measurement, and why a weighted sum attains it

An unknown `x` lies in a convex set `K`, which holds everything known beforehand. Linear readings
`N x` arrive with an error `e` from a convex set `B`, and a linear quantity `ℓ x` is wanted. A
procedure is any function of the readings.

* `exists_recovers_iff_pairs`: some procedure is right within `C` if and only if two states that
  can give the same readings never differ by more than `2 * C` in `ℓ`.
* `exists_recovers_iff_affine`: some procedure is right within `C` if and only if a weighted sum of
  the readings plus a constant is. Cleverer procedures never give a better guarantee. Nothing is
  assumed about dimensions, closedness or boundedness, and `C` itself is attained.
* `isLeast_error`: the best worst-case error is half the largest such difference.
* `exists_few_readings`: when each of finitely many readings has its own error bound, a weighted sum
  of linearly independent readings is enough. So at most `dim E` readings ever matter, whatever the
  convex prior knowledge is (`exists_few_readings_card`), and `dim E` can be needed
  (`no_bound_without_reading`).
* `recovers_weighted_iff`: the inequality that checks a given weighted sum.
* `convexity_needed`: on a set of three states a procedure is exact while every weighted sum is off
  by at least `1 / 2`.

The theorem for exact readings and symmetric `K` is due to S. A. Smolyak (1965) and is in
N. S. Bakhvalov, *On the optimality of linear methods for operator approximation in convex classes
of functions*, USSR Comput. Math. Math. Phys. 11 (1971). Readings with errors are in C. A. Micchelli
and T. J. Rivlin, *A survey of optimal recovery* (1977), and convex sets without symmetry in
A. G. Sukharev, *On the existence of optimal affine methods for approximating linear functionals*,
J. Complexity 2 (1986). See also D. L. Donoho, *Statistical estimation and optimal recovery*,
Ann. Statist. 22 (1994). The reduction to independent readings is Carathéodory's argument. -/

@[expose] public section

namespace WaveLib.Recovery

open Finset Module
open scoped Pointwise

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-! ## Separating the target from the readings -/

theorem exists_pos_smul_of_mem_span {Δ : Set E} (hc : Convex ℝ Δ) (h0 : (0 : E) ∈ Δ)
    (hn : ∀ d ∈ Δ, -d ∈ Δ) {w : E} (hw : w ∈ Submodule.span ℝ Δ) :
    ∃ r : ℝ, 0 < r ∧ ∃ d ∈ Δ, w = r • d := by
  induction hw using Submodule.span_induction with
  | mem d hd => exact ⟨1, one_pos, d, hd, (one_smul ℝ d).symm⟩
  | zero => exact ⟨1, one_pos, 0, h0, (smul_zero _).symm⟩
  | add v w _ _ hv hw =>
    obtain ⟨r, hr, d, hd, rfl⟩ := hv
    obtain ⟨s, hs, e, he, rfl⟩ := hw
    have hrs : 0 < r + s := add_pos hr hs
    refine ⟨r + s, hrs, (r / (r + s)) • d + (s / (r + s)) • e,
      hc hd he (div_pos hr hrs).le (div_pos hs hrs).le (by field_simp), ?_⟩
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hrs.ne', mul_div_cancel₀ _ hrs.ne']
  | smul c v _ hv =>
    obtain ⟨r, hr, d, hd, rfl⟩ := hv
    rcases lt_trichotomy c 0 with h | h | h
    · exact ⟨-c * r, mul_pos (neg_pos.mpr h) hr, -d, hn d hd, by
        rw [smul_smul, smul_neg, neg_mul, neg_smul, neg_neg]⟩
    · exact ⟨1, one_pos, 0, h0, by rw [h, zero_smul, smul_zero]⟩
    · exact ⟨c * r, mul_pos h hr, d, hd, smul_smul _ _ _⟩

/-- If `ℓ` is at most `C` on the members of a symmetric convex set that give no reading, then `ℓ`
minus a suitable function of the reading is at most `C` on the whole set. -/
theorem exists_dominated_sub {Δ : Set E} (hc : Convex ℝ Δ) (h0 : (0 : E) ∈ Δ)
    (hn : ∀ d ∈ Δ, -d ∈ Δ) (N : E →ₗ[ℝ] F) (ℓ : E →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ d ∈ Δ, N d = 0 → ℓ d ≤ C) :
    ∃ g : F →ₗ[ℝ] ℝ, ∀ d ∈ Δ, ℓ d - g (N d) ≤ C := by
  let W := Submodule.span ℝ Δ
  let S : Set W := W.subtype ⁻¹' Δ
  have hSc : Convex ℝ S := hc.linear_preimage W.subtype
  have hS : ∀ w : W, ∃ r : ℝ, 0 < r ∧ ∃ d ∈ S, w = r • d := by
    intro w
    obtain ⟨r, hr, d, hd, hw⟩ := exists_pos_smul_of_mem_span hc h0 hn w.2
    exact ⟨r, hr, ⟨d, Submodule.subset_span hd⟩, hd, Subtype.ext hw⟩
  have hSa : Absorbent ℝ S := by
    intro w
    obtain ⟨r, hr, d, hd, rfl⟩ := hS w
    filter_upwards [eventually_cobounded_le_norm (E := ℝ) r] with a ha
    have ha0 : a ≠ 0 := fun h => by
      rw [h, norm_zero] at ha
      exact absurd ha (not_le.mpr hr)
    have hq : |r / a| ≤ 1 := by
      rw [abs_div, abs_of_pos hr]
      exact div_le_one_of_le₀ ha (abs_nonneg a)
    have hmem : (r / a) • d ∈ S := by
      change (r / a) • (d : E) ∈ Δ
      have hd' : (d : E) ∈ Δ := hd
      have hcomb := hc hd' (hn _ hd') (a := (1 + r / a) / 2) (b := (1 - r / a) / 2)
        (by linarith only [(abs_le.mp hq).1]) (by linarith only [(abs_le.mp hq).2]) (by ring)
      have he : ((1 + r / a) / 2) • (d : E) + ((1 - r / a) / 2) • (-(d : E)) =
          (r / a) • (d : E) := by
        rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]
        congr 1
        ring
      rwa [he] at hcomb
    rw [Set.singleton_subset_iff]
    exact ⟨(r / a) • d, hmem, by
      change a • ((r / a) • d) = r • d
      rw [smul_smul, mul_div_cancel₀ _ ha0]⟩
  let f : W →ₗ.[ℝ] ℝ :=
    ⟨LinearMap.ker (N ∘ₗ W.subtype), (ℓ ∘ₗ W.subtype).domRestrict _⟩
  have hf : ∀ w : f.domain, f w ≤ C * gauge S w := by
    rintro ⟨w, hw⟩
    change ℓ w ≤ C * gauge S w
    have hw0 : N (w : E) = 0 := hw
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hC1 : 0 < C + 1 := by linarith only [hC]
    obtain ⟨b, hb, hb', d, hd, hwd⟩ :=
      exists_lt_of_gauge_lt hSa (lt_add_of_pos_right (gauge S w) (div_pos hδ hC1))
    have hwd' : (w : E) = b • (d : E) := (congrArg Subtype.val hwd).symm
    have hNd : N (d : E) = 0 := by
      rw [hwd', map_smul] at hw0
      exact (smul_eq_zero.mp hw0).resolve_left hb.ne'
    calc ℓ w = b * ℓ d := by rw [hwd', map_smul, smul_eq_mul]
      _ ≤ b * C := mul_le_mul_of_nonneg_left (h _ hd hNd) hb.le
      _ ≤ (gauge S w + δ / (C + 1)) * C := mul_le_mul_of_nonneg_right hb'.le hC
      _ = C * gauge S w + C / (C + 1) * δ := by ring
      _ ≤ C * gauge S w + δ := by
        have hq : C / (C + 1) ≤ 1 := div_le_one_of_le₀ (by linarith only []) hC1.le
        have := mul_le_of_le_one_left hδ.le hq
        linarith only [this]
  obtain ⟨G, hGf, hG⟩ := exists_extension_of_le_sublinear f (fun w => C * gauge S w)
    (fun c hc' w => by
      change C * gauge S (c • w) = c * (C * gauge S w)
      rw [gauge_smul_of_nonneg hc'.le, smul_eq_mul]
      ring)
    (fun v w => by
      change C * gauge S (v + w) ≤ C * gauge S v + C * gauge S w
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (gauge_add_le hSc hSa v w) hC) hf
  have hk : ℓ ∘ₗ W.subtype - G ∈ LinearMap.range (N ∘ₗ W.subtype).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro w hw
    have := hGf ⟨w, hw⟩
    change ℓ w - G w = 0
    rw [this]
    exact sub_self _
  obtain ⟨g, hg⟩ := hk
  refine ⟨g, fun d hd => ?_⟩
  have hd' := LinearMap.congr_fun hg ⟨d, Submodule.subset_span hd⟩
  change g (N d) = ℓ d - G ⟨d, Submodule.subset_span hd⟩ at hd'
  rw [hd', sub_sub_cancel]
  refine (hG _).trans ?_
  exact mul_le_of_le_one_right hC (gauge_le_one_of_mem hd)

/-- Exact readings: if two members of a convex set with the same readings never differ by more than
`2 * C` in `ℓ`, then a linear function of the readings plus a constant gives `ℓ` within `C`. -/
theorem exists_affine_of_pairs {K : Set E} (hK : Convex ℝ K) (N : E →ₗ[ℝ] F) (ℓ : E →ₗ[ℝ] ℝ) {C : ℝ}
    (h : ∀ x ∈ K, ∀ x' ∈ K, N x = N x' → ℓ x - ℓ x' ≤ 2 * C) :
    ∃ (g : F →ₗ[ℝ] ℝ) (c : ℝ), ∀ x ∈ K, |g (N x) + c - ℓ x| ≤ C := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · exact ⟨0, 0, fun x hx => absurd hx (Set.notMem_empty x)⟩
  have hC : 0 ≤ 2 * C := by
    have := h z hz z hz rfl
    rwa [sub_self] at this
  obtain ⟨g, hg⟩ := exists_dominated_sub (Δ := K - K) (hK.sub hK)
    ⟨z, hz, z, hz, sub_self z⟩ (by
      rintro _ ⟨x, hx, x', hx', rfl⟩
      exact ⟨x', hx', x, hx, (neg_sub x x').symm⟩) N ℓ hC (by
      rintro _ ⟨x, hx, x', hx', rfl⟩ h0
      change ℓ (x - x') ≤ 2 * C
      change N (x - x') = 0 at h0
      rw [map_sub] at h0 ⊢
      exact h x hx x' hx' (sub_eq_zero.mp h0))
  let r : E → ℝ := fun x => ℓ x - g (N x)
  have hr : ∀ x ∈ K, ∀ x' ∈ K, r x ≤ r x' + 2 * C := by
    intro x hx x' hx'
    have := hg (x - x') ⟨x, hx, x', hx', rfl⟩
    rw [map_sub, map_sub, map_sub] at this
    change ℓ x - g (N x) ≤ ℓ x' - g (N x') + 2 * C
    linarith only [this]
  have hbdd : BddAbove (r '' K) := ⟨r z + 2 * C, by
    rintro _ ⟨x, hx, rfl⟩
    exact hr x hx z hz⟩
  refine ⟨g, sSup (r '' K) - C, fun x hx => ?_⟩
  have h1 : r x ≤ sSup (r '' K) := le_csSup hbdd ⟨x, hx, rfl⟩
  have h2 : sSup (r '' K) ≤ r x + 2 * C := csSup_le ⟨r z, z, hz, rfl⟩ (by
    rintro _ ⟨x', hx', rfl⟩
    exact hr x' hx' x hx)
  change ℓ x - g (N x) ≤ sSup (r '' K) at h1
  change sSup (r '' K) ≤ ℓ x - g (N x) + 2 * C at h2
  rw [abs_le]
  constructor <;> linarith only [h1, h2]

/-! ## Readings with errors -/

/-- The procedure `D` gives `ℓ x` within `C` for every state in `K` and every reading error in
`B`. -/
def RecoversWithin (K : Set E) (N : E →ₗ[ℝ] F) (B : Set F) (ℓ : E →ₗ[ℝ] ℝ) (C : ℝ) (D : F → ℝ) :
    Prop :=
  ∀ x ∈ K, ∀ e ∈ B, |D (N x + e) - ℓ x| ≤ C

/-- The differences in `ℓ` between two states that can give the same readings. -/
def confusion (K : Set E) (N : E →ₗ[ℝ] F) (B : Set F) (ℓ : E →ₗ[ℝ] ℝ) : Set ℝ :=
  {t | ∃ x ∈ K, ∃ x' ∈ K, ∃ e ∈ B, ∃ e' ∈ B, N x + e = N x' + e' ∧ t = ℓ x - ℓ x'}

theorem confusion_le {K : Set E} {N : E →ₗ[ℝ] F} {B : Set F} {ℓ : E →ₗ[ℝ] ℝ} {C : ℝ} {D : F → ℝ}
    (hD : RecoversWithin K N B ℓ C D) : ∀ t ∈ confusion K N B ℓ, t ≤ 2 * C := by
  rintro _ ⟨x, hx, x', hx', e, he, e', he', hN, rfl⟩
  have h1 := abs_le.mp (hD x hx e he)
  have h2 := abs_le.mp (hD x' hx' e' he')
  rw [hN] at h1
  linarith only [h1.1, h2.2]

/-- A weighted sum of the readings plus a constant reaches every error bound that the confusable
pairs allow. -/
theorem exists_affine_of_confusion_le {K : Set E} (hK : Convex ℝ K) (N : E →ₗ[ℝ] F) {B : Set F}
    (hB : Convex ℝ B) (ℓ : E →ₗ[ℝ] ℝ) {C : ℝ} (h : ∀ t ∈ confusion K N B ℓ, t ≤ 2 * C) :
    ∃ (g : F →ₗ[ℝ] ℝ) (c : ℝ), RecoversWithin K N B ℓ C fun y => g y + c := by
  obtain ⟨g, c, hg⟩ := exists_affine_of_pairs (hK.prod hB) (N.coprod LinearMap.id)
    (ℓ ∘ₗ LinearMap.fst ℝ E F) (C := C) (by
      rintro ⟨x, e⟩ ⟨hx, he⟩ ⟨x', e'⟩ ⟨hx', he'⟩ hN
      exact h _ ⟨x, hx, x', hx', e, he, e', he', hN, rfl⟩)
  exact ⟨g, c, fun x hx e he => hg (x, e) ⟨hx, he⟩⟩

/-- Some procedure is right within `C` if and only if two states that can give the same readings
never differ by more than `2 * C`. -/
theorem exists_recovers_iff_pairs {K : Set E} (hK : Convex ℝ K) (N : E →ₗ[ℝ] F) {B : Set F}
    (hB : Convex ℝ B) (ℓ : E →ₗ[ℝ] ℝ) (C : ℝ) :
    (∃ D, RecoversWithin K N B ℓ C D) ↔ ∀ t ∈ confusion K N B ℓ, t ≤ 2 * C :=
  ⟨fun ⟨_, hD⟩ => confusion_le hD, fun h =>
    (exists_affine_of_confusion_le hK N hB ℓ h).elim fun g ⟨c, hg⟩ => ⟨fun y => g y + c, hg⟩⟩

/-- **A weighted sum is as good as any procedure.** -/
theorem exists_recovers_iff_affine {K : Set E} (hK : Convex ℝ K) (N : E →ₗ[ℝ] F) {B : Set F}
    (hB : Convex ℝ B) (ℓ : E →ₗ[ℝ] ℝ) (C : ℝ) :
    (∃ D, RecoversWithin K N B ℓ C D) ↔
      ∃ (g : F →ₗ[ℝ] ℝ) (c : ℝ), RecoversWithin K N B ℓ C fun y => g y + c :=
  ⟨fun ⟨_, hD⟩ => exists_affine_of_confusion_le hK N hB ℓ (confusion_le hD),
    fun ⟨g, c, hg⟩ => ⟨fun y => g y + c, hg⟩⟩

/-- The best worst-case error is half the largest difference between confusable states. -/
theorem isLeast_error {K : Set E} (hK : Convex ℝ K) (hK₀ : K.Nonempty) (N : E →ₗ[ℝ] F) {B : Set F}
    (hB : Convex ℝ B) (hB₀ : B.Nonempty) (ℓ : E →ₗ[ℝ] ℝ) (hb : BddAbove (confusion K N B ℓ)) :
    IsLeast {C | ∃ D, RecoversWithin K N B ℓ C D} (sSup (confusion K N B ℓ) / 2) := by
  constructor
  · refine (exists_recovers_iff_pairs hK N hB ℓ _).mpr fun t ht => ?_
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)]
    exact le_csSup hb ht
  · rintro C ⟨D, hD⟩
    obtain ⟨z, hz⟩ := hK₀
    obtain ⟨e, he⟩ := hB₀
    have := csSup_le ⟨_, z, hz, z, hz, e, he, e, he, rfl, rfl⟩ (confusion_le hD)
    linarith only [this]

/-- If confusable states differ without bound, no procedure has a finite error. -/
theorem no_bound_of_not_bddAbove {K : Set E} {N : E →ₗ[ℝ] F} {B : Set F} {ℓ : E →ₗ[ℝ] ℝ}
    (hb : ¬ BddAbove (confusion K N B ℓ)) (C : ℝ) (D : F → ℝ) : ¬ RecoversWithin K N B ℓ C D :=
  fun hD => hb ⟨2 * C, confusion_le hD⟩

/-! ## Finitely many readings, each with its own error bound -/

section Readings

variable {ι : Type*} (a : ι → E →ₗ[ℝ] ℝ) (ε : ι → ℝ)

/-- Reading errors that keep to the bound of each instrument. -/
def box : Set (ι → ℝ) := {e | ∀ i, |e i| ≤ ε i}

theorem convex_box : Convex ℝ (box ε) := by
  intro e he f hf s t hs ht hst i
  change |s * e i + t * f i| ≤ ε i
  calc |s * e i + t * f i| ≤ |s * e i| + |t * f i| := abs_add_le _ _
    _ = s * |e i| + t * |f i| := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
    _ ≤ s * ε i + t * ε i := add_le_add (mul_le_mul_of_nonneg_left (he i) hs)
        (mul_le_mul_of_nonneg_left (hf i) ht)
    _ = ε i := by rw [← add_mul, hst, one_mul]

/-- With error bounds per instrument, two states are confusable when every reading of their
difference is within twice the bound. -/
theorem mem_confusion_box_iff {K : Set E} {ℓ : E →ₗ[ℝ] ℝ} {t : ℝ} :
    t ∈ confusion K (LinearMap.pi a) (box ε) ℓ ↔
      ∃ x ∈ K, ∃ x' ∈ K, (∀ i, |a i x - a i x'| ≤ 2 * ε i) ∧ t = ℓ x - ℓ x' := by
  constructor
  · rintro ⟨x, hx, x', hx', e, he, e', he', hN, rfl⟩
    refine ⟨x, hx, x', hx', fun i => ?_, rfl⟩
    have hi : a i x + e i = a i x' + e' i := congrFun hN i
    have h1 := abs_le.mp (he i)
    have h2 := abs_le.mp (he' i)
    rw [abs_le]
    constructor <;> linarith only [hi, h1.1, h1.2, h2.1, h2.2]
  · rintro ⟨x, hx, x', hx', h, rfl⟩
    refine ⟨x, hx, x', hx', fun i => (a i x' - a i x) / 2, fun i => ?_,
      fun i => (a i x - a i x') / 2, fun i => ?_, funext fun i => ?_, rfl⟩
    · have := abs_le.mp (h i)
      change |(a i x' - a i x) / 2| ≤ ε i
      rw [abs_le]
      constructor <;> linarith only [this.1, this.2]
    · have := abs_le.mp (h i)
      change |(a i x - a i x') / 2| ≤ ε i
      rw [abs_le]
      constructor <;> linarith only [this.1, this.2]
    · change a i x + (a i x' - a i x) / 2 = a i x' + (a i x - a i x') / 2
      ring

variable [Fintype ι]

variable {ε} in
/-- The test for a given weighted sum: its error on exact readings plus the weighted error bounds
must stay within `C`. -/
theorem recovers_weighted_iff (hε : ∀ i, 0 ≤ ε i) {K : Set E} {ℓ : E →ₗ[ℝ] ℝ} {C : ℝ} {w : ι → ℝ}
    {c : ℝ} :
    RecoversWithin K (LinearMap.pi a) (box ε) ℓ C (fun y => ∑ i, w i * y i + c) ↔
      ∀ x ∈ K, |∑ i, w i * a i x + c - ℓ x| + ∑ i, |w i| * ε i ≤ C := by
  have key : ∀ x (e : ι → ℝ), ∑ i, w i * (LinearMap.pi a x + e) i + c - ℓ x =
      (∑ i, w i * a i x + c - ℓ x) + ∑ i, w i * e i := by
    intro x e
    simp only [Pi.add_apply, LinearMap.pi_apply, mul_add, sum_add_distrib]
    ring
  constructor
  · intro h x hx
    have hs : ∀ s : ℝ, |s| ≤ 1 → |(∑ i, w i * a i x + c - ℓ x) + s * ∑ i, |w i| * ε i| ≤ C := by
      intro s hs
      have := h x hx (fun i => s * (SignType.sign (w i) * ε i)) fun i => by
        change |s * (SignType.sign (w i) * ε i)| ≤ ε i
        have hsign : |((SignType.sign (w i) : SignType) : ℝ)| ≤ 1 := by
          rcases lt_trichotomy (w i) 0 with hw | hw | hw <;> simp [hw]
        rw [abs_mul, abs_mul, abs_of_nonneg (hε i), ← mul_assoc]
        exact mul_le_of_le_one_left (hε i) (mul_le_one₀ hs (abs_nonneg _) hsign)
      change |∑ i, w i * (LinearMap.pi a x + _) i + c - ℓ x| ≤ C at this
      rw [key] at this
      convert this using 3
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← self_mul_sign (w i)]
      ring
    have h1 := (abs_le.mp (hs 1 (by rw [abs_one]))).2
    have h2 := (abs_le.mp (hs (-1) (by rw [abs_neg, abs_one]))).1
    rcases abs_cases (∑ i, w i * a i x + c - ℓ x) with h' | h' <;>
      linarith only [h1, h2, h'.1]
  · intro h x hx e he
    change |∑ i, w i * (LinearMap.pi a x + e) i + c - ℓ x| ≤ C
    rw [key]
    refine (abs_add_le _ _).trans (le_trans (add_le_add le_rfl ?_) (h x hx))
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)

/-- A weighted sum of vectors can be rewritten over linearly independent ones without raising the
weighted total of the absolute weights. -/
theorem exists_independent_weights {V : Type*} [AddCommGroup V] [Module ℝ V] (v : ι → V)
    (hε : ∀ i, 0 ≤ ε i) (w : ι → ℝ) :
    ∃ w' : ι → ℝ, LinearIndependent ℝ (fun i : {i // w' i ≠ 0} => v i) ∧
      ∑ i, w' i • v i = ∑ i, w i • v i ∧ ∑ i, |w' i| * ε i ≤ ∑ i, |w i| * ε i := by
  classical
  induction hn : #{i | w i ≠ 0} using Nat.strong_induction_on generalizing w with
  | _ n ih =>
  by_cases hli : LinearIndependent ℝ (fun i : {i // w i ≠ 0} => v i)
  · exact ⟨w, hli, rfl, le_rfl⟩
  obtain ⟨u₀, hu₀, ⟨j, hj⟩, hju⟩ := Fintype.not_linearIndependent_iff.mp hli
  -- the relation, extended by zero
  let u₁ : ι → ℝ := fun i => if h : w i ≠ 0 then u₀ ⟨i, h⟩ else 0
  have hu₁ : ∀ i, w i = 0 → u₁ i = 0 := fun i hi => dif_neg (not_not.mpr hi)
  have hu₁j : u₁ j ≠ 0 := by
    change (if h : w j ≠ 0 then u₀ ⟨j, h⟩ else 0) ≠ 0
    rwa [dif_pos hj]
  have hu₁s : ∑ i, u₁ i • v i = 0 := by
    have h1 : ∑ i : {i // w i ≠ 0}, u₀ i • v i = ∑ i : {i // w i ≠ 0}, u₁ i • v i :=
      sum_congr rfl fun i _ => by
        change u₀ i • v i = (if h : w i ≠ 0 then u₀ ⟨i, h⟩ else 0) • v i
        rw [dif_pos i.2]
    rw [← hu₀, h1, ← sum_subtype ({i | w i ≠ 0} : Finset ι) (fun i => by simp) fun i => u₁ i • v i]
    refine (sum_subset (subset_univ _) fun i _ hi => ?_).symm
    rw [mem_filter, not_and, not_not] at hi
    rw [hu₁ i (hi (mem_univ i)), zero_smul]
  -- a direction that does not raise the cost and moves some weight towards zero
  obtain ⟨u, hu0, hus, hcost, k, hk⟩ : ∃ u : ι → ℝ, (∀ i, w i = 0 → u i = 0) ∧
      ∑ i, u i • v i = 0 ∧ ∑ i, (SignType.sign (w i) : ℝ) * u i * ε i ≤ 0 ∧
      ∃ k, w k * u k < 0 := by
    have pick : ∀ u : ι → ℝ, (∀ i, w i = 0 → u i = 0) → ∑ i, u i • v i = 0 → u j ≠ 0 →
        ∑ i, (SignType.sign (w i) : ℝ) * u i * ε i ≤ 0 → ∃ u : ι → ℝ, (∀ i, w i = 0 → u i = 0) ∧
          ∑ i, u i • v i = 0 ∧ ∑ i, (SignType.sign (w i) : ℝ) * u i * ε i ≤ 0 ∧
          ∃ k, w k * u k < 0 := by
      intro u h0 hs hj' hc
      by_cases hneg : ∃ k, w k * u k < 0
      · exact ⟨u, h0, hs, hc, hneg⟩
      · have hnn : ∀ i, 0 ≤ w i * u i := fun i => not_lt.mp fun h => hneg ⟨i, h⟩
        refine ⟨-u, fun i hi => by rw [Pi.neg_apply, h0 i hi, neg_zero], ?_, ?_, j, ?_⟩
        · simp only [Pi.neg_apply, neg_smul, sum_neg_distrib, hs, neg_zero]
        · simp only [Pi.neg_apply, mul_neg, neg_mul, sum_neg_distrib]
          refine neg_nonpos.mpr (sum_nonneg fun i _ => mul_nonneg ?_ (hε i))
          have := hnn i
          rcases lt_trichotomy (w i) 0 with hw | hw | hw
          · have := nonpos_of_mul_nonneg_right this hw
            simp [hw, this]
          · simp [hw]
          · have := nonneg_of_mul_nonneg_right this hw
            simp [hw, this]
        · rw [Pi.neg_apply, mul_neg, neg_lt_zero]
          exact lt_of_le_of_ne (hnn j) (mul_ne_zero hj hj').symm
    rcases le_total (∑ i, (SignType.sign (w i) : ℝ) * u₁ i * ε i) 0 with hc | hc
    · exact pick u₁ hu₁ hu₁s hu₁j hc
    · refine pick (-u₁) (fun i hi => by rw [Pi.neg_apply, hu₁ i hi, neg_zero]) ?_
        (neg_ne_zero.mpr hu₁j) ?_
      · simp only [Pi.neg_apply, neg_smul, sum_neg_distrib, hu₁s, neg_zero]
      · simp only [Pi.neg_apply, mul_neg, neg_mul, sum_neg_distrib]
        exact neg_nonpos.mpr hc
  -- go until the first weight reaches zero
  obtain ⟨m, hm, hmin⟩ := exists_min_image ({i | w i * u i < 0} : Finset ι) (fun i => -(w i / u i))
    ⟨k, by rw [mem_filter]; exact ⟨mem_univ k, hk⟩⟩
  rw [mem_filter] at hm
  have hum : u m ≠ 0 := right_ne_zero_of_mul hm.2.ne
  have hwm : w m ≠ 0 := left_ne_zero_of_mul hm.2.ne
  set t : ℝ := -(w m / u m) with ht
  have ht0 : 0 ≤ t := by
    rw [ht, neg_nonneg]
    have : w m / u m = w m * u m / (u m) ^ 2 := by field_simp
    rw [this]
    exact div_nonpos_of_nonpos_of_nonneg hm.2.le (sq_nonneg _)
  have habs : ∀ i, |w i + t * u i| = (SignType.sign (w i) : ℝ) * (w i + t * u i) := by
    intro i
    have hsmall : w i * u i < 0 → t * (-(w i * u i)) ≤ w i ^ 2 := by
      intro hi
      have hle := hmin i (by rw [mem_filter]; exact ⟨mem_univ i, hi⟩)
      have hui : u i ≠ 0 := right_ne_zero_of_mul hi.ne
      have := mul_le_mul_of_nonneg_right hle (neg_nonneg.mpr hi.le)
      refine this.trans (le_of_eq ?_)
      field_simp
    have hprod : 0 ≤ w i * (w i + t * u i) := by
      rcases lt_or_ge (w i * u i) 0 with hi | hi
      · have := hsmall hi
        nlinarith only [this]
      · have := mul_nonneg ht0 hi
        nlinarith only [this, sq_nonneg (w i)]
    rcases lt_trichotomy (w i) 0 with hw | hw | hw
    · have := nonpos_of_mul_nonneg_right hprod hw
      simp [hw, abs_of_nonpos this]
    · simp [hw, hu0 i hw]
    · have := nonneg_of_mul_nonneg_right hprod hw
      simp [hw, abs_of_nonneg this]
  have hsub : ({i | w i + t * u i ≠ 0} : Finset ι) ⊂ ({i | w i ≠ 0} : Finset ι) := by
    rw [Finset.ssubset_iff_of_subset (fun i hi => by
      rw [mem_filter] at hi ⊢
      refine ⟨hi.1, fun h => hi.2 ?_⟩
      rw [h, hu0 i h, mul_zero, add_zero])]
    refine ⟨m, by rw [mem_filter]; exact ⟨mem_univ m, hwm⟩, fun h => ?_⟩
    rw [mem_filter] at h
    apply h.2
    rw [ht]
    field_simp
    ring
  obtain ⟨w', h1, h2, h3⟩ := ih _ (hn ▸ card_lt_card hsub) (fun i => w i + t * u i) rfl
  refine ⟨w', h1, h2.trans ?_, h3.trans ?_⟩
  · simp only [add_smul, sum_add_distrib, mul_smul]
    rw [← smul_sum, hus, smul_zero, add_zero]
  · have : ∑ i, |w i + t * u i| * ε i =
        ∑ i, |w i| * ε i + t * ∑ i, (SignType.sign (w i) : ℝ) * u i * ε i := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [habs i, ← sign_mul_self (w i)]
      ring
    rw [this]
    have := mul_nonpos_of_nonneg_of_nonpos ht0 hcost
    linarith only [this]

variable {ε} in
/-- **Only independent readings matter.** If any procedure that uses all the readings is right
within `C`, then a weighted sum of linearly independent ones, plus a constant, is too. -/
theorem exists_few_readings (hε : ∀ i, 0 ≤ ε i) {K : Set E} (hK : Convex ℝ K) {ℓ : E →ₗ[ℝ] ℝ}
    {C : ℝ} {D : (ι → ℝ) → ℝ} (hD : RecoversWithin K (LinearMap.pi a) (box ε) ℓ C D) :
    ∃ (w : ι → ℝ) (c : ℝ), LinearIndependent ℝ (fun i : {i // w i ≠ 0} => a i) ∧
      RecoversWithin K (LinearMap.pi a) (box ε) ℓ C fun y => ∑ i, w i * y i + c := by
  classical
  obtain ⟨g, c, hg⟩ :=
    (exists_recovers_iff_affine hK (LinearMap.pi a) (convex_box ε) ℓ C).mp ⟨D, hD⟩
  have hgw : ∀ y : ι → ℝ, g y = ∑ i, g (Pi.single i 1) * y i := by
    intro y
    conv_lhs => rw [pi_eq_sum_univ' y]
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    congr 2
    funext j
    rw [Pi.single_apply]
    simp only [eq_comm]
  obtain ⟨w, hli, hsum, hcost⟩ := exists_independent_weights ε a hε fun i => g (Pi.single i 1)
  refine ⟨w, c, hli, (recovers_weighted_iff a hε).mpr fun x hx => ?_⟩
  have h1 : RecoversWithin K (LinearMap.pi a) (box ε) ℓ C
      (fun y => ∑ i, g (Pi.single i 1) * y i + c) := by
    intro x hx e he
    change |∑ i, g (Pi.single i 1) * (LinearMap.pi a x + e) i + c - ℓ x| ≤ C
    rw [← hgw]
    exact hg x hx e he
  have h2 := (recovers_weighted_iff a hε).mp h1 x hx
  have h3 : ∑ i, w i * a i x = ∑ i, g (Pi.single i 1) * a i x := by
    have := LinearMap.congr_fun hsum x
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using this
  rw [h3]
  linarith only [h2, hcost]

variable {ε} in
/-- So at most as many readings matter as the unknown has dimensions, whatever convex prior
knowledge is used. -/
theorem exists_few_readings_card [FiniteDimensional ℝ E] (hε : ∀ i, 0 ≤ ε i) {K : Set E}
    (hK : Convex ℝ K) {ℓ : E →ₗ[ℝ] ℝ} {C : ℝ} {D : (ι → ℝ) → ℝ}
    (hD : RecoversWithin K (LinearMap.pi a) (box ε) ℓ C D) :
    ∃ (w : ι → ℝ) (c : ℝ), #{i | w i ≠ 0} ≤ finrank ℝ E ∧
      RecoversWithin K (LinearMap.pi a) (box ε) ℓ C fun y => ∑ i, w i * y i + c := by
  classical
  obtain ⟨w, c, hli, hw⟩ := exists_few_readings a hε hK hD
  refine ⟨w, c, ?_, hw⟩
  have h : Fintype.card {i // w i ≠ 0} ≤ finrank ℝ (Dual ℝ E) := hli.fintype_card_le_finrank
  rwa [Subspace.dual_finrank_eq, Fintype.card_subtype] at h

end Readings

/-! ## Why the hypotheses are there -/

/-- All `dim E` readings can be needed: to find a sum of `n` unknowns from a reading of each, a
procedure that ignores one of them has no finite error, however good the others are. -/
theorem no_bound_without_reading {n : ℕ} (j : Fin n) {ε : Fin n → ℝ} (hε : ∀ i, 0 ≤ ε i) (C : ℝ)
    {D : (Fin n → ℝ) → ℝ} (hD : ∀ y y' : Fin n → ℝ, (∀ i, i ≠ j → y i = y' i) → D y = D y') :
    ¬ RecoversWithin Set.univ (LinearMap.pi fun i => LinearMap.proj i) (box ε)
      (∑ i, LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ) C D := by
  intro h
  have he : (0 : Fin n → ℝ) ∈ box ε := fun i => by
    rw [Pi.zero_apply, abs_zero]
    exact hε i
  have h1 := h 0 (Set.mem_univ _) 0 he
  have h2 := h (Pi.single j (2 * |C| + 1)) (Set.mem_univ _) 0 he
  rw [hD _ (LinearMap.pi (fun i => LinearMap.proj i) 0 + 0) fun i hi => by
    simp [Pi.single_eq_of_ne hi]] at h2
  have hs : (∑ i, LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ) (Pi.single j (2 * |C| + 1)) =
      2 * |C| + 1 := by
    simp [LinearMap.sum_apply]
  rw [hs] at h2
  rw [map_zero] at h1
  have := abs_le.mp h1
  have := abs_le.mp h2
  have := le_abs_self C
  linarith only [‹_ ∧ _›, abs_le.mp h1, abs_le.mp h2, this]

/-- Convexity is needed. Three states `(0, 0)`, `(1, 1)`, `(2, 0)` are told apart by their first
coordinate, so the second is known exactly, but every weighted sum is off by at least `1 / 2`. -/
theorem convexity_needed :
    (∃ D, RecoversWithin {((0 : ℝ), (0 : ℝ)), (1, 1), (2, 0)} (LinearMap.fst ℝ ℝ ℝ) {0}
      (LinearMap.snd ℝ ℝ ℝ) 0 D) ∧
    ∀ (g : ℝ →ₗ[ℝ] ℝ) (c C : ℝ), RecoversWithin {((0 : ℝ), (0 : ℝ)), (1, 1), (2, 0)}
      (LinearMap.fst ℝ ℝ ℝ) {0} (LinearMap.snd ℝ ℝ ℝ) C (fun y => g y + c) → 1 / 2 ≤ C := by
  constructor
  · refine ⟨fun y => if y = 1 then 1 else 0, ?_⟩
    rintro x hx e he
    rw [Set.mem_singleton_iff] at he
    subst he
    rcases hx with rfl | rfl | rfl <;> norm_num
  · intro g c C h
    have hg : ∀ y, g y = y * g 1 := fun y => by
      conv_lhs => rw [← mul_one y, ← smul_eq_mul, map_smul, smul_eq_mul]
    have h0 := abs_le.mp (h (0, 0) (by simp) 0 rfl)
    have h1 := abs_le.mp (h (1, 1) (by simp) 0 rfl)
    have h2 := abs_le.mp (h (2, 0) (by simp) 0 rfl)
    simp only [LinearMap.fst_apply, LinearMap.snd_apply, add_zero] at h0 h1 h2
    rw [hg] at h0 h1 h2
    linarith only [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

end WaveLib.Recovery
