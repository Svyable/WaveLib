-- SPDX-License-Identifier: 0BSD
module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Bounded-error calibration with an unknown intercept

Finite observations have a compatible nonnegative slope and common intercept precisely
when their residual intervals intersect. Repeated settings constrain the data,
not the slope. Two extremizing ordered pairs determine the finite interval;
those four observations are a sufficient certificate once equal-setting
consistency is checked.

For CPMG at fixed total time and uniform gradient, use negative log-signal
observations and x_i = C/n_i², C = γ² G² T³/12, with positive echo counts.
The exact closed exponent is proved in FormalChem SpinEcho.lean at
a87b61af0511edc93adf8abd148279577d28de5b (blob
006381df3f90dbd291038970cb784c6e292799f4), cpmgExponent_closed.
This module adds a bounded additive log-error model; it does not assert that
such a bound holds for physical measurements or rederive the NMR physics.
-/

@[expose] public noncomputable section

namespace WaveLib.Calibration

variable {I : Type*} [Fintype I]

/-- A nonnegative slope is compatible with one intercept and the reported error bound. -/
def Feasible (x y : I → ℝ) (ε D : ℝ) : Prop :=
  0 ≤ D ∧ ∃ b : ℝ, ∀ i, |y i - (b + D*x i)| ≤ ε

/-- Observations with the same setting must be mutually compatible. -/
def SameSetting (x y : I → ℝ) (ε : ℝ) : Prop :=
  ∀ i j, x i = x j → |y j - y i| ≤ 2*ε

/-- Lower slope bound from an increasing pair of settings. -/
def lower (x y : I → ℝ) (ε : ℝ) (i j : I) : ℝ :=
  (y j - y i - 2*ε) / (x j - x i)

/-- Upper slope bound from an increasing pair of settings. -/
def upper (x y : I → ℝ) (ε : ℝ) (i j : I) : ℝ :=
  (y j - y i + 2*ε) / (x j - x i)

private theorem residual_pair {x y : I → ℝ} {ε D b : ℝ} {i j : I}
    (hi : |y i - (b+D*x i)| ≤ ε) (hj : |y j - (b+D*x j)| ≤ ε) :
    |(y j-D*x j)-(y i-D*x i)| ≤ 2*ε := by
  apply abs_le.mpr
  have hi' := abs_le.mp hi
  have hj' := abs_le.mp hj
  constructor <;> linarith

private theorem pair_bounds {x y : I → ℝ} {ε D : ℝ} {i j : I} (h : x i < x j)
    (he : |(y j-D*x j)-(y i-D*x i)| ≤ 2*ε) :
    lower x y ε i j ≤ D ∧ D ≤ upper x y ε i j := by
  have he' := abs_le.mp he
  constructor
  · unfold lower
    apply (div_le_iff₀ (sub_pos.mpr h)).mpr
    linarith
  · unfold upper
    apply (le_div_iff₀ (sub_pos.mpr h)).mpr
    linarith

/-- Given a nonempty finite observation set, choose the maximum residual minus
the error radius as an attaining intercept. Pairwise inequalities are sufficient. -/
theorem exists_intercept_of_pairs (x y : I → ℝ) (ε D : ℝ)
    (h : ∀ i j, |(y j-D*x j)-(y i-D*x i)| ≤ 2*ε) :
    ∃ b : ℝ, ∀ i, |y i - (b+D*x i)| ≤ ε := by
  by_cases hn : Nonempty I
  · letI : Nonempty I := hn
    obtain ⟨k,_,hk⟩ := (Finset.univ : Finset I).exists_max_image
      (fun i ↦ y i - D*x i) Finset.univ_nonempty
    refine ⟨y k-D*x k-ε, ?_⟩
    intro i
    have hki := abs_le.mp (h i k)
    have hm := hk i (Finset.mem_univ i)
    apply abs_le.mpr
    constructor <;> linarith
  · exact ⟨0, fun i ↦ (hn ⟨i⟩).elim⟩

/-- All ordered pairs, including repeated settings, give exactly the feasible slopes.
Empty and singleton data sets therefore leave every nonnegative slope feasible
when the error allowance is nonnegative. -/
theorem feasible_iff_pairs (x y : I → ℝ) (ε D : ℝ) :
    Feasible x y ε D ↔ 0 ≤ D ∧ SameSetting x y ε ∧
      ∀ i j, x i < x j → lower x y ε i j ≤ D ∧ D ≤ upper x y ε i j := by
  constructor
  · rintro ⟨hD,b,hb⟩
    refine ⟨hD,?_,?_⟩
    · intro i j he
      have hp := residual_pair (hb i) (hb j)
      rwa [he, sub_sub_sub_cancel_right] at hp
    · exact fun i j hij ↦ pair_bounds hij (residual_pair (hb i) (hb j))
  · rintro ⟨hD,hs,hp⟩
    refine ⟨hD, exists_intercept_of_pairs x y ε D ?_⟩
    intro i j
    rcases lt_trichotomy (x i) (x j) with hij | he | hji
    · have h := hp i j hij
      have hl := (div_le_iff₀ (sub_pos.mpr hij)).mp h.1
      have hu := (le_div_iff₀ (sub_pos.mpr hij)).mp h.2
      unfold lower at hl
      unfold upper at hu
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [he, sub_sub_sub_cancel_right]
      exact hs i j he
    · have h := hp j i hji
      have hl := (div_le_iff₀ (sub_pos.mpr hji)).mp h.1
      have hu := (le_div_iff₀ (sub_pos.mpr hji)).mp h.2
      unfold lower at hl
      unfold upper at hu
      exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- If there are no distinct settings, there is no finite upper slope bound.
Repeated-setting consistency is still necessary, including self-pairs. -/
theorem no_distinct_settings (x y : I → ℝ) (ε D : ℝ)
    (h : ∀ i j, x i = x j) :
    Feasible x y ε D ↔ 0 ≤ D ∧ SameSetting x y ε := by
  rw [feasible_iff_pairs]
  exact ⟨fun h' ↦ ⟨h'.1,h'.2.1⟩, fun h' ↦
    ⟨h'.1,h'.2,fun i j hij ↦ ((ne_of_lt hij) (h i j)).elim⟩

/-- With at least one unequal setting pair, the two extremal ordered pairs exist.
Their bounds, plus the repeated-setting check, describe the entire interval. -/
theorem exists_endpoints (x y : I → ℝ) (ε : ℝ)
    (hd : ∃ i j, x i < x j) :
    ∃ a b c d : I, x a < x b ∧ x c < x d ∧
      (∀ D, Feasible x y ε D ↔ SameSetting x y ε ∧
        max 0 (lower x y ε a b) ≤ D ∧ D ≤ upper x y ε c d) := by
  classical
  let S : Finset (I × I) := Finset.univ.filter fun p ↦ x p.1 < x p.2
  obtain ⟨i,j,hij⟩ := hd
  have hS : S.Nonempty := ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩⟩
  obtain ⟨u,hu,hmax⟩ := S.exists_max_image (fun p ↦ lower x y ε p.1 p.2) hS
  obtain ⟨v,hv,hmin⟩ := S.exists_min_image (fun p ↦ upper x y ε p.1 p.2) hS
  have hlu : x u.1 < x u.2 := (Finset.mem_filter.mp hu).2
  have hrv : x v.1 < x v.2 := (Finset.mem_filter.mp hv).2
  refine ⟨u.1,u.2,v.1,v.2,hlu,hrv,fun D ↦ ?_⟩
  rw [feasible_iff_pairs]
  constructor
  · rintro ⟨hD,hs,h⟩
    exact ⟨hs,max_le hD (h _ _ hlu).1,(h _ _ hrv).2⟩
  · rintro ⟨hs,hl,hr⟩
    refine ⟨(le_max_left _ _).trans hl,hs,fun k l hkl ↦ ?_⟩
    have hm : (k,l) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hkl⟩
    exact ⟨(hmax _ hm).trans ((le_max_right _ _).trans hl),hr.trans (hmin _ hm)⟩

/-- Four retained observations suffice to certify every slope, conditional on the
explicit equal-setting compatibility check. Indices may repeat, so only two,
three, or four distinct observations are needed. -/
theorem exists_four_certificate (x y : I → ℝ) (ε : ℝ)
    (hd : ∃ i j, x i < x j) (hs : SameSetting x y ε) :
    ∃ i j k l : I, ∀ D, Feasible x y ε D ↔
      0 ≤ D ∧ ∃ b : ℝ,
        |y i - (b+D*x i)| ≤ ε ∧ |y j - (b+D*x j)| ≤ ε ∧
        |y k - (b+D*x k)| ≤ ε ∧ |y l - (b+D*x l)| ≤ ε := by
  obtain ⟨i,j,k,l,hij,hkl,he⟩ := exists_endpoints x y ε hd
  refine ⟨i,j,k,l,fun D ↦ ?_⟩
  constructor
  · rintro ⟨hD,b,hb⟩
    exact ⟨hD,b,hb i,hb j,hb k,hb l⟩
  · rintro ⟨hD,b,hi,hj,hk,hl⟩
    exact (he D).mpr ⟨hs,max_le hD
      (pair_bounds hij (residual_pair hi hj)).1,
      (pair_bounds hkl (residual_pair hk hl)).2⟩

/-- Any two feasible slopes differ by at most four error radii divided by the
separation of any two settings. -/
theorem feasible_diameter {x y : I → ℝ} {ε D E : ℝ} {i j : I} (hij : x i < x j)
    (hD : Feasible x y ε D) (hE : Feasible x y ε E) :
    |D-E| ≤ 4*ε / (x j - x i) := by
  have h := ((feasible_iff_pairs x y ε D).mp hD).2.2 i j hij
  have h' := ((feasible_iff_pairs x y ε E).mp hE).2.2 i j hij
  apply abs_le.mpr
  unfold lower upper at h h'
  have he : (y j-y i+2*ε)/(x j-x i) - (y j-y i-2*ε)/(x j-x i) =
      4*ε/(x j-x i) := by
    rw [← sub_div]
    congr 1
    ring
  constructor <;> linarith

/-- The midpoint of the nonempty feasible interval attains an error guarantee
of two error radii divided by the chosen setting separation. Selecting the
extreme settings therefore gives the strongest design guarantee. -/
theorem exists_midpoint_estimator (x y : I → ℝ) (ε : ℝ) {i j : I}
    (hij : x i < x j) (hf : ∃ D, Feasible x y ε D) :
    ∃ L U : ℝ, L ≤ U ∧ (∀ D, Feasible x y ε D ↔ L ≤ D ∧ D ≤ U) ∧
      (∀ D, Feasible x y ε D → |D-(L+U)/2| ≤ 2*ε/(x j-x i)) := by
  obtain ⟨a,b,c,d,_,_,he⟩ := exists_endpoints x y ε ⟨i,j,hij⟩
  let L := max 0 (lower x y ε a b)
  let U := upper x y ε c d
  obtain ⟨D,hD⟩ := hf
  obtain ⟨hs,hL,hU⟩ := (he D).mp hD
  have hLU : L ≤ U := hL.trans hU
  have hFeas (z : ℝ) : Feasible x y ε z ↔ L ≤ z ∧ z ≤ U :=
    ⟨fun hz ↦ ((he z).mp hz).2,fun hz ↦ (he z).mpr ⟨hs,hz⟩⟩
  have hdiam := feasible_diameter hij ((hFeas U).mpr ⟨hLU,le_rfl⟩)
    ((hFeas L).mpr ⟨le_rfl,hLU⟩)
  rw [abs_of_nonneg (sub_nonneg.mpr hLU)] at hdiam
  have hhalf : 4*ε/(x j-x i) = 2*(2*ε/(x j-x i)) := by ring
  refine ⟨L,U,hLU,hFeas,fun z hz ↦ ?_⟩
  have hb := (hFeas z).mp hz
  rw [hhalf] at hdiam
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The sharp lower example: for clean observations on any prescribed setting range,
even arbitrary many samples cannot distinguish slopes separated by four error radii
over that range. The intercept is allowed to shift. The center is high enough that
the two slopes remain nonnegative. -/
theorem clean_ambiguity (x : I → ℝ) {a b ε D : ℝ} (u : ℝ)
    (hab : a < b) (hε : 0 ≤ ε) (hD : 2*ε/(b-a) ≤ D)
    (hx : ∀ i, a ≤ x i ∧ x i ≤ b) :
    Feasible x (fun i ↦ u+D*x i) ε (D-2*ε/(b-a)) ∧
      Feasible x (fun i ↦ u+D*x i) ε (D+2*ε/(b-a)) := by
  let δ := 2*ε/(b-a)
  have hδ : 0 ≤ δ := div_nonneg (by linarith) (sub_nonneg.mpr hab.le)
  have hprod : δ*(b-a) = 2*ε := by
    dsimp [δ]
    field_simp [(sub_pos.mpr hab).ne']
  have hbound (i : I) : |δ*(x i-(a+b)/2)| ≤ ε := by
    have h1 := mul_le_mul_of_nonneg_left (hx i).1 hδ
    have h2 := mul_le_mul_of_nonneg_left (hx i).2 hδ
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  change Feasible x _ ε (D-δ) ∧ Feasible x _ ε (D+δ)
  constructor
  · refine ⟨sub_nonneg.mpr hD,u+δ*(a+b)/2,fun i ↦ ?_⟩
    change |u+D*x i-(u+δ*(a+b)/2+(D-δ)*x i)| ≤ ε
    rw [show u+D*x i-(u+δ*(a+b)/2+(D-δ)*x i) =
      δ*(x i-(a+b)/2) by ring]
    exact hbound i
  · refine ⟨by linarith,u-δ*(a+b)/2,fun i ↦ ?_⟩
    change |u+D*x i-(u-δ*(a+b)/2+(D+δ)*x i)| ≤ ε
    rw [show u+D*x i-(u-δ*(a+b)/2+(D+δ)*x i) =
      -(δ*(x i-(a+b)/2)) by ring, abs_neg]
    exact hbound i

/-- On those clean data, every scalar estimator has error at least the stated
radius for one feasible slope. This matches the midpoint upper bound. -/
theorem sharp_minimax_lower (x : I → ℝ) {a b ε D : ℝ} (u estimate : ℝ)
    (hab : a < b) (hε : 0 ≤ ε) (hD : 2*ε/(b-a) ≤ D)
    (hx : ∀ i, a ≤ x i ∧ x i ≤ b) :
    ∃ E, Feasible x (fun i ↦ u+D*x i) ε E ∧ 2*ε/(b-a) ≤ |E-estimate| := by
  obtain ⟨hl,hr⟩ := clean_ambiguity x u hab hε hD hx
  by_cases he : estimate ≤ D
  · refine ⟨D+2*ε/(b-a),hr,?_⟩
    exact le_trans (by linarith : 2*ε/(b-a) ≤ D+2*ε/(b-a)-estimate) (le_abs_self _)
  · refine ⟨D-2*ε/(b-a),hl,?_⟩
    exact le_trans (by linarith : 2*ε/(b-a) ≤ -(D-2*ε/(b-a)-estimate)) (neg_le_abs _)

end WaveLib.Calibration
