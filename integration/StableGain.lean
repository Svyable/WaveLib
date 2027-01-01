-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.Seed.DriftRecovery
public import MathEconLib.Econometrics.Identification.ContaminatedAdjustment
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Stable gain recovery from a panel with hidden failures

The output may change by at most a weighted sum of the changes in the
instruments' three-sample gain estimates. This is imposed on every pair of
reports. Each working instrument has its own error allowance and arbitrary
affine background. Failed instruments can return arbitrary traces.

For each pair of possible reliable sets, retain weights only on the overlap.
A finite test on these weights and the individual error diameters determines
whether a stable estimator can achieve a proposed uniform error.
-/

@[expose] public noncomputable section
namespace WaveLib.StableGain

open Finset WaveLib.Metrics.Drift MathEconLib.Identification

variable {I : Type*} [Fintype I]

/-- Minimum unavoidable change when the true gains differ by d.
D is the vector of instrument error diameters. -/
def charge (w D : I → ℝ) (d : ℝ) : ℝ :=
  ∑ i, w i * max 0 (d - D i)

/-- It suffices to test the diameters and the slope at infinity. -/
theorem charge_iff {w D : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hD : ∀ i, 0 ≤ D i)
    {B : ℝ} (hB : 0 ≤ B) :
    (∀ d : ℝ, 0 ≤ d → d ≤ B + charge w D d) ↔
    1 ≤ ∑ i, w i ∧ ∀ i, D i ≤ B + charge w D (D i) := by
  classical
  constructor
  · intro H
    refine ⟨?_, fun i => H _ (hD i)⟩
    by_contra! h
    let d := (B + 1) / (1 - ∑ i, w i)
    have hp : 0 < 1 - ∑ i, w i := sub_pos.mpr h
    have hd : 0 ≤ d := div_nonneg (by linarith) hp.le
    have he : d * (1 - ∑ i, w i) = B + 1 := div_mul_cancel₀ _ hp.ne'
    have hu : charge w D d ≤ (∑ i, w i) * d := by
      rw [sum_mul]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (max_le hd (sub_le_self _ (hD i))) (hw i)
    linarith only [H d hd, he, hu]
  · rintro ⟨total, test⟩ d _
    let A := univ.filter fun i => D i ≤ d
    let W := ∑ i ∈ A, w i
    have shift (j : I) (left : ∀ i ∈ A, D i ≤ D j) (right : ∀ i ∉ A, D j ≤ D i) :
        charge w D d = charge w D (D j) + W * (d - D j) := by
      have restrictTo (x : ℝ) (h₁ : ∀ i ∈ A, D i ≤ x) (h₂ : ∀ i ∉ A, x ≤ D i) :
          charge w D x = ∑ i ∈ A, w i * (x - D i) := by
        unfold charge
        rw [← sum_subset (f := fun i => w i * max 0 (x - D i)) (subset_univ A)
          (fun i _ hi => by rw [max_eq_left (sub_nonpos.mpr (h₂ i hi)), mul_zero])]
        exact sum_congr rfl fun i hi => by rw [max_eq_right (sub_nonneg.mpr (h₁ i hi))]
      rw [restrictTo d (fun _ hi => (mem_filter.mp hi).2)
          (fun i hi => le_of_not_ge fun he => hi (mem_filter.mpr ⟨mem_univ i, he⟩)),
        restrictTo (D j) left right]
      unfold W
      rw [sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    by_cases hw' : 1 ≤ W
    · have hn : A.Nonempty := by
        by_contra he
        have hz : W = 0 := by simp [W, not_nonempty_iff_eq_empty.mp he]
        linarith
      obtain ⟨j, hj, hmax⟩ := exists_max_image A D hn
      have hjd : D j ≤ d := (mem_filter.mp hj).2
      rw [shift j hmax (fun i hi => hjd.trans
        (le_of_not_ge fun he => hi (mem_filter.mpr ⟨mem_univ i, he⟩)))]
      linarith only [test j, mul_le_mul_of_nonneg_right hw' (sub_nonneg.mpr hjd)]
    · have hn : (univ \ A).Nonempty := by
        by_contra he
        have ha : A = univ := by
          apply eq_univ_of_forall
          intro i
          by_contra hi
          exact he ⟨i, mem_sdiff.mpr ⟨mem_univ i, hi⟩⟩
        exact hw' (by simpa only [W, ha] using total)
      obtain ⟨j, hj, hmin⟩ := exists_min_image _ D hn
      have hdj : d ≤ D j := le_of_not_ge fun he =>
        (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ j, he⟩)
      rw [shift j (fun i hi => (mem_filter.mp hi).2.trans hdj)
        (fun i hi => hmin i (mem_sdiff.mpr ⟨mem_univ i, hi⟩))]
      linarith only [test j, mul_le_mul_of_nonneg_right (le_of_not_ge hw') (sub_nonneg.mpr hdj)]

variable {N : ℕ} {t x : Fin N → ℝ} {l r m : Fin N}

/-- A trace constructed to have exactly the reported three-read gain z. -/
def trace (t x : Fin N → ℝ) (l r m : Fin N) (z : ℝ) (i : Fin N) : ℝ :=
  z * (gap t x l r m / 2 - gap t x l r i)

theorem trace_score (hl : t l = 0) (hr : t r = 1) (hg : 0 < gap t x l r m) (z : ℝ) :
    recover t x l r m (trace t x l r m z) = z := by
  have h₀ : gap t x l r l = 0 := by simp [gap, hl]
  have h₁ : gap t x l r r = 0 := by simp [gap, hr]
  unfold recover
  apply (div_eq_iff hg.ne').mpr
  change (1 - t m) * trace t x l r m z l + t m * trace t x l r m z r -
    trace t x l r m z m = z * gap t x l r m
  unfold trace
  rw [h₀, h₁]
  ring

/-- Every gain in the declared interval is compatible with this very same trace. -/
theorem trace_fits (hmax : ∀ i, 0 ≤ gap t x l r i ∧ gap t x l r i ≤ gap t x l r m)
    {g z u : ℝ} (h : 0 ≤ g) (hz : |z - g| ≤ u) :
    Fits t x (trace t x l r m z) (u * (gap t x l r m / 2)) g := by
  refine ⟨h, g * (gap t x l r m / 2 - x l), g * (gap t x l r m / 2 - x r), fun i => ?_⟩
  have bound : |gap t x l r m / 2 - gap t x l r i| ≤ gap t x l r m / 2 :=
    abs_le.mpr ⟨by linarith only [(hmax i).2], by linarith only [(hmax i).1]⟩
  rw [show trace t x l r m z i - (g * x i + (1 - t i) * (g * (gap t x l r m / 2 - x l)) +
      t i * (g * (gap t x l r m / 2 - x r))) =
      (z - g) * (gap t x l r m / 2 - gap t x l r i) by unfold trace gap; ring, abs_mul]
  exact mul_le_mul hz bound (abs_nonneg _) ((abs_nonneg _).trans hz)


variable {S : Type*}

/-- Weighted change of the three-read instrument estimates. -/
def cost (w : I → ℝ) (score : (Fin N → ℝ) → ℝ) (p q : I → Fin N → ℝ) : ℝ :=
  ∑ i, w i * |score (q i) - score (p i)|

theorem cost_triangle {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (score : (Fin N → ℝ) → ℝ) (p q v : I → Fin N → ℝ) :
    cost w score p v ≤ cost w score p q + cost w score q v := by
  unfold cost
  rw [add_comm, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (hw i)

/-- A working instrument tolerates sample error uᵢ M/2 where M is the maximum gap.
Only its gain is shared. Its affine baseline and noise are unrestricted within Fits. -/
def Admits (good : S → I → Prop) (t x : Fin N → ℝ) (l r m : Fin N)
    (u : I → ℝ) (g : ℝ) (p : I → Fin N → ℝ) : Prop :=
  ∃ s, ∀ i, good s i → Fits t x (p i) (u i * (gap t x l r m / 2)) g

variable (good : S → I → Prop) [∀ s i, Decidable (good s i)]

/-- Keep a weight only if both scenarios require a reliable reading. -/
def both (w : I → ℝ) (s b : S) (i : I) := if good s i ∧ good b i then w i else 0

variable {u w : I → ℝ}

/-- Full trace witnesses attain the lower cost, even with unequal error bars. -/
theorem joint_witness (hl : t l = 0) (hr : t r = 1) (hg : 0 < gap t x l r m)
    (hmax : ∀ i, 0 ≤ gap t x l r i ∧ gap t x l r i ≤ gap t x l r m)
    (hu : ∀ i, 0 ≤ u i) (w : I → ℝ) (s b : S) {d : ℝ} (hd : 0 ≤ d) :
    ∃ p q, Admits good t x l r m u 0 p ∧ Admits good t x l r m u d q ∧
      cost w (recover t x l r m) p q = charge (both good w s b) (fun i => 2 * u i) d := by
  let a := fun i => min (d / 2) (u i)
  have ha (i : I) : 0 ≤ a i := le_min (by linarith) (hu i)
  have ha' (i : I) : a i ≤ u i := min_le_right _ _
  let p := fun i => if good s i then trace t x l r m (a i) else trace t x l r m (d - a i)
  let q := fun i => if good b i then trace t x l r m (d - a i) else p i
  refine ⟨p, q, ⟨s, fun i hi => ?_⟩, ⟨b, fun i hi => ?_⟩, ?_⟩
  · simp only [p, ite_eq_left hi]
    exact trace_fits hmax le_rfl (by rw [sub_zero, abs_of_nonneg (ha i)]; exact ha' i)
  · simp only [q, ite_eq_left hi]
    exact trace_fits hmax hd (abs_le.mpr
      ⟨by linarith only [ha' i], by linarith only [ha i, hu i]⟩)
  · unfold cost charge
    refine sum_congr rfl fun i _ => ?_
    by_cases hs : good s i <;> by_cases hb : good b i <;>
      simp [both, q, p, hs, hb, trace_score hl hr hg]
    left
    rcases le_total (d / 2) (u i) with h | h
    · rw [show a i = d / 2 from min_eq_left h, max_eq_left (by linarith : d - 2 * u i ≤ 0),
        show d - d / 2 - d / 2 = 0 by ring, abs_zero]
    · rw [show a i = u i from min_eq_right h, max_eq_right (by linarith : 0 ≤ d - 2 * u i),
        abs_of_nonneg (by linarith : 0 ≤ d - u i - u i)]
      ring

/-- All admissible reports must pay at least the overlap charge. -/
theorem joint_bound (hl : t l = 0) (hr : t r = 1) (hm : 0 ≤ t m ∧ t m ≤ 1)
    (hg : 0 < gap t x l r m) (hw : ∀ i, 0 ≤ w i) (s b : S)
    {g h : ℝ} {p q : I → Fin N → ℝ}
    (hp : ∀ i, good s i → Fits t x (p i) (u i * (gap t x l r m / 2)) g)
    (hq : ∀ i, good b i → Fits t x (q i) (u i * (gap t x l r m / 2)) h) :
    charge (both good w s b) (fun i => 2 * u i) (h - g) ≤ cost w (recover t x l r m) p q := by
  have bound (i : I) (y : Fin N → ℝ) (z : ℝ)
      (hy : Fits t x y (u i * (gap t x l r m / 2)) z) :
      |recover t x l r m y - z| ≤ u i := by
    have e := recover_guarantees hl hr hm hg y z hy
    rwa [show 2 * (u i * (gap t x l r m / 2)) / gap t x l r m = u i by
      apply (div_eq_iff hg.ne').mpr; ring] at e
  refine sum_le_sum fun i _ => ?_
  unfold both
  split
  · next hi =>
      refine mul_le_mul_of_nonneg_left (max_le (abs_nonneg _) ?_) (hw i)
      linarith only [(abs_le.mp (bound i _ _ (hp i hi.1))).2,
        (abs_le.mp (bound i _ _ (hq i hi.2))).1,
        le_abs_self (recover t x l r m (q i) - recover t x l r m (p i))]
  · rw [zero_mul]
    exact mul_nonneg (hw i) (abs_nonneg _)

/-- A single estimator works on all hidden failure patterns with the prescribed
global stability and error if and only if every pair passes the slope and diameter
tests. With finitely many scenarios there are no continuous tests left. -/
theorem attainable_iff [Nonempty S] (hl : t l = 0) (hr : t r = 1) (hm : 0 ≤ t m ∧ t m ≤ 1)
    (hg : 0 < gap t x l r m)
    (hmax : ∀ i, 0 ≤ gap t x l r i ∧ gap t x l r i ≤ gap t x l r m)
    (hu : ∀ i, 0 ≤ u i) (hw : ∀ i, 0 ≤ w i) {R : ℝ} (hR : 0 ≤ R) :
    (∃ f : (I → Fin N → ℝ) → ℝ, (∀ p q, f q - f p ≤ cost w (recover t x l r m) p q) ∧
      ∀ g ∈ Set.Ici (0 : ℝ), ∀ p, Admits good t x l r m u g p → |f p - g| ≤ R) ↔
    ∀ s b, 1 ≤ ∑ i, both good w s b i ∧
      ∀ i, 2 * u i ≤ 2 * R + charge (both good w s b) (fun j => 2 * u j) (2 * u i) := by
  have hne : ∃ g ∈ Set.Ici (0 : ℝ), ∃ p, Admits good t x l r m u g p := by
    obtain ⟨s⟩ := ‹Nonempty S›
    exact ⟨0, le_rfl, fun _ => trace t x l r m 0, s,
      fun i _ => trace_fits hmax le_rfl (by simpa using hu i)⟩
  have price (s b : S) := charge_iff (w := both good w s b) (D := fun i => 2 * u i)
    (fun i => by unfold both; split; exact hw i; exact le_rfl)
    (fun i => by linarith [hu i]) (B := 2 * R) (by linarith)
  refine (exists_contaminated_estimator_iff (T := fun g => g)
    (c := cost w (recover t x l r m)) (Admits good t x l r m u)
    hne (by simp [cost]) (cost_triangle hw _) (fun _ => R)).trans ?_
  constructor
  · intro H s b
    refine (price s b).mp fun d hd => ?_
    obtain ⟨p, q, hp, hq, hcost⟩ := joint_witness good hl hr hg hmax hu w s b hd
    have e := H 0 le_rfl d hd p q hp hq
    rw [hcost] at e
    linarith
  · rintro H g _ h _ p q ⟨s, hs⟩ ⟨b, hb⟩
    rcases le_total g h with hh | hh
    · linarith only [(price s b).mpr (H s b) _ (sub_nonneg.mpr hh),
        joint_bound good hl hr hm hg hw s b hs hb]
    · have hc : 0 ≤ cost w (recover t x l r m) p q :=
        sum_nonneg fun i _ => mul_nonneg (hw i) (abs_nonneg _)
      linarith

/-- Two reliable instruments with radii one and three and a half-unit sensitivity
cap each require error exactly two. The cap prevents relying solely on the first. -/
theorem half_weight_pair (hl : t l = 0) (hr : t r = 1) (hm : 0 ≤ t m ∧ t m ≤ 1)
    (hg : 0 < gap t x l r m)
    (hmax : ∀ i, 0 ≤ gap t x l r i ∧ gap t x l r i ≤ gap t x l r m)
    {R : ℝ} (hR : 0 ≤ R) :
    (∃ f : (Bool → Fin N → ℝ) → ℝ,
       (∀ p q, f q - f p ≤ cost (fun _ => 1 / 2) (recover t x l r m) p q) ∧
       ∀ g ∈ Set.Ici (0 : ℝ), ∀ p,
         Admits (fun (_ : Unit) (_ : Bool) => True) t x l r m (fun i => if i then 3 else 1) g p →
         |f p - g| ≤ R) ↔ 2 ≤ R := by
  rw [attainable_iff _ hl hr hm hg hmax (by intro i; cases i <;> norm_num) (by intro; norm_num) hR]
  norm_num [both, charge, Fintype.sum_bool, Bool.forall_bool, max_def]
  constructor
  · intro h
    linarith
  · intro h
    constructor <;> linarith

end WaveLib.StableGain
