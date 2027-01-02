/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: 0BSD
Authors: Sven Hardy Benson
-/
module

public import WaveLib.Recovery.WeightedSum

/-! # Choosing between two options from imperfect readings

Two options compete, and the first is better than the second by an unknown amount `g`, which may be
negative. Readings that may be wrong narrow `g` down. A rule sees the readings and gives a share
`p` between `0` and `1` of the whole to the first option. Its regret is what perfect knowledge would
have added: `(1 - p) * g` if `g` is positive, `p * (-g)` if `g` is negative.

* `exists_share_iff`: some rule keeps the regret within `C` if and only if every two states that can
  give the same readings, with gains `a > 0` and `-b < 0`, satisfy `a * b ≤ C * (a + b)`.
* `exists_whole_iff`: a rule that must give everything to one option can do it if and only if
  `a ≤ C` or `b ≤ C` for all such states.
* `share_of_recovers`, `whole_of_recovers`: a procedure that measures the gain within `r` gives a
  rule with regret at most `r / 2` when the whole can be split, and at most `r` when it cannot. The
  splitting rule is the measured gain, rescaled and cut off at `0` and `1`.
* `exists_share_iff_recovers`, `exists_whole_iff_recovers`: when the states known to be possible lie
  symmetrically about one where the options are equally good, nothing better exists. **The least
  worst-case regret is half the best measurement error if the whole can be split, and all of it if
  it cannot.**
* `exists_share_iff_clipped`: a weighted sum of the readings, cut off at `0` and `1`, then does as
  well as any rule.
* `symmetry_needed`: with two lopsided states, splitting saves less than half.

Worst-case regret is L. J. Savage's criterion (1951). The split `a / (a + b)` and its regret
`a * b / (a + b)` are due to C. F. Manski, *Minimax-regret treatment choice with missing outcome
data*, J. Econometrics 139 (2007); see also J. Stoye, *Minimax regret treatment choice with
covariates or with limited validity of experiments*, J. Econometrics 166 (2012). K. Yata, *Optimal
decision rules under partial identification*, arXiv 2111.04926, treats convex sets of states and
readings with random errors. Here the errors are bounded and otherwise arbitrary. -/

@[expose] public section

namespace WaveLib.Recovery

variable {X Y : Type*}

/-- What a share `p` of the first option loses against perfect knowledge, when that option is better
by `g`. -/
def regret (g p : ℝ) : ℝ := max g 0 - p * g

theorem regret_of_nonneg {g : ℝ} (hg : 0 ≤ g) (p : ℝ) : regret g p = (1 - p) * g := by
  rw [regret, max_eq_left hg]
  ring

theorem regret_of_nonpos {g : ℝ} (hg : g ≤ 0) (p : ℝ) : regret g p = p * -g := by
  rw [regret, max_eq_right hg]
  ring

/-- The rule `p` keeps the regret within `C` in every state `x`, for all readings `y` that `x` can
give. -/
def DecidesWithin (R : X → Y → Prop) (g : X → ℝ) (C : ℝ) (p : Y → ℝ) : Prop :=
  ∀ x y, R x y → regret (g x) (p y) ≤ C

/-- **When a split can keep the regret within `C`.** -/
theorem exists_share_iff (R : X → Y → Prop) (g : X → ℝ) {C : ℝ} (hC : 0 ≤ C) :
    (∃ p : Y → ℝ, (∀ y, p y ∈ Set.Icc 0 1) ∧ DecidesWithin R g C p) ↔
      ∀ x z y, R x y → R z y → 0 < g x → g z < 0 → g x * -g z ≤ C * (g x + -g z) := by
  constructor
  · rintro ⟨p, hp, h⟩ x z y hx hz hgx hgz
    have h1 := h x y hx
    have h2 := h z y hz
    rw [regret_of_nonneg hgx.le] at h1
    rw [regret_of_nonpos hgz.le] at h2
    have hz' : 0 < -g z := neg_pos.mpr hgz
    nlinarith only [mul_le_mul_of_nonneg_right h1 hz'.le, mul_le_mul_of_nonneg_right h2 hgx.le]
  · intro h
    let S : Y → Set ℝ := fun y => insert 0 {t | ∃ x, R x y ∧ 0 < g x ∧ t = 1 - C / g x}
    have hS1 : ∀ y, ∀ t ∈ S y, t ≤ 1 := by
      rintro y t (rfl | ⟨x, -, hx, rfl⟩)
      · exact zero_le_one
      · exact sub_le_self _ (div_nonneg hC hx.le)
    have hb : ∀ y, BddAbove (S y) := fun y => ⟨1, hS1 y⟩
    have hn : ∀ y, (S y).Nonempty := fun y => ⟨0, Set.mem_insert _ _⟩
    refine ⟨fun y => sSup (S y), fun y => ⟨le_csSup (hb y) (Set.mem_insert _ _),
      csSup_le (hn y) (hS1 y)⟩, fun x y hx => ?_⟩
    rcases lt_trichotomy (g x) 0 with hg | hg | hg
    · rw [regret_of_nonpos hg.le]
      have hg' : 0 < -g x := neg_pos.mpr hg
      rw [← le_div_iff₀ hg']
      refine csSup_le (hn y) ?_
      rintro t (rfl | ⟨z, hz, hgz, rfl⟩)
      · exact div_nonneg hC hg'.le
      · have := h z x y hz hx hgz hg
        rw [sub_le_iff_le_add, div_add_div _ _ hg'.ne' hgz.ne', le_div_iff₀ (mul_pos hg' hgz)]
        linarith only [this]
    · rw [hg, regret_of_nonneg le_rfl, mul_zero]
      exact hC
    · rw [regret_of_nonneg hg.le, ← le_div_iff₀ hg]
      have := le_csSup (hb y) (Set.mem_insert_of_mem 0 ⟨x, hx, hg, rfl⟩)
      linarith only [this]

/-- **When a rule that cannot split keeps the regret within `C`.** -/
theorem exists_whole_iff (R : X → Y → Prop) (g : X → ℝ) {C : ℝ} (hC : 0 ≤ C) :
    (∃ p : Y → ℝ, (∀ y, p y = 0 ∨ p y = 1) ∧ DecidesWithin R g C p) ↔
      ∀ x z y, R x y → R z y → g x ≤ C ∨ -g z ≤ C := by
  classical
  constructor
  · rintro ⟨p, hp, h⟩ x z y hx hz
    have h1 := h x y hx
    have h2 := h z y hz
    rcases hp y with hy | hy
    · left
      rw [hy, regret, zero_mul, sub_zero] at h1
      exact (le_max_left _ _).trans h1
    · right
      rw [hy, regret, one_mul] at h2
      have := le_max_right (g z) 0
      linarith only [h2, this]
  · intro h
    refine ⟨fun y => if ∃ x, R x y ∧ C < g x then 1 else 0, fun y => ?_, fun x y hx => ?_⟩
    · by_cases hy : ∃ x, R x y ∧ C < g x
      · exact Or.inr (ite_eq_left hy)
      · exact Or.inl (ite_eq_right hy)
    · beta_reduce
      by_cases hy : ∃ z, R z y ∧ C < g z
      · rw [ite_eq_left hy]
        obtain ⟨z, hz, hgz⟩ := hy
        have hx' := (h z x y hz hx).resolve_left (not_le.mpr hgz)
        rcases le_total 0 (g x) with hg | hg
        · rw [regret_of_nonneg hg, sub_self, zero_mul]
          exact hC
        · rw [regret_of_nonpos hg, one_mul]
          exact hx'
      · rw [ite_eq_right hy]
        have hx' : g x ≤ C := not_lt.mp fun hlt => hy ⟨x, hx, hlt⟩
        rw [regret, zero_mul, sub_zero]
        exact max_le hx' hC

/-! ## From a measurement to a decision -/

/-- The share that a measured gain `m`, known within `r`, calls for. -/
noncomputable def share (r m : ℝ) : ℝ := max 0 (min 1 ((m + r) / (2 * r)))

theorem share_mem (r m : ℝ) : share r m ∈ Set.Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- **Splitting by the measured gain loses at most half the measurement error.** -/
theorem regret_share_le {r m g : ℝ} (hr : 0 < r) (h : |m - g| ≤ r) :
    regret g (share r m) ≤ r / 2 := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have h2r : 0 < 2 * r := mul_pos two_pos hr
  rcases le_or_gt m (-r) with hm | hm
  · have hs : share r m = 0 := by
      rw [share, max_eq_left]
      refine (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg ?_ h2r.le)
      linarith only [hm]
    rw [hs, regret, zero_mul, sub_zero]
    exact max_le (by linarith only [h1, hm, hr]) (half_pos hr).le
  rcases le_or_gt r m with hm' | hm'
  · have hs : share r m = 1 := by
      rw [share, min_eq_left, max_eq_right zero_le_one]
      rw [le_div_iff₀ h2r]
      linarith only [hm']
    have hg : 0 ≤ g := by linarith only [h2, hm']
    rw [hs, regret_of_nonneg hg, sub_self, zero_mul]
    exact (half_pos hr).le
  · have h0 : 0 ≤ (m + r) / (2 * r) := div_nonneg (by linarith only [hm]) h2r.le
    have h3 : (m + r) / (2 * r) ≤ 1 := by
      rw [div_le_one h2r]
      linarith only [hm']
    have hs : share r m = (m + r) / (2 * r) := by rw [share, min_eq_right h3, max_eq_right h0]
    rcases le_total 0 g with hg | hg
    · rw [hs, regret_of_nonneg hg]
      calc (1 - (m + r) / (2 * r)) * g ≤ (1 - (m + r) / (2 * r)) * (m + r) :=
            mul_le_mul_of_nonneg_left (by linarith only [h1]) (sub_nonneg.mpr h3)
        _ = (r - m) * (r + m) / (2 * r) := by
            field_simp
            ring
        _ ≤ r / 2 := by
            rw [div_le_iff₀ h2r]
            nlinarith only [sq_nonneg m]
    · rw [hs, regret_of_nonpos hg]
      calc (m + r) / (2 * r) * -g ≤ (m + r) / (2 * r) * (r - m) :=
            mul_le_mul_of_nonneg_left (by linarith only [h2]) h0
        _ = (r - m) * (r + m) / (2 * r) := by ring
        _ ≤ r / 2 := by
            rw [div_le_iff₀ h2r]
            nlinarith only [sq_nonneg m]

/-- Following the sign of the measured gain loses at most the measurement error. -/
theorem regret_sign_le {r m g : ℝ} (h : |m - g| ≤ r) : regret g (if 0 ≤ m then 1 else 0) ≤ r := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have hr : 0 ≤ r := (abs_nonneg _).trans h
  rcases le_or_gt 0 m with hm | hm
  · rw [ite_eq_left hm]
    rcases le_total 0 g with hg | hg
    · rw [regret_of_nonneg hg, sub_self, zero_mul]
      exact hr
    · rw [regret_of_nonpos hg]
      linarith only [h2, hm]
  · rw [ite_eq_right (not_le.mpr hm), regret, zero_mul, sub_zero]
    exact max_le (by linarith only [h1, hm]) hr

section Linear

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {K : Set E} {N : E →ₗ[ℝ] F} {B : Set F} {ℓ : E →ₗ[ℝ] ℝ} {c C r : ℝ}

/-- The readings `y` that a state `x` of `K` can give. -/
def Gives (K : Set E) (N : E →ₗ[ℝ] F) (B : Set F) (x : K) (y : F) : Prop := ∃ e ∈ B, y = N x + e

/-- A procedure that measures `ℓ` within `r` gives a split with regret at most `r / 2`, where the
first option is better by `ℓ x - c`. -/
theorem share_of_recovers (hr : 0 < r) {D : F → ℝ} (hD : RecoversWithin K N B ℓ r D) :
    DecidesWithin (Gives K N B) (fun x => ℓ x - c) (r / 2) fun y => share r (D y - c) := by
  rintro x _ ⟨e, he, rfl⟩
  refine regret_share_le hr ?_
  rw [sub_sub_sub_cancel_right]
  exact hD x x.2 e he

/-- A procedure that measures `ℓ` within `r` gives a rule for the whole with regret at most `r`. -/
theorem whole_of_recovers {D : F → ℝ} (hD : RecoversWithin K N B ℓ r D) :
    DecidesWithin (Gives K N B) (fun x => ℓ x - c) r fun y => if 0 ≤ D y - c then 1 else 0 := by
  rintro x _ ⟨e, he, rfl⟩
  refine regret_sign_le ?_
  rw [sub_sub_sub_cancel_right]
  exact hD x x.2 e he

/-- Two confusable states can be moved to lie evenly about a state where the options are equally
good, without changing their difference. -/
theorem exists_even_pair (hK : Convex ℝ K) {x₀ : E} (hs : ∀ x ∈ K, (2 : ℝ) • x₀ - x ∈ K)
    (hc : ℓ x₀ = c) {t : ℝ} (ht : t ∈ confusion K N B ℓ) :
    ∃ (x z : K) (y : F), Gives K N B x y ∧ Gives K N B z y ∧ ℓ x - c = t / 2 ∧
      ℓ z - c = -(t / 2) := by
  obtain ⟨x, hx, z, hz, e, he, f, hf, hN, rfl⟩ := ht
  have hmem : ∀ u ∈ K, ∀ v ∈ K, x₀ + (1 / 2 : ℝ) • (u - v) ∈ K := by
    intro u hu v hv
    have := hK hu (hs v hv) (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    convert this using 1
    module
  have hNx : N x = N z + f - e := eq_sub_of_add_eq hN
  refine ⟨⟨_, hmem x hx z hz⟩, ⟨_, hmem z hz x hx⟩, N (x₀ + (1 / 2 : ℝ) • (x - z)) + e,
    ⟨e, he, rfl⟩, ⟨f, hf, ?_⟩, ?_, ?_⟩
  · simp only [map_add, map_smul, map_sub, hNx]
    module
  · simp only [map_add, map_smul, map_sub, hc, smul_eq_mul]
    ring
  · simp only [map_add, map_smul, map_sub, hc, smul_eq_mul]
    ring

/-- **The least worst-case regret of a split is half the best measurement error.** -/
theorem exists_share_iff_recovers (hK : Convex ℝ K) (hB : Convex ℝ B) {x₀ : E}
    (hs : ∀ x ∈ K, (2 : ℝ) • x₀ - x ∈ K) (hc : ℓ x₀ = c) (hC : 0 ≤ C) :
    (∃ p : F → ℝ, (∀ y, p y ∈ Set.Icc 0 1) ∧
        DecidesWithin (Gives K N B) (fun x => ℓ x - c) C p) ↔
      ∃ D, RecoversWithin K N B ℓ (2 * C) D := by
  rw [exists_share_iff _ _ hC, exists_recovers_iff_pairs hK N hB]
  constructor
  · intro h t ht
    obtain ⟨x, z, y, hx, hz, hgx, hgz⟩ := exists_even_pair hK hs hc ht
    rcases le_or_gt t 0 with h0 | h0
    · linarith only [h0, hC]
    have := h x z y hx hz (by rw [hgx]; exact half_pos h0)
      (by rw [hgz]; exact neg_neg_of_pos (half_pos h0))
    rw [hgx, hgz, neg_neg] at this
    have h1 : t * (t / 4) ≤ t * C := by linarith only [this]
    linarith only [le_of_mul_le_mul_left h1 h0]
  · rintro h x z _ ⟨e, he, rfl⟩ ⟨f, hf, hN⟩ hgx hgz
    have hd := h _ ⟨x, x.2, z, z.2, e, he, f, hf, hN, rfl⟩
    have hsum : 0 ≤ (ℓ x - c) + -(ℓ z - c) := by linarith only [hgx, hgz]
    have h4 : ((ℓ x - c) + -(ℓ z - c)) * ((ℓ x - c) + -(ℓ z - c)) ≤
        4 * C * ((ℓ x - c) + -(ℓ z - c)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hd]) hsum
    nlinarith only [h4, sq_nonneg ((ℓ x - c) - -(ℓ z - c))]

/-- **If everything must go to one option, the least worst-case regret is the whole measurement
error.** -/
theorem exists_whole_iff_recovers (hK : Convex ℝ K) (hB : Convex ℝ B) {x₀ : E}
    (hs : ∀ x ∈ K, (2 : ℝ) • x₀ - x ∈ K) (hc : ℓ x₀ = c) (hC : 0 ≤ C) :
    (∃ p : F → ℝ, (∀ y, p y = 0 ∨ p y = 1) ∧
        DecidesWithin (Gives K N B) (fun x => ℓ x - c) C p) ↔
      ∃ D, RecoversWithin K N B ℓ C D := by
  constructor
  · rw [exists_whole_iff _ _ hC, exists_recovers_iff_pairs hK N hB]
    intro h t ht
    obtain ⟨x, z, y, hx, hz, hgx, hgz⟩ := exists_even_pair hK hs hc ht
    have := h x z y hx hz
    rw [hgx, hgz, neg_neg, or_self] at this
    linarith only [this]
  · rintro ⟨D, hD⟩
    refine ⟨fun y => if 0 ≤ D y - c then 1 else 0, fun y => ?_, whole_of_recovers hD⟩
    by_cases h : 0 ≤ D y - c
    · exact Or.inr (ite_eq_left h)
    · exact Or.inl (ite_eq_right h)

/-- **A weighted sum of the readings, cut off at `0` and `1`, is as good as any rule.** -/
theorem exists_share_iff_clipped (hK : Convex ℝ K) (hB : Convex ℝ B) {x₀ : E}
    (hs : ∀ x ∈ K, (2 : ℝ) • x₀ - x ∈ K) (hc : ℓ x₀ = c) (hC : 0 < C) :
    (∃ p : F → ℝ, (∀ y, p y ∈ Set.Icc 0 1) ∧
        DecidesWithin (Gives K N B) (fun x => ℓ x - c) C p) ↔
      ∃ (w : F →ₗ[ℝ] ℝ) (b : ℝ),
        DecidesWithin (Gives K N B) (fun x => ℓ x - c) C fun y => max 0 (min 1 (w y + b)) := by
  constructor
  · rw [exists_share_iff_recovers hK hB hs hc hC.le, exists_recovers_iff_affine hK N hB]
    rintro ⟨w, b, hw⟩
    have h := share_of_recovers (c := c) (mul_pos two_pos hC) hw
    rw [mul_div_cancel_left₀ C (two_ne_zero' ℝ)] at h
    refine ⟨(1 / (2 * (2 * C))) • w, (b - c + 2 * C) / (2 * (2 * C)), fun x y hxy => ?_⟩
    have key : ((1 / (2 * (2 * C))) • w) y + (b - c + 2 * C) / (2 * (2 * C)) =
        (w y + b - c + 2 * C) / (2 * (2 * C)) := by
      rw [LinearMap.smul_apply, smul_eq_mul]
      ring
    beta_reduce
    rw [key]
    exact h x y hxy
  · rintro ⟨w, b, h⟩
    exact ⟨_, fun y => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, h⟩

end Linear

/-- Symmetry matters: of two states with gains `3` and `-1` that no reading tells apart, the best
measurement is off by `2`, yet a split loses at most `3 / 4`, and a rule for the whole at most
`1`. -/
theorem symmetry_needed :
    (∃ p : Unit → ℝ, (∀ y, p y ∈ Set.Icc 0 1) ∧
        DecidesWithin (fun _ _ => True) (fun b : Bool => if b then (3 : ℝ) else -1) (3 / 4) p) ∧
      (∃ p : Unit → ℝ, (∀ y, p y = 0 ∨ p y = 1) ∧
        DecidesWithin (fun _ _ => True) (fun b : Bool => if b then (3 : ℝ) else -1) 1 p) ∧
      ∀ m : ℝ, 2 ≤ max |m - 3| |m - -1| := by
  refine ⟨⟨fun _ => 3 / 4, fun _ => by norm_num, ?_⟩, ⟨fun _ => 1, fun _ => Or.inr rfl, ?_⟩,
    fun m => ?_⟩
  · rintro (_ | _) _ _ <;> norm_num [regret]
  · rintro (_ | _) _ _ <;> norm_num [regret]
  · by_contra! h
    obtain ⟨h1, h2⟩ := max_lt_iff.mp h
    linarith only [(abs_lt.mp h1).1, (abs_lt.mp h2).2]

end WaveLib.Recovery
