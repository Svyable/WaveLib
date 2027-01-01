-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.WaterIrrigation
public import MathFinLib.Markets.Execution.CriticalTransactionCostNonconvex
public import MathFinLib.Markets.Execution.MarketImpactGame
public import MathFinLib.Markets.Execution.ObizhaevaWang

/-!
# Farms that share one well

Several farms pump from the same well on the same dates. Each volume lowers the water level for
everybody, and the level recovers over time. A farm that pumps early lifts its water from a higher
level and leaves a lower one to the others. This module finds the plans that no farm wants to leave
on its own, and says how much friction in the pipes makes them plans that only pump.

* `farmEnergy_eq`: a farm's pumping energy is the cost of a trader in the market impact game.
* `isStablePlan_iff`: there is exactly one stable plan, for any needs of the farms.
* `pumps_only_iff`: for `m ≥ 2` farms with equal needs and exponential recovery, the stable plans
  pump on every date of every schedule exactly if the friction head per volume is at least
  `(m - 1) / 4` of the drawdown per volume.
* `two_farms`, `two_farms_with_friction`: two farms and three days, without and with this friction.

Volumes may be negative in the model: a farm may put water back and is credited its energy. No pump
does this. A negative entry says that the limit to pumping changes the plans, not that a farm would
recharge the well. Where the stable plan only pumps it is also stable among the farms that can only
pump (`isMinOn_pumping`).

Drawdown is linear in the volumes, the recovery curve, the rest level and the needs are known, and
farms that pump on the same date bear half of each other's drawdown. The theorems on the game are
`MathFinLib.Propagator`.
-/

@[expose] public section

open Finset AgriLib.WaterIrrigation MathFinLib.Propagator

namespace AgriLib.SharedWell

noncomputable section

variable {n m : ℕ} {G : ℝ → ℝ} {ρ g e H b a κ V : ℝ} {t : Fin n → ℝ}

/-- The head against which a farm pumps on a date: the rest depth, the drawdown left by all earlier
pumping, half the drawdown of the day, and friction in proportion to the farm's own volume. -/
def liftHead (H b : ℝ) (G : ℝ → ℝ) (t others own : Fin n → ℝ) (i : Fin n) : ℝ :=
  H + impact G t (own + others) (t i) + G 0 * (own i + others i) / 2 + b * own i

/-- The pumping energy of a farm over all dates, given what the other farms pump in total. -/
def farmEnergy (ρ g e H b : ℝ) (G : ℝ → ℝ) (t others own : Fin n → ℝ) : ℝ :=
  ∑ i, pumpEnergy ρ g (own i) (liftHead H b G t others own i) e

/-- A plan is stable if every farm covers its need and none can save energy by moving its pumping
between the dates while the others keep to theirs. -/
def IsStablePlan (ρ g e H b : ℝ) (G : ℝ → ℝ) (t : Fin n → ℝ) (need : Fin m → ℝ)
    (x : Fin m → Fin n → ℝ) : Prop :=
  ∀ k, ∑ i, x k i = need k ∧
    IsMinOn (farmEnergy ρ g e H b G t (∑ l ∈ univ.erase k, x l)) {y | ∑ i, y i = need k} (x k)

/-- The water level falls by `a` per volume and recovers at the rate `κ`. -/
def recovery (a κ s : ℝ) : ℝ := a * Real.exp (-κ * s)

/-- Lifting the need from the rest level costs the same under every plan. The rest is the cost of a
trader whose orders are the volumes, whose impact is the drawdown and whose transaction cost is the
friction. -/
theorem farmEnergy_eq (others own : Fin n → ℝ) : farmEnergy ρ g e H b G t others own =
    ρ * g / e * (H * ∑ i, own i + gameCost G b t others own) := by
  simp only [farmEnergy, pumpEnergy, liftHead, gameCost, mul_add, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem isStablePlan_iff_isNashEquilibrium (hρ : 0 < ρ) (hg : 0 < g) (he : 0 < e)
    {need : Fin m → ℝ} {x : Fin m → Fin n → ℝ} :
    IsStablePlan ρ g e H b G t need x ↔ IsNashEquilibrium G b t need x := by
  have hc : 0 < ρ * g / e := div_pos (mul_pos hρ hg) he
  refine forall_congr' fun k => and_congr_right fun hk => ?_
  simp only [isMinOn_iff, Set.mem_ofPred_eq]
  refine forall₂_congr fun y hy => ?_
  rw [farmEnergy_eq, farmEnergy_eq, hk, hy, mul_le_mul_iff_right₀ hc, add_le_add_iff_left]

/-- **There is exactly one stable plan.** Each farm spreads the mean need over the dates in the
fractions for `m` farms, and the difference between its own and the mean need in the fractions for
needs of total zero. -/
theorem isStablePlan_iff (hρ : 0 < ρ) (hg : 0 < g) (he : 0 < e) (hb : 0 ≤ b) (ht : StrictMono t)
    (hn : 0 < n) (hG : (propagatorMatrix G t).PosDef) {need : Fin m → ℝ}
    {x : Fin m → Fin n → ℝ} : IsStablePlan ρ g e H b G t need x ↔ ∀ k, x k =
      ((∑ l, need l) / m) • equilibriumFractions G b m t +
        (need k - (∑ l, need l) / m) • equilibriumFractions G b 0 t :=
  (isStablePlan_iff_isNashEquilibrium hρ hg he).trans (isNashEquilibrium_iff ht hn hG hb)

/-- A stable plan that only pumps is stable among the plans that only pump. -/
theorem isMinOn_pumping {need : Fin m → ℝ} {x : Fin m → Fin n → ℝ}
    (hx : IsStablePlan ρ g e H b G t need x) (k : Fin m) :
    IsMinOn (farmEnergy ρ g e H b G t (∑ l ∈ univ.erase k, x l))
      {y | ∑ i, y i = need k ∧ ∀ i, 0 ≤ y i} (x k) :=
  (hx k).2.of_subset fun _ hy => hy.1

theorem recovery_zero : recovery a κ 0 = a := by simp [recovery]

theorem posDef_recovery (ha : 0 < a) (hκ : 0 < κ) (n : ℕ) (t : Fin n → ℝ)
    (ht : Function.Injective t) : (propagatorMatrix (recovery a κ) t).PosDef := by
  have h : propagatorMatrix (recovery a κ) t =
      a • propagatorMatrix (fun s => Real.exp (-κ * s)) t := by
    ext i j
    simp [propagatorMatrix, recovery]
  rw [h]
  exact (posDef_propagatorMatrix_exp hκ t ht).smul ha

/-- With enough friction every farm pumps on every date. -/
theorem pos_of_friction (hρ : 0 < ρ) (hg : 0 < g) (he : 0 < e) (hm : 2 ≤ m) (ha : 0 < a)
    (hκ : 0 < κ) (hb : ((m : ℝ) - 1) / 4 * a ≤ b) (hV : 0 < V) (ht : StrictMono t)
    {x : Fin m → Fin n → ℝ}
    (hx : IsStablePlan ρ g e H b (recovery a κ) t (fun _ => V) x) (k : Fin m) (i : Fin n) :
    0 < x k i := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hb0 : 0 ≤ b := (mul_nonneg (by linarith) ha.le).trans hb
  rw [isStablePlan_iff_isNashEquilibrium hρ hg he, isNashEquilibrium_const_iff ht i.pos
    (posDef_recovery ha hκ n t ht.injective) hb0] at hx
  rw [hx k]
  refine mul_pos hV (equilibriumFractions_pos_of_slow (g := fun _ => a) (lam := 0)
    (posDef_recovery ha hκ) hκ (by linarith) le_rfl (by linarith) (fun s _ => mul_comm _ _)
    (fun s h _ _ => by simp) (by rwa [recovery_zero]) ht i)

/-- With less friction some schedule has a date on which every farm would put water back. -/
theorem exists_neg_of_friction_lt (hρ : 0 < ρ) (hg : 0 < g) (he : 0 < e) (hm : 2 ≤ m)
    (ha : 0 < a) (hκ : 0 < κ) (hb0 : 0 ≤ b) (hb : b < ((m : ℝ) - 1) / 4 * a) (hV : 0 < V) :
    ∃ (n : ℕ) (t : Fin n → ℝ), StrictMono t ∧ (∀ i, 0 ≤ t i) ∧
      ∃ (x : Fin m → Fin n → ℝ) (i : Fin n),
        IsStablePlan ρ g e H b (recovery a κ) t (fun _ => V) x ∧ ∀ k, x k i < 0 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hcont : Continuous (recovery a κ) := by unfold recovery; fun_prop
  obtain ⟨n, t, ht, ht0, y, hy, i, hi⟩ := MathFinLib.FlatDecay.hasNegativeEntry_of_lt
    (G := recovery a κ) (p := m) (r := 1) (D := ((m : ℝ) + 1) / 2 * recovery a κ 0 + 2 * b)
    hcont.continuousOn (by rwa [recovery_zero]) zero_le_one (by linarith)
    (by linarith) (by rw [recovery_zero]; linarith)
  have hG := posDef_recovery ha hκ n t ht.injective
  obtain ⟨hdet, hsum⟩ := isUnit_det_impactGameMatrix hG hb0 (by linarith : (0 : ℝ) ≤ m)
  rw [← impactGameMatrix_eq_weightedMatrix] at hy
  have h1 : equilibriumFractions (recovery a κ) b m t i < 0 := by
    rw [equilibriumFractions, MathFinLib.FlatDecay.inv_mulVec_one_eq hdet hy]
    exact div_neg_of_neg_of_pos hi (hsum y (by rintro rfl; simp at hi) hy)
  refine ⟨n, t, ht, ht0, fun _ => V • equilibriumFractions (recovery a κ) b m t, i, ?_,
    fun _ => mul_neg_of_pos_of_neg hV h1⟩
  rw [isStablePlan_iff_isNashEquilibrium hρ hg he, isNashEquilibrium_const_iff ht i.pos hG hb0]
  exact fun _ => rfl

/-- **How much friction keeps all farms pumping.** For `m ≥ 2` farms with equal needs, every stable
plan on every schedule only pumps if and only if the friction head per volume is at least
`(m - 1) / 4` of the drawdown per volume. The rate of recovery does not matter. -/
theorem pumps_only_iff (hρ : 0 < ρ) (hg : 0 < g) (he : 0 < e) (hm : 2 ≤ m) (ha : 0 < a)
    (hκ : 0 < κ) (hb0 : 0 ≤ b) (hV : 0 < V) :
    (∀ (n : ℕ) (t : Fin n → ℝ) (x : Fin m → Fin n → ℝ), StrictMono t → (∀ i, 0 ≤ t i) →
      IsStablePlan ρ g e H b (recovery a κ) t (fun _ => V) x → ∀ k i, 0 ≤ x k i) ↔
      ((m : ℝ) - 1) / 4 * a ≤ b := by
  constructor
  · intro h
    by_contra hb
    obtain ⟨n, t, ht, ht0, x, i, hx, hneg⟩ :=
      exists_neg_of_friction_lt (H := H) hρ hg he hm ha hκ hb0 (not_le.1 hb) hV
    exact (hneg ⟨0, by omega⟩).not_ge (h n t x ht ht0 hx ⟨0, by omega⟩ i)
  · exact fun hb n t x ht _ hx k i => (pos_of_friction hρ hg he hm ha hκ hb hV ht hx k i).le

/-! ### Two farms and three days -/

/-- The level recovers a quarter of the drawdown in a day. -/
def quarterADay : ℝ := Real.log (4 / 3)

theorem quarterADay_pos : 0 < quarterADay := Real.log_pos (by norm_num)

theorem recovery_one : recovery 1 quarterADay 1 = 3 / 4 := by
  rw [recovery, quarterADay, one_mul, mul_one, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

theorem recovery_two : recovery 1 quarterADay 2 = 9 / 16 := by
  have h := recovery_one
  rw [recovery, one_mul, mul_one] at h
  rw [recovery, one_mul, mul_two, Real.exp_add, h]
  norm_num

theorem gameMatrix_three_days (b : ℝ) :
    impactGameMatrix (recovery 1 quarterADay) b 2 ![0, 1, 2] =
      !![3 / 2 + 2 * b, 3 / 4, 9 / 16; 3 / 2, 3 / 2 + 2 * b, 3 / 4;
        9 / 8, 3 / 2, 3 / 2 + 2 * b] := by
  have h0 : recovery 1 quarterADay 0 = 1 := recovery_zero
  rw [impactGameMatrix_eq_weightedMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [MathFinLib.FlatDecay.weightedMatrix, h0, recovery_one, recovery_two]

theorem strictMono_three_days : StrictMono (![0, 1, 2] : Fin 3 → ℝ) :=
  Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> norm_num

/-- Two farms need 1100 volumes each and there is no friction. In the only stable plan each pumps
800, puts 100 back on the second day and pumps 400 on the third. -/
theorem two_farms (hρ : 0 < ρ) (hg : 0 < g) (he : 0 < e) {x : Fin 2 → Fin 3 → ℝ} :
    IsStablePlan ρ g e H 0 (recovery 1 quarterADay) ![0, 1, 2] (fun _ => 1100) x ↔
      ∀ k, x k = ![800, -100, 400] := by
  have h : equilibriumFractions (recovery 1 quarterADay) 0 2 ![0, 1, 2] =
      ![8 / 11, -1 / 11, 4 / 11] := by
    refine equilibriumFractions_eq_of_mulVec (k := 27 / 22) ?_ ?_ ?_
    · rw [gameMatrix_three_days, Matrix.det_fin_three, isUnit_iff_ne_zero]
      norm_num
    · rw [gameMatrix_three_days]
      ext i
      fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · norm_num [Fin.sum_univ_three]
  rw [isStablePlan_iff_isNashEquilibrium hρ hg he, isNashEquilibrium_const_iff
    strictMono_three_days three_pos
    (posDef_recovery one_pos quarterADay_pos 3 _ strictMono_three_days.injective) le_rfl,
    Nat.cast_ofNat, h]
  refine forall_congr' fun k => ?_
  rw [show (1100 : ℝ) • (![8 / 11, -1 / 11, 4 / 11] : Fin 3 → ℝ) = ![800, -100, 400] by
    ext i; fin_cases i <;> norm_num]

/-- With a friction head of a quarter of the drawdown, the least that `pumps_only_iff` allows for
two farms, and a need of 1500 each, both pump on all three days: 848, 284 and 368. -/
theorem two_farms_with_friction (hρ : 0 < ρ) (hg : 0 < g) (he : 0 < e) {x : Fin 2 → Fin 3 → ℝ} :
    IsStablePlan ρ g e H (1 / 4) (recovery 1 quarterADay) ![0, 1, 2] (fun _ => 1500) x ↔
      ∀ k, x k = ![848, 284, 368] := by
  have h : equilibriumFractions (recovery 1 quarterADay) (1 / 4) 2 ![0, 1, 2] =
      ![212 / 375, 71 / 375, 92 / 375] := by
    refine equilibriumFractions_eq_of_mulVec (k := 529 / 375) ?_ ?_ ?_
    · rw [gameMatrix_three_days, Matrix.det_fin_three, isUnit_iff_ne_zero]
      norm_num
    · rw [gameMatrix_three_days]
      ext i
      fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · norm_num [Fin.sum_univ_three]
  rw [isStablePlan_iff_isNashEquilibrium hρ hg he, isNashEquilibrium_const_iff
    strictMono_three_days three_pos
    (posDef_recovery one_pos quarterADay_pos 3 _ strictMono_three_days.injective) (by norm_num),
    Nat.cast_ofNat, h]
  refine forall_congr' fun k => ?_
  rw [show (1500 : ℝ) • (![212 / 375, 71 / 375, 92 / 375] : Fin 3 → ℝ) = ![848, 284, 368] by
    ext i; fin_cases i <;> norm_num]

end

end AgriLib.SharedWell
