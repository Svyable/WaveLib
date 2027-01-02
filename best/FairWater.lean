-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.YieldResponse
public import EnergyLib.Planning.FairShares
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# What sharing canal water fairly costs in harvest

Farms share canal sections that cannot carry all the water they want. Giving the water to the
largest total harvest can leave the farms at the tail with nothing. A delivery is *proportionally
fair* when no other one raises the sum of relative changes in harvest.

`a l j` is the water that must pass section `l` for each unit that reaches farm `j`, seepage
included, `F l` is what section `l` can carry, `demand j` is the water at which farm `j` has its
full harvest, and `n` is the number of farms.

* `exists_fair_delivery`: if harvests respond to water with diminishing returns and each farm could
  be served in full alone, some delivery is proportionally fair in harvests. Every farm keeps at
  least one `n`-th of its full harvest, and the total is at least `(2√(∑ full / L) - 1) / n` of any
  other delivery's, where no full harvest exceeds `L`.
* `waterResponse_limitingFactor`: the limiting-factor yield of `AgriLib.Yield` qualifies.
* `four_equal_farms`: four farms with equal full harvests keep at least three quarters of the
  largest total. `three_quarters_attained`: on one canal that loses half the water sent to its two
  tail farms, exactly three quarters.
* `no_fair_delivery_with_startup`: diminishing returns are needed. For crops that yield nothing
  below half their demand there may be no proportionally fair delivery at all.

The comparison is `EnergyLib.FairShares`, which formalizes results of Bertsimas, Farias and
Trichakis (2011). Responses, seepage and section limits are taken as known; timing, water rights and
prices are left out.
-/

@[expose] public section

open scoped BigOperators

open AgriLib.Yield EnergyLib.FairShares

namespace AgriLib.FairWater

noncomputable section

/-- The harvest `f` of a farm as its water goes from none to its demand `d`: diminishing returns,
no jumps, and the full harvest `f d` is positive and the largest. -/
structure WaterResponse (f : ℝ → ℝ) (d : ℝ) : Prop where
  demand_pos : 0 < d
  concave : ConcaveOn ℝ (Set.Icc 0 d) f
  continuous : ContinuousOn f (Set.Icc 0 d)
  dry_nonneg : 0 ≤ f 0
  full_pos : 0 < f d
  le_full : ∀ w ∈ Set.Icc 0 d, f w ≤ f d

theorem WaterResponse.nonneg {f : ℝ → ℝ} {d w : ℝ} (h : WaterResponse f d)
    (hw : w ∈ Set.Icc 0 d) : 0 ≤ f w :=
  (le_min h.dry_nonneg h.full_pos.le).trans (h.concave.min_le_of_mem_Icc
    (Set.left_mem_Icc.2 h.demand_pos.le) (Set.right_mem_Icc.2 h.demand_pos.le) hw)

variable {ι κ : Type*} [Fintype ι]

/-- Harvests that some delivery supports. A farm may harvest less than its water allows. -/
def Harvests (a : κ → ι → ℝ) (F : κ → ℝ) (demand : ι → ℝ) (yield : ι → ℝ → ℝ) :
    Set (ι → ℝ) :=
  {y | ∃ w ∈ Deliverable a F demand, ∀ j, 0 ≤ y j ∧ y j ≤ yield j (w j)}

variable {a : κ → ι → ℝ} {F : κ → ℝ} {demand : ι → ℝ} {yield : ι → ℝ → ℝ} {L : ℝ}

/-- What the delivered water can grow is one of the harvests. -/
theorem yield_mem_harvests (h : ∀ j, WaterResponse (yield j) (demand j)) {w : ι → ℝ}
    (hw : w ∈ Deliverable a F demand) : (fun j => yield j (w j)) ∈ Harvests a F demand yield :=
  ⟨w, hw, fun j => ⟨(h j).nonneg (hw.1 j), le_rfl⟩⟩

theorem convex_harvests (h : ∀ j, WaterResponse (yield j) (demand j)) :
    Convex ℝ (Harvests a F demand yield) := by
  rintro y ⟨w, hw, hy⟩ z ⟨v, hv, hz⟩ s t hs ht hst
  refine ⟨s • w + t • v, convex_deliverable hw hv hs ht hst, fun j => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg hs (hy j).1) (mul_nonneg ht (hz j).1), ?_⟩
  refine (add_le_add (mul_le_mul_of_nonneg_left (hy j).2 hs)
    (mul_le_mul_of_nonneg_left (hz j).2 ht)).trans ?_
  simpa only [smul_eq_mul] using (h j).concave.2 (hw.1 j) (hv.1 j) hs ht hst

theorem isCompact_harvests (h : ∀ j, WaterResponse (yield j) (demand j)) :
    IsCompact (Harvests a F demand yield) := by
  have hbox : IsCompact (Set.univ.pi fun _ : ι => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hcont : ContinuousOn (fun p : (ι → ℝ) × (ι → ℝ) => fun j => p.2 j * yield j (p.1 j))
      (Deliverable a F demand ×ˢ Set.univ.pi fun _ : ι => Set.Icc (0 : ℝ) 1) := by
    refine continuousOn_pi.2 fun j => ContinuousOn.mul ?_ ?_
    · exact ((continuous_apply j).comp continuous_snd).continuousOn
    · exact (h j).continuous.comp ((continuous_apply j).comp continuous_fst).continuousOn
        fun p hp => hp.1.1 j
  convert (isCompact_deliverable.prod hbox).image_of_continuousOn hcont using 1
  ext y
  constructor
  · rintro ⟨w, hw, hy⟩
    have h0 : ∀ j, 0 ≤ yield j (w j) := fun j => (h j).nonneg (hw.1 j)
    refine ⟨(w, fun j => y j / yield j (w j)), ⟨hw, fun j _ => ?_⟩, funext fun j => ?_⟩
    · exact ⟨div_nonneg (hy j).1 (h0 j), div_le_one_of_le₀ (hy j).2 (h0 j)⟩
    · rcases (h0 j).eq_or_lt with h₁ | h₁
      · have h₂ : y j = 0 := le_antisymm (h₁ ▸ (hy j).2) (hy j).1
        simp [h₂]
      · exact div_mul_cancel₀ _ h₁.ne'
  · rintro ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩
    refine ⟨w, hw, fun j => ?_⟩
    have h0 := (h j).nonneg (hw.1 j)
    have ht' := ht j (Set.mem_univ j)
    exact ⟨mul_nonneg ht'.1 h0, mul_le_of_le_one_left h0 ht'.2⟩

/-- A proportionally fair harvest uses all the water it is given. -/
theorem eq_yield_of_fair (h : ∀ j, WaterResponse (yield j) (demand j)) {z w : ι → ℝ}
    (hz : IsProportionallyFair (Harvests a F demand yield) z) (hw : w ∈ Deliverable a F demand)
    (hzw : ∀ j, z j ≤ yield j (w j)) : z = fun j => yield j (w j) := by
  by_contra hne
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have hlt : ∑ _j : ι, (1 : ℝ) < ∑ j, yield j (w j) / z j :=
    Finset.sum_lt_sum (fun j _ => (one_le_div (hz.2.1 j)).2 (hzw j))
      ⟨i, Finset.mem_univ i, (one_lt_div (hz.2.1 i)).2 ((hzw i).lt_of_ne hi)⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hlt
  exact absurd (hz.2.2 _ (yield_mem_harvests h hw)) hlt.not_ge

/-- **Fair canal water.** If each farm could be served in full alone, some delivery is
proportionally fair in harvests. It leaves every farm at least one `n`-th of its full harvest and
the total at least `(2√(∑ full / L) - 1) / n` of any other delivery's. -/
theorem exists_fair_delivery [Nonempty ι] (h : ∀ j, WaterResponse (yield j) (demand j))
    (hL : ∀ j, yield j (demand j) ≤ L) (halone : ∀ l j, a l j * demand j ≤ F l) :
    ∃ w ∈ Deliverable a F demand,
      IsProportionallyFair (Harvests a F demand yield) (fun j => yield j (w j)) ∧
      (∀ j, yield j (demand j) / Fintype.card ι ≤ yield j (w j)) ∧
      ∀ v ∈ Deliverable a F demand,
        (2 * √((∑ j, yield j (demand j)) / L) - 1) / Fintype.card ι * ∑ j, yield j (v j) ≤
          ∑ j, yield j (w j) := by
  classical
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have h0 : ∀ y ∈ Harvests a F demand yield, ∀ j, 0 ≤ y j := fun y ⟨_, _, hy⟩ j => (hy j).1
  have hM : ∀ y ∈ Harvests a F demand yield, ∀ j, y j ≤ yield j (demand j) :=
    fun y ⟨w, hw, hy⟩ j => (hy j).2.trans ((h j).le_full _ (hw.1 j))
  have hatt : ∀ j, ∃ y ∈ Harvests a F demand yield, y j = yield j (demand j) := fun j =>
    ⟨_, yield_mem_harvests h (single_mem_deliverable (fun i => (h i).demand_pos) halone j), by
      simp⟩
  choose y hy hyj using hatt
  have hstart : ∃ u ∈ Harvests a F demand yield, ∀ j, 0 < u j := by
    refine ⟨∑ i, (Fintype.card ι : ℝ)⁻¹ • y i, (convex_harvests h).sum_mem
      (fun i _ => (inv_pos.2 hn).le) ?_ fun i _ => hy i, fun j => ?_⟩
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']
    · rw [Finset.sum_apply]
      refine Finset.sum_pos' (fun i _ => mul_nonneg (inv_pos.2 hn).le (h0 _ (hy i) j))
        ⟨j, Finset.mem_univ j, mul_pos (inv_pos.2 hn) ?_⟩
      exact hyj j ▸ (h j).full_pos
  obtain ⟨z, hz⟩ := exists_isProportionallyFair (isCompact_harvests h) (convex_harvests h) h0 hstart
  obtain ⟨w, hw, hzw⟩ := hz.1
  have hzeq := eq_yield_of_fair h hz hw fun j => (hzw j).2
  subst hzeq
  refine ⟨w, hw, hz, fun j => ?_, fun v hv =>
    hz.total_ge h0 hM (fun j => ⟨y j, hy j, hyj j⟩) hL
      ((h (Classical.arbitrary ι)).full_pos.trans_le (hL _)) (yield_mem_harvests h hv)⟩
  rw [div_le_iff₀ hn, mul_comm, ← hyj j]
  exact hz.best_le h0 (hy j) j

/-- Four farms with equal full harvests keep at least three quarters of the largest total. -/
theorem four_equal_farms (hcard : Fintype.card ι = 4) {c : ℝ}
    (h : ∀ j, WaterResponse (yield j) (demand j)) (hfull : ∀ j, yield j (demand j) = c)
    (halone : ∀ l j, a l j * demand j ≤ F l) :
    ∃ w ∈ Deliverable a F demand,
      IsProportionallyFair (Harvests a F demand yield) (fun j => yield j (w j)) ∧
      (∀ j, c / 4 ≤ yield j (w j)) ∧
      ∀ v ∈ Deliverable a F demand, 3 / 4 * ∑ j, yield j (v j) ≤ ∑ j, yield j (w j) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hc : 0 < c := hfull (Classical.arbitrary ι) ▸ (h _).full_pos
  obtain ⟨w, hw, hz, h₁, h₂⟩ := exists_fair_delivery h (fun j => (hfull j).le) halone
  refine ⟨w, hw, hz, fun j => by simpa [hcard, hfull] using h₁ j, fun v hv => ?_⟩
  have h₃ := h₂ v hv
  have hs : √((∑ j, yield j (demand j)) / c) = 2 := by
    simp only [hfull]
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_div_assoc, div_self hc.ne',
      show ((4 : ℕ) : ℝ) * 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hs, hcard] at h₃
  norm_num at h₃
  exact h₃

/-! ### Limiting-factor yields -/

/-- The limiting-factor yield, when each unit of water supports `s` of yield: it grows with water
until the potential `p` or the nutrients `n` stop it. -/
theorem waterResponse_limitingFactor {p s n : ℝ} (hp : 0 < p) (hs : 0 < s) (hn : 0 < n) :
    WaterResponse (fun w => limitingFactorYield p (s * w) n) (min p n / s) := by
  have hpn : 0 < min p n := lt_min hp hn
  have hfull : limitingFactorYield p (s * (min p n / s)) n = min p n := by
    rw [limitingFactorYield, mul_div_cancel₀ _ hs.ne', min_eq_left (min_le_right p n),
      min_eq_right (min_le_left p n)]
  refine ⟨div_pos hpn hs, ?_, ?_, ?_, ?_, fun w _ => ?_⟩
  · have hlin : ConcaveOn ℝ (Set.Icc 0 (min p n / s)) fun w : ℝ => s * w := by
      refine ⟨convex_Icc _ _, fun x _ y _ b c _ _ _ => le_of_eq ?_⟩
      simp only [smul_eq_mul]
      ring
    exact (concaveOn_const p (convex_Icc _ _)).inf
      (hlin.inf (concaveOn_const n (convex_Icc _ _)))
  · exact (continuous_const.min ((continuous_const.mul continuous_id).min
      continuous_const)).continuousOn
  · simp [limitingFactorYield, hp.le, hn.le]
  · change 0 < limitingFactorYield p (s * (min p n / s)) n
    rw [hfull]
    exact hpn
  · change limitingFactorYield p (s * w) n ≤ limitingFactorYield p (s * (min p n / s)) n
    rw [hfull, limitingFactorYield]
    exact min_le_min le_rfl (min_le_right _ _)

/-- One canal that carries 2, two farms at its head and two at its tail. Half of the water sent to
the tail seeps away, so each unit there takes 2. -/
def tailLoad (_ : Unit) : Fin 4 → ℝ := ![1, 1, 2, 2]

/-- Every farm could harvest 1 with one unit of water. -/
def unitYield (_ : Fin 4) (w : ℝ) : ℝ := limitingFactorYield 1 (1 * w) 1

/-- **Three quarters is attained.** Fair delivery gives the head farms half and the tail farms a
quarter of their demand and harvests `3 / 2`; serving only the head farms harvests `2`. -/
theorem three_quarters_attained :
    IsProportionallyFair (Harvests tailLoad (fun _ => 2) (fun _ => 1) unitYield)
        (fun j => unitYield j ((![1 / 2, 1 / 2, 1 / 4, 1 / 4] : Fin 4 → ℝ) j)) ∧
      ∑ j, unitYield j ((![1 / 2, 1 / 2, 1 / 4, 1 / 4] : Fin 4 → ℝ) j) = 3 / 2 ∧
      ∃ v ∈ Deliverable tailLoad (fun _ => 2) (fun _ => 1), ∑ j, unitYield j (v j) = 2 := by
  have hy : ∀ (j : Fin 4) {w : ℝ}, w ≤ 1 → unitYield j w = w := fun j w hw => by
    rw [unitYield, limitingFactorYield, one_mul, min_eq_left hw, min_eq_right hw]
  have hresp : ∀ j : Fin 4, WaterResponse (unitYield j) 1 := fun j => by
    simpa using waterResponse_limitingFactor one_pos one_pos one_pos
  have hw : (![1 / 2, 1 / 2, 1 / 4, 1 / 4] : Fin 4 → ℝ) ∈
      Deliverable tailLoad (fun _ => 2) (fun _ => 1) := by
    refine ⟨fun j => ?_, fun _ => ?_⟩
    · fin_cases j <;> norm_num
    · norm_num [tailLoad, Fin.sum_univ_four]
  have hv : (![1, 1, 0, 0] : Fin 4 → ℝ) ∈ Deliverable tailLoad (fun _ => 2) (fun _ => 1) := by
    refine ⟨fun j => ?_, fun _ => ?_⟩
    · fin_cases j <;> norm_num
    · norm_num [tailLoad, Fin.sum_univ_four]
  have hval : (fun j => unitYield j ((![1 / 2, 1 / 2, 1 / 4, 1 / 4] : Fin 4 → ℝ) j)) =
      ![1 / 2, 1 / 2, 1 / 4, 1 / 4] := funext fun j => hy j (hw.1 j).2
  refine ⟨⟨yield_mem_harvests hresp hw, ?_, ?_⟩, ?_, ![1, 1, 0, 0], hv, ?_⟩
  · rw [hval]
    intro j
    fin_cases j <;> norm_num
  · rw [hval]
    rintro u ⟨v, hv, huv⟩
    have hu : ∀ j, u j ≤ v j := fun j => (huv j).2.trans_eq (hy j (hv.1 j).2)
    have hs := hv.2 ()
    simp only [tailLoad, Fin.sum_univ_four, Matrix.cons_val] at hs
    simp only [Fin.sum_univ_four, Matrix.cons_val, Fintype.card_fin]
    norm_num
    linarith [hu 0, hu 1, hu 2, hu 3]
  · rw [hval]
    norm_num [Fin.sum_univ_four]
  · rw [Finset.sum_congr rfl fun j _ => hy j (hv.1 j).2]
    norm_num [Fin.sum_univ_four]

/-- **Diminishing returns are needed.** Two crops that yield nothing below half their demand share
water for one of them: no harvest is proportionally fair, because never both can grow. -/
theorem no_fair_delivery_with_startup :
    ¬ ∃ z, IsProportionallyFair (Harvests (fun (_ : Unit) (_ : Fin 2) => (1 : ℝ)) (fun _ => 1)
      (fun _ => 1) fun _ w => max 0 (2 * w - 1)) z := by
  rintro ⟨z, ⟨w, hw, hzw⟩, hpos, -⟩
  have hgrow : ∀ j, 1 / 2 < w j := fun j => by
    rcases lt_max_iff.1 ((hpos j).trans_le (hzw j).2) with h | h
    · exact absurd h (lt_irrefl _)
    · linarith
  have hs := hw.2 ()
  simp only [Fin.sum_univ_two] at hs
  linarith [hgrow 0, hgrow 1]

end

end AgriLib.FairWater
