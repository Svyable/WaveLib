/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: 0BSD
Authors: Sven Hardy Benson
-/
module

public import WaveLib.Sampling.SlipRate
public import WaveLib.Sampling.UnwrapNetwork

/-! # The exact error of unwrapping over a network

`WaveLib.Sampling.UnwrapNetwork` gives the best worst-case error for a difference `x u - x v` when
reliable edges join `u` to `v`, and a lower bound otherwise. This file gives the exact value for
every network in which `u` and `v` are connected at all.

Two signals with the same readings differ, in periods, by a function that stays within
`w = 2 * ε / P` of the integers and changes by at most `2 * s e / P` across an edge `e`. Start it at
`a` in `v`. Along one walk it can climb no higher than `climb`, which applies `slipMap` of
`WaveLib.Sampling.SlipRate` edge by edge. Over the whole network the least of these values,
`crest`, is attained in all vertices at once:

* `isGreatest_crest`: `crest G σ w v a u` is the largest value in `u` of such a function.
* `isLeast_networkError`: the best worst-case error of any decoder is exactly `networkError`, half
  a period times the largest rise `crest - a` over the starting values `|a| ≤ w`.
* `networkError_eq_min`: between vertices joined by reliable edges it is
  `min (2 * ε) (stepDist G s u v)`.

Each starting value asks for a shortest path in which an edge acts by a monotone map instead of
adding a length. Such problems are classical: D. E. Knuth, *A generalization of Dijkstra's
algorithm*, Inform. Process. Lett. 6 (1977). The walk that limits the climb may depend on `a`, so
that several walks together can beat each single one. In a ring of four vertices the error is at
most `1` with both routes (`exists_recovers_ring`) and at least `3 / 2` with either one alone
(`three_halves_le_viaOne`, `three_halves_le_viaTwo`).
-/

@[expose] public section

noncomputable section

open SimpleGraph

namespace WaveLib.Sampling

variable {V : Type*} {G : SimpleGraph V} {s σ : Sym2 V → ℝ} {P ε w C a : ℝ} {u v : V}

/-! ### Climbing along a walk -/

/-- The highest point that a function near the integers can reach along a walk, from height `a`. -/
def climb (σ : Sym2 V → ℝ) (w : ℝ) : ∀ {u v : V}, G.Walk u v → ℝ → ℝ
  | _, _, .nil, a => a
  | _, _, .cons (u := b) (v := c) _ p, a => climb σ w p (slipMap (σ s(b, c)) w a)

theorem climb_concat {b : V} (p : G.Walk v u) (h : G.Adj u b) (a : ℝ) :
    climb σ w (p.concat h) a = slipMap (σ s(u, b)) w (climb σ w p a) := by
  induction p generalizing a with
  | nil => rfl
  | cons h' p ih => exact ih h _

theorem climb_le (p : G.Walk v u) (a : ℝ) : climb σ w p a ≤ a + (p.edges.map σ).sum := by
  induction p generalizing a with
  | nil => simp [climb]
  | @cons b c _ h p ih =>
    rw [climb, Walk.edges_cons, List.map_cons, List.sum_cons]
    linarith [ih (slipMap (σ s(b, c)) w a), slipMap_le (σ s(b, c)) w a]

/-- A function near the integers stays below the climb along every walk. -/
theorem le_climb {z : V → ℝ} (hz : StepsWithin G σ z) (hz' : ∀ b, ∃ m : ℤ, |z b - m| ≤ w)
    (p : G.Walk v u) (ha : z v ≤ a) : z u ≤ climb σ w p a := by
  induction p generalizing a with
  | nil => exact ha
  | @cons b c _ h p ih =>
    obtain ⟨m, hm⟩ := hz' c
    exact ih (le_slipMap (by linarith [(abs_le.mp (hz b c h)).1]) hm)

/-! ### The whole network -/

/-- The least climb over all walks from `v` to `u`. -/
def crest (G : SimpleGraph V) (σ : Sym2 V → ℝ) (w : ℝ) (v : V) (a : ℝ) (u : V) : ℝ :=
  ⨅ p : G.Walk v u, climb σ w p a

theorem le_climb_self (hσ : ∀ e, 0 ≤ σ e) (ha : ∃ m : ℤ, |a - m| ≤ w) (p : G.Walk v u) :
    a ≤ climb σ w p a :=
  le_climb (z := fun _ => a) (fun b c _ => by simpa using hσ _) (fun _ => ha) p le_rfl

theorem bddBelow_climb (hσ : ∀ e, 0 ≤ σ e) (ha : ∃ m : ℤ, |a - m| ≤ w) (v u : V) :
    BddBelow (Set.range fun p : G.Walk v u => climb σ w p a) :=
  ⟨a, by rintro _ ⟨p, rfl⟩; exact le_climb_self hσ ha p⟩

theorem crest_self (hσ : ∀ e, 0 ≤ σ e) (ha : ∃ m : ℤ, |a - m| ≤ w) (v : V) :
    crest G σ w v a v = a :=
  le_antisymm (ciInf_le (bddBelow_climb hσ ha v v) Walk.nil)
    (le_ciInf fun p => le_climb_self hσ ha p)

theorem crest_le_add (hσ : ∀ e, 0 ≤ σ e) (ha : ∃ m : ℤ, |a - m| ≤ w) {b c : V} (h : G.Adj b c) :
    crest G σ w v a c ≤ crest G σ w v a b + σ s(b, c) := by
  by_cases hr : G.Reachable v b
  · have : Nonempty (G.Walk v b) := hr
    rw [← sub_le_iff_le_add]
    refine le_ciInf fun p => sub_le_iff_le_add.mpr ?_
    refine (ciInf_le (bddBelow_climb hσ ha v c) (p.concat h)).trans ?_
    rw [climb_concat]
    exact slipMap_le _ _ _
  · have h₁ : IsEmpty (G.Walk v b) := ⟨fun p => hr ⟨p⟩⟩
    have h₂ : IsEmpty (G.Walk v c) := ⟨fun p => hr ⟨p.concat h.symm⟩⟩
    rw [crest, crest, Real.iInf_of_isEmpty, Real.iInf_of_isEmpty, zero_add]
    exact hσ _

theorem stepsWithin_crest (hσ : ∀ e, 0 ≤ σ e) (ha : ∃ m : ℤ, |a - m| ≤ w) :
    StepsWithin G σ (crest G σ w v a) := fun b c h => by
  have h₁ := crest_le_add (v := v) hσ ha h
  have h₂ := crest_le_add (v := v) hσ ha h.symm
  rw [Sym2.eq_swap] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem isClosed_near (w : ℝ) : IsClosed {t : ℝ | ∃ m : ℤ, |t - m| ≤ w} := by
  have h : {t : ℝ | ∃ m : ℤ, |t - m| ≤ w} = {t : ℝ | |t - round t| ≤ w} := by
    ext t
    exact ⟨fun ⟨m, hm⟩ => (round_le t m).trans hm, fun ht => ⟨round t, ht⟩⟩
  have h' : {t : ℝ | |t - round t| ≤ w} = {t : ℝ | ‖(t : AddCircle (1 : ℝ))‖ ≤ w} := by
    ext t
    simp only [Set.mem_ofPred_eq, UnitAddCircle.norm_eq]
  rw [h, h']
  exact isClosed_le (continuous_norm.comp (AddCircle.continuous_mk' 1)) continuous_const

theorem climb_near (ha : ∃ m : ℤ, |a - m| ≤ w) (p : G.Walk v u) :
    ∃ m : ℤ, |climb σ w p a - m| ≤ w := by
  have hw : 0 ≤ w := (abs_nonneg _).trans ha.choose_spec
  induction p generalizing a with
  | nil => exact ha
  | cons h p ih => exact ih (exists_abs_slipMap_sub_le hw a)

theorem crest_near (hσ : ∀ e, 0 ≤ σ e) (ha : ∃ m : ℤ, |a - m| ≤ w) (u : V) :
    ∃ m : ℤ, |crest G σ w v a u - m| ≤ w := by
  obtain h | h := isEmpty_or_nonempty (G.Walk v u)
  · exact ⟨0, by rw [crest, Real.iInf_of_isEmpty]; simpa using (abs_nonneg _).trans ha.choose_spec⟩
  · refine closure_minimal ?_ (isClosed_near w)
      (csInf_mem_closure (Set.range_nonempty _) (bddBelow_climb hσ ha v u))
    rintro _ ⟨p, rfl⟩
    exact climb_near ha p

/-- **The highest point of the network.** Among the functions within `w` of the integers that change
by at most `σ e` across every edge and start at `a` in `v`, the largest value in `u` is `crest`. -/
theorem isGreatest_crest (hσ : ∀ e, 0 ≤ σ e) (ha : ∃ m : ℤ, |a - m| ≤ w)
    (h : G.Reachable v u) :
    IsGreatest {t | ∃ z : V → ℝ, StepsWithin G σ z ∧ (∀ b, ∃ m : ℤ, |z b - m| ≤ w) ∧
      z v = a ∧ z u = t} (crest G σ w v a u) := by
  refine ⟨⟨_, stepsWithin_crest hσ ha, crest_near hσ ha, crest_self hσ ha v, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, hz', rfl, rfl⟩
  have : Nonempty (G.Walk v u) := h
  exact le_ciInf fun p => le_climb hz hz' p le_rfl

/-! ### Decoders -/

/-- Some decoder is right within `C` if and only if the differences of two signals with the same
readings never differ by more than `2 * C`. -/
theorem exists_recoversDifference_iff :
    (∃ D, RecoversDifference G s P ε u v D C) ↔ ∀ x x' y, StepsWithin G s x →
      StepsWithin G s x' → ReadsWithin P x y ε → ReadsWithin P x' y ε →
        x u - x v - (x' u - x' v) ≤ 2 * C := by
  refine ⟨fun ⟨D, hD⟩ x x' y hx hx' hy hy' => hD.sub_le hx hx' hy hy', fun h => ?_⟩
  let T : (V → AddCircle P) → Set ℝ := fun y =>
    {t | ∃ x, StepsWithin G s x ∧ ReadsWithin P x y ε ∧ x u - x v = t}
  refine ⟨fun y => sInf (T y) + C, fun x y hx hy => ?_⟩
  have hlow : x u - x v - 2 * C ∈ lowerBounds (T y) := by
    rintro _ ⟨x', hx', hy', rfl⟩
    linarith [h x x' y hx hx' hy hy']
  have hmem : x u - x v ∈ T y := ⟨x, hx, hy, rfl⟩
  have h₁ := csInf_le ⟨_, hlow⟩ hmem
  have h₂ := le_csInf ⟨_, hmem⟩ hlow
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A function near the integers, in periods, is the difference of two signals with the same
readings, so it limits every decoder. -/
theorem RecoversDifference.mul_sub_le {D : (V → AddCircle P) → ℝ}
    (h : RecoversDifference G s P ε u v D C) (hP : 0 < P) {d : V → ℝ}
    (hd : StepsWithin G (fun e => 2 * s e / P) d)
    (hd' : ∀ b, ∃ m : ℤ, |d b - m| ≤ 2 * ε / P) : P * (d u - d v) ≤ 2 * C := by
  choose m hm using hd'
  have hstep : ∀ b c, G.Adj b c →
      -(2 * s s(b, c)) ≤ P * (d b - d c) ∧ P * (d b - d c) ≤ 2 * s s(b, c) := fun b c hbc => by
    have h₁ := abs_le.mp (hd b c hbc)
    have h₂ : P * (2 * s s(b, c) / P) = 2 * s s(b, c) := by field_simp
    constructor <;> nlinarith [h₁.1, h₁.2]
  have hnear : ∀ b, -(2 * ε) ≤ P * (d b - m b) ∧ P * (d b - m b) ≤ 2 * ε := fun b => by
    have h₁ := abs_le.mp (hm b)
    have h₂ : P * (2 * ε / P) = 2 * ε := by field_simp
    constructor <;> nlinarith [h₁.1, h₁.2]
  have hx : StepsWithin G s (fun b => P * d b / 2) := fun b c hbc =>
    abs_le.mpr ⟨by linarith [hstep b c hbc], by linarith [hstep b c hbc]⟩
  have hx' : StepsWithin G s (fun b => -(P * d b / 2)) := fun b c hbc =>
    abs_le.mpr ⟨by linarith [hstep b c hbc], by linarith [hstep b c hbc]⟩
  have hy : ReadsWithin P (fun b => P * d b / 2)
      (fun b => ((P * m b / 2 : ℝ) : AddCircle P)) ε := fun b =>
    (norm_coe_sub_coe_le _ _).trans (abs_le.mpr ⟨by linarith [hnear b], by linarith [hnear b]⟩)
  have hy' : ReadsWithin P (fun b => -(P * d b / 2))
      (fun b => ((P * m b / 2 : ℝ) : AddCircle P)) ε := fun b => by
    -- The other signal is read a whole number of turns away.
    have hturn : ((P * m b / 2 : ℝ) : AddCircle P) = ((-(P * m b / 2) : ℝ) : AddCircle P) := by
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      exact ⟨m b, by rw [zsmul_eq_mul]; ring⟩
    change ‖((P * m b / 2 : ℝ) : AddCircle P) - _‖ ≤ ε
    rw [hturn]
    exact (norm_coe_sub_coe_le _ _).trans
      (abs_le.mpr ⟨by linarith [hnear b], by linarith [hnear b]⟩)
  have := h.sub_le hx hx' hy hy'
  linarith

/-- Two signals with one record differ by almost a multiple of the period. -/
theorem ReadsWithin.exists_abs_sub_div_sub_le {ι : Type*} (hP : 0 < P) {x x' : ι → ℝ}
    {y : ι → AddCircle P} (hy : ReadsWithin P x y ε) (hy' : ReadsWithin P x' y ε) (b : ι) :
    ∃ m : ℤ, |(x b - x' b) / P - m| ≤ 2 * ε / P :=
  WaveLib.Sampling.exists_abs_sub_div_sub_le (x := fun _ => x b) (x' := fun _ => x' b)
    (y := fun _ => y b) hP (fun _ => hy b) (fun _ => hy' b) 0

/-- Half a period times the largest rise from `v` to `u` of a function within `2 * ε / P` of the
integers that changes by at most `2 * s e / P` across every edge. -/
def networkError (G : SimpleGraph V) (s : Sym2 V → ℝ) (P ε : ℝ) (u v : V) : ℝ :=
  P / 2 * ⨆ a : Set.Icc (-(2 * ε / P)) (2 * ε / P),
    (crest G (fun e => 2 * s e / P) (2 * ε / P) v a u - a)

/-- **The exact error of a network.** If edges of any quality connect `u` and `v`, the best error
that any decoder for `x u - x v` can guarantee is `networkError G s P ε u v`. -/
theorem isLeast_networkError (hP : 0 < P) (hs : ∀ e, 0 ≤ s e) (hε : 0 ≤ ε) (h : G.Reachable u v) :
    IsLeast {C | ∃ D, RecoversDifference G s P ε u v D C} (networkError G s P ε u v) := by
  set σ : Sym2 V → ℝ := fun e => 2 * s e / P with hσdef
  set w := 2 * ε / P with hwdef
  have hσ : ∀ e, 0 ≤ σ e := fun e => by have := hs e; positivity
  have hw : 0 ≤ w := by positivity
  have near : ∀ a : Set.Icc (-w) w, ∃ m : ℤ, |(a : ℝ) - m| ≤ w := fun a =>
    ⟨0, by simpa using abs_le.mpr a.2⟩
  have : Nonempty (Set.Icc (-w) w) := ⟨⟨0, by simpa using hw, hw⟩⟩
  obtain ⟨p⟩ := h.symm
  have hbdd : BddAbove (Set.range fun a : Set.Icc (-w) w => crest G σ w v a u - a) := by
    refine ⟨(p.edges.map σ).sum, ?_⟩
    rintro _ ⟨a, rfl⟩
    have h₁ := (ciInf_le (bddBelow_climb hσ (near a) v u) p).trans (climb_le p a)
    exact sub_le_iff_le_add'.mpr h₁
  refine ⟨exists_recoversDifference_iff.mpr fun x x' y hx hx' hy hy' => ?_, ?_⟩
  · obtain ⟨m, hm⟩ := hy.exists_abs_sub_div_sub_le hP hy' v
    -- Move the difference by a whole number of periods, so that it starts near zero.
    let z : V → ℝ := fun b => (x b - x' b) / P - m
    have hz : StepsWithin G σ z := fun b c hbc => by
      have h₁ := abs_le.mp (hx b c hbc)
      have h₂ := abs_le.mp (hx' b c hbc)
      have h₃ : z b - z c = (x b - x c - (x' b - x' c)) / P := by ring
      rw [h₃, abs_div, abs_of_pos hP]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hP.le
    have hz' : ∀ b, ∃ k : ℤ, |z b - k| ≤ w := fun b => by
      obtain ⟨k, hk⟩ := hy.exists_abs_sub_div_sub_le hP hy' b
      exact ⟨k - m, by rw [Int.cast_sub, sub_sub_sub_cancel_right]; exact hk⟩
    have h₁ := (isGreatest_crest hσ (hz' v) h.symm).2 ⟨z, hz, hz', rfl, rfl⟩
    have h₂ := le_ciSup hbdd ⟨z v, abs_le.mp hm⟩
    have h₃ : x u - x v - (x' u - x' v) = P * (z u - z v) := by
      simp only [z]
      field_simp
      ring
    rw [h₃, networkError]
    have h₄ : P * (z u - z v) ≤
        P * ⨆ a : Set.Icc (-w) w, (crest G σ w v a u - a) :=
      mul_le_mul_of_nonneg_left ((sub_le_sub_right h₁ _).trans h₂) hP.le
    linarith
  · rintro C ⟨D, hD⟩
    have h₁ : ⨆ a : Set.Icc (-w) w, (crest G σ w v a u - a) ≤ 2 * C / P := ciSup_le fun a => by
      have h₂ := hD.mul_sub_le hP (stepsWithin_crest (v := v) hσ (near a))
        (crest_near hσ (near a))
      rw [crest_self hσ (near a)] at h₂
      exact (le_div_iff₀' hP).mpr h₂
    have h₂ := mul_le_mul_of_nonneg_left h₁ (half_pos hP).le
    have h₃ : P / 2 * (2 * C / P) = C := by field_simp
    exact h₂.trans_eq h₃

/-- Reliable edges turn the exact error into `min (2 * ε) (stepDist G s u v)`. -/
theorem networkError_eq_min (hP : 0 < P) (hs : ∀ e, 0 ≤ s e) (hε : 0 ≤ ε)
    (h : (reliable G s P ε).Reachable u v) :
    networkError G s P ε u v = min (2 * ε) (stepDist G s u v) :=
  (isLeast_networkError hP hs hε (h.mono reliable_le)).unique (isLeast_differenceError hP hs hε h)

/-- Without reliable edges between them, the exact error is at least `P / 2 - 2 * ε`. -/
theorem half_sub_le_networkError (hP : 0 < P) (hs : ∀ e, 0 ≤ s e) (hε : 0 ≤ ε)
    (h : G.Reachable u v) (h' : ¬(reliable G s P ε).Reachable u v) :
    P / 2 - 2 * ε ≤ networkError G s P ε u v := by
  obtain ⟨D, hD⟩ := (isLeast_networkError hP hs hε h).1
  exact half_sub_le_of_not_reachable hs hε h' hD

/-! ### Two routes together can beat each of them

Four vertices in a ring, `0 - 1 - 3` and `0 - 2 - 3`, read modulo `4` within `1 / 2`. On each route
one edge allows a change of `1 / 2` and the other a change of `1`, in opposite order. No reliable
edges join `0` to `3`. -/

/-- The step bounds of the ring. -/
def ringStep (e : Sym2 (Fin 4)) : ℝ := if e = s(0, 2) ∨ e = s(1, 3) then 1 else 1 / 2

/-- The route through vertex `1`. -/
def viaOne : SimpleGraph (Fin 4) := fromEdgeSet {s(0, 1), s(1, 3)}

/-- The route through vertex `2`. -/
def viaTwo : SimpleGraph (Fin 4) := fromEdgeSet {s(0, 2), s(2, 3)}

theorem ringStep_nonneg (e : Sym2 (Fin 4)) : 0 ≤ ringStep e := by
  unfold ringStep
  split_ifs <;> norm_num

theorem viaOne_adj {b c : Fin 4} (h : viaOne.Adj b c) :
    (b = 0 ∧ c = 1 ∨ b = 1 ∧ c = 0) ∨ (b = 1 ∧ c = 3 ∨ b = 3 ∧ c = 1) := by
  simpa [Sym2.eq_iff] using ((fromEdgeSet_adj _).mp h).1

theorem viaTwo_adj {b c : Fin 4} (h : viaTwo.Adj b c) :
    (b = 0 ∧ c = 2 ∨ b = 2 ∧ c = 0) ∨ (b = 2 ∧ c = 3 ∨ b = 3 ∧ c = 2) := by
  simpa [Sym2.eq_iff] using ((fromEdgeSet_adj _).mp h).1

/-- With the first route alone, every decoder can be wrong by `3 / 2`. -/
theorem three_halves_le_viaOne {D : (Fin 4 → AddCircle (4 : ℝ)) → ℝ}
    (h : RecoversDifference viaOne ringStep 4 (1 / 2) 3 0 D C) : 3 / 2 ≤ C := by
  have h₁ := h.mul_sub_le (d := ![0, 1 / 4, 0, 3 / 4]) (by norm_num)
    (fun b c hbc => by
      obtain (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) := viaOne_adj hbc <;>
        norm_num [ringStep, Sym2.eq_iff, abs_le])
    (fun b => by
      fin_cases b
      · exact ⟨0, by norm_num⟩
      · exact ⟨0, by norm_num [abs_le]⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num [abs_le]⟩)
  have h₂ : (![0, 1 / 4, 0, 3 / 4] : Fin 4 → ℝ) 3 = 3 / 4 := rfl
  have h₃ : (![0, 1 / 4, 0, 3 / 4] : Fin 4 → ℝ) 0 = 0 := rfl
  rw [h₂, h₃] at h₁
  linarith

/-- With the second route alone, every decoder can be wrong by `3 / 2`. -/
theorem three_halves_le_viaTwo {D : (Fin 4 → AddCircle (4 : ℝ)) → ℝ}
    (h : RecoversDifference viaTwo ringStep 4 (1 / 2) 3 0 D C) : 3 / 2 ≤ C := by
  have h₁ := h.mul_sub_le (d := ![1 / 4, 0, 3 / 4, 1]) (by norm_num)
    (fun b c hbc => by
      obtain (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) := viaTwo_adj hbc <;>
        norm_num [ringStep, Sym2.eq_iff, abs_le])
    (fun b => by
      fin_cases b
      · exact ⟨0, by norm_num [abs_le]⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num [abs_le]⟩
      · exact ⟨1, by norm_num⟩)
  have h₂ : (![1 / 4, 0, 3 / 4, 1] : Fin 4 → ℝ) 3 = 1 := rfl
  have h₃ : (![1 / 4, 0, 3 / 4, 1] : Fin 4 → ℝ) 0 = 1 / 4 := rfl
  rw [h₂, h₃] at h₁
  linarith

/-- **With both routes, some decoder is never wrong by more than `1`.** -/
theorem exists_recovers_ring :
    ∃ D, RecoversDifference (viaOne ⊔ viaTwo) ringStep 4 (1 / 2) 3 0 D 1 := by
  have h₀₁ : (viaOne ⊔ viaTwo).Adj 0 1 := Or.inl (by simp [viaOne])
  have h₁₃ : (viaOne ⊔ viaTwo).Adj 1 3 := Or.inl (by simp [viaOne])
  have h₀₂ : (viaOne ⊔ viaTwo).Adj 0 2 := Or.inr (by simp [viaTwo])
  have h₂₃ : (viaOne ⊔ viaTwo).Adj 2 3 := Or.inr (by simp [viaTwo])
  let p : (viaOne ⊔ viaTwo).Walk 0 3 := .cons h₀₁ (.cons h₁₃ .nil)
  let q : (viaOne ⊔ viaTwo).Walk 0 3 := .cons h₀₂ (.cons h₂₃ .nil)
  obtain ⟨D, hD⟩ := (isLeast_networkError (P := 4) (ε := 1 / 2) (by norm_num) ringStep_nonneg
    (by norm_num) ⟨p.reverse⟩).1
  have hσ : ∀ e, 0 ≤ 2 * ringStep e / 4 := fun e => by linarith [ringStep_nonneg e]
  have : Nonempty (Set.Icc (-(2 * (1 / 2 : ℝ) / 4)) (2 * (1 / 2) / 4)) := ⟨⟨0, by norm_num⟩⟩
  have hsup : ⨆ a : Set.Icc (-(2 * (1 / 2 : ℝ) / 4)) (2 * (1 / 2) / 4),
      (crest (viaOne ⊔ viaTwo) (fun e => 2 * ringStep e / 4) (2 * (1 / 2) / 4) 0 a 3 - a) ≤
        1 / 2 := by
    refine ciSup_le fun ⟨a, ha₁, ha₂⟩ => ?_
    have near : ∃ m : ℤ, |a - m| ≤ 2 * (1 / 2 : ℝ) / 4 := ⟨0, by simpa using abs_le.mpr ⟨ha₁, ha₂⟩⟩
    have hb := bddBelow_climb (G := viaOne ⊔ viaTwo) hσ near 0 3
    have hp := ciInf_le hb p
    have hq := ciInf_le hb q
    change crest _ _ _ _ _ _ ≤ slipMap (2 * ringStep s(1, 3) / 4) _
      (slipMap (2 * ringStep s(0, 1) / 4) _ a) at hp
    change crest _ _ _ _ _ _ ≤ slipMap (2 * ringStep s(2, 3) / 4) _
      (slipMap (2 * ringStep s(0, 2) / 4) _ a) at hq
    have e₁ : ringStep s(1, 3) = 1 := by simp [ringStep]
    have e₂ : ringStep s(0, 1) = 1 / 2 := by simp [ringStep]
    have e₃ : ringStep s(2, 3) = 1 / 2 := by simp [ringStep]
    have e₄ : ringStep s(0, 2) = 1 := by simp [ringStep]
    rw [e₁, e₂] at hp
    rw [e₃, e₄] at hq
    change crest _ _ _ _ a _ - a ≤ 1 / 2
    -- A climb that starts below `1` has to stop near `0` unless it reaches `3 / 4`.
    have stop : ∀ t b : ℝ, b + t + 2 * (1 / 2) / 4 < 1 →
        slipMap t (2 * (1 / 2) / 4) b ≤ 1 / 4 := fun t b hb => by
      have h₁ : ⌊b + t + 2 * (1 / 2) / 4⌋ ≤ 0 :=
        Int.lt_add_one_iff.mp (Int.floor_lt.mpr (by push_cast; linarith))
      have h₂ : (⌊b + t + 2 * (1 / 2) / 4⌋ : ℝ) ≤ 0 := by exact_mod_cast h₁
      rw [slipMap_apply]
      exact (min_le_right _ _).trans (by linarith)
    obtain h | h := lt_or_ge a (1 / 4)
    · have h₁ := stop (2 * 1 / 4) a (by linarith)
      have h₂ := stop (2 * (1 / 2) / 4) (slipMap (2 * 1 / 4) (2 * (1 / 2) / 4) a) (by linarith)
      linarith
    · have h₁ := stop (2 * (1 / 2) / 4) a (by linarith)
      have h₂ := slipMap_le (2 * 1 / 4) (2 * (1 / 2) / 4)
        (slipMap (2 * (1 / 2) / 4) (2 * (1 / 2) / 4) a)
      linarith
  have hle : networkError (viaOne ⊔ viaTwo) ringStep 4 (1 / 2) 3 0 ≤ 1 := by
    unfold networkError
    linarith
  exact ⟨D, fun x y hx hy => (hD x y hx hy).trans hle⟩

end WaveLib.Sampling
