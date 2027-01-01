/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: 0BSD
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import WaveLib.Sampling.Unwrap

/-! # Unwrapping over a network: which links decide

Every vertex of a graph carries a real value `x a` that is read only modulo a period `P`, with error
at most `ε` around the circle (`ReadsWithin`). Across an edge `e` the value changes by at most `s e`
(`StepsWithin`). The vertices may be the pixels of an image, the antennas of an array or the buses
of a power grid. The quantity to recover is a difference `x u - x v`.

Call an edge *reliable* if `2 * s e + 4 * ε < P`. Only reliable edges matter:

* `isLeast_differenceError`: if reliable edges join `u` to `v`, the best worst-case error is exactly
  `min (2 * ε) (stepDist G s u v)`, where `stepDist` is the least total step bound along a walk.
* `half_sub_le_of_not_reachable`: if they do not, every decoder can be wrong by `P / 2 - 2 * ε`,
  even one that uses all readings and all the other edges together.
* `exists_recover_all_iff_preconnected`: hence, for `8 * ε < P`, all differences can be recovered
  within `2 * ε` exactly when the reliable edges connect the network.
* `exists_recover_readAt_iff`: if only some vertices are read, the same holds with the distances
  between them as step bounds. This says how far apart sensors may be.
* `reliable_boxProd_preconnected`: in an image, reliable rows and one reliable column are enough.

Unwrapping along a spanning tree of good edges is a standard method: N. H. Ching, D. Rosenfeld and
M. Braun, *Two-dimensional phase unwrapping using a minimum spanning tree algorithm*, IEEE Trans.
Image Process. 1 (1992). The step condition without noise is K. Itoh's (1982). The statements here
say that a difference such a tree of reliable edges misses is missed, in the worst case, by every
method.

The bounds are deterministic. Nothing is said about random noise, about how to find the bounds `s`,
or about the exact error between parts that no reliable edge joins. There, using several paths
together can beat every single path: `integration/check_network_unwrapping.py` has an example.
-/

@[expose] public section

noncomputable section

open SimpleGraph

namespace WaveLib.Sampling

variable {V W : Type*} {G H : SimpleGraph V} {s : Sym2 V → ℝ} {P ε C : ℝ} {u v : V}

/-- Across every edge `e` of the network the signal changes by at most `s e`. -/
def StepsWithin (G : SimpleGraph V) (s : Sym2 V → ℝ) (x : V → ℝ) : Prop :=
  ∀ a b, G.Adj a b → |x a - x b| ≤ s s(a, b)

/-- `D` turns the wrapped readings of the whole network into the difference between `u` and `v`,
with error at most `C` for every admissible signal and every record of reading error at most `ε`. -/
def RecoversDifference (G : SimpleGraph V) (s : Sym2 V → ℝ) (P ε : ℝ) (u v : V)
    (D : (V → AddCircle P) → ℝ) (C : ℝ) : Prop :=
  ∀ x y, StepsWithin G s x → ReadsWithin P x y ε → |D y - (x u - x v)| ≤ C

/-- The edges whose step bound leaves room for the reading errors: `2 * s e + 4 * ε < P`. -/
def reliable (G : SimpleGraph V) (s : Sym2 V → ℝ) (P ε : ℝ) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ 2 * s s(a, b) + 4 * ε < P
  symm := ⟨fun a b h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩

theorem reliable_le : reliable G s P ε ≤ G := fun _ _ h => h.1

/-- The least total step bound along a walk between two vertices. -/
def stepDist (G : SimpleGraph V) (s : Sym2 V → ℝ) (u v : V) : ℝ :=
  ⨅ w : G.Walk u v, (w.edges.map s).sum

/-! ### Unwrapping along a walk -/

section Unwrap

variable [Fact (0 < P)]

/-- Add up the nearest differences between consecutive readings along a walk. -/
def unwrapAlong (y : V → AddCircle P) : ∀ {u v : V}, H.Walk u v → ℝ
  | _, _, .nil => 0
  | _, _, .cons (u := a) (v := b) _ p => nearest (y a - y b) + unwrapAlong y p

/-- Differences shorter than half a period survive wrapping along any walk. -/
theorem unwrapAlong_coe {z : V → ℝ} (hz : ∀ a b, H.Adj a b → |z a - z b| < P / 2)
    (w : H.Walk u v) : unwrapAlong (fun a => (z a : AddCircle P)) w = z u - z v := by
  induction w with
  | nil => simp [unwrapAlong]
  | cons h p ih =>
    rw [unwrapAlong, ih, ← AddCircle.coe_sub, nearest_coe (hz _ _ h)]
    ring

/-- Readings are the wrapped values of a signal that is nowhere further than `ε` from the true one
and takes steps shorter than half a period on every reliable edge. -/
theorem ReadsWithin.exists_lift {x : V → ℝ} {y : V → AddCircle P} (hy : ReadsWithin P x y ε)
    (hx : StepsWithin G s x) : ∃ z : V → ℝ, (y = fun a => (z a : AddCircle P)) ∧
      (∀ a, |z a - x a| ≤ ε) ∧ ∀ a b, (reliable G s P ε).Adj a b → |z a - z b| < P / 2 := by
  have he : ∀ a, |nearest (y a - (x a : AddCircle P))| ≤ ε := fun a =>
    (abs_nearest _).trans_le (hy a)
  refine ⟨fun a => x a + nearest (y a - (x a : AddCircle P)), ?_, fun a => ?_, fun a b h => ?_⟩
  · funext a
    rw [AddCircle.coe_add, coe_nearest, add_sub_cancel]
  · rw [add_sub_cancel_left]
    exact he a
  · have h₁ := abs_le.mp (hx a b h.1)
    have h₂ := abs_le.mp (he a)
    have h₃ := abs_le.mp (he b)
    have h₄ := h.2
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Along reliable edges, unwrapping is within `2 * ε` of the true difference. -/
theorem abs_unwrapAlong_sub_le {x : V → ℝ} {y : V → AddCircle P} (hx : StepsWithin G s x)
    (hy : ReadsWithin P x y ε) (w : (reliable G s P ε).Walk u v) :
    |unwrapAlong y w - (x u - x v)| ≤ 2 * ε := by
  obtain ⟨z, rfl, hz, hz'⟩ := hy.exists_lift hx
  have h₁ := abs_le.mp (hz u)
  have h₂ := abs_le.mp (hz v)
  rw [unwrapAlong_coe hz' w]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Unwrap

/-! ### Two signals with the same readings -/

/-- Two admissible signals with a common record limit every decoder. -/
theorem RecoversDifference.sub_le {D : (V → AddCircle P) → ℝ}
    (h : RecoversDifference G s P ε u v D C) {x x' : V → ℝ} {y : V → AddCircle P}
    (hx : StepsWithin G s x) (hx' : StepsWithin G s x') (hy : ReadsWithin P x y ε)
    (hy' : ReadsWithin P x' y ε) : x u - x v - (x' u - x' v) ≤ 2 * C := by
  have h₁ := abs_le.mp (h x y hx hy)
  have h₂ := abs_le.mp (h x' y hx' hy')
  linarith

theorem bddBelow_walkSum (hs : ∀ e, 0 ≤ s e) :
    BddBelow (Set.range fun w : G.Walk u v => (w.edges.map s).sum) :=
  ⟨0, by rintro _ ⟨w, rfl⟩; exact List.sum_nonneg (by simpa using fun e _ => hs e)⟩

theorem stepDist_nonneg (hs : ∀ e, 0 ≤ s e) (u v : V) : 0 ≤ stepDist G s u v :=
  Real.iInf_nonneg fun w => List.sum_nonneg (by simpa using fun e _ => hs e)

theorem stepDist_self (hs : ∀ e, 0 ≤ s e) (v : V) : stepDist G s v v = 0 :=
  le_antisymm ((ciInf_le (bddBelow_walkSum hs) Walk.nil).trans (by simp)) (stepDist_nonneg hs v v)

theorem stepDist_le_add (hs : ∀ e, 0 ≤ s e) {a b : V} (h : G.Adj a b) (v : V) :
    stepDist G s a v ≤ s s(a, b) + stepDist G s b v := by
  by_cases hr : G.Reachable b v
  · have : Nonempty (G.Walk b v) := hr
    rw [← sub_le_iff_le_add']
    refine le_ciInf fun w => sub_le_iff_le_add'.mpr ?_
    exact (ciInf_le (bddBelow_walkSum hs) (w.cons h)).trans (by simp)
  · have : IsEmpty (G.Walk a v) := ⟨fun w => hr ⟨w.cons h.symm⟩⟩
    rw [stepDist, Real.iInf_of_isEmpty]
    exact add_nonneg (hs _) (stepDist_nonneg hs b v)

/-- The distance to a vertex is itself an admissible signal. -/
theorem stepsWithin_stepDist (hs : ∀ e, 0 ≤ s e) (v : V) :
    StepsWithin G s (stepDist G s · v) := fun a b h => by
  have h₁ := stepDist_le_add hs h v
  have h₂ := stepDist_le_add hs h.symm v
  rw [Sym2.eq_swap] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A signal changes by at most the distance. -/
theorem StepsWithin.abs_sub_le {x : V → ℝ} (hx : StepsWithin G s x) (h : G.Reachable u v) :
    |x u - x v| ≤ stepDist G s u v := by
  have : Nonempty (G.Walk u v) := h
  refine le_ciInf fun w => ?_
  clear this h
  induction w with
  | nil => simp
  | cons hab p ih =>
    rw [Walk.edges_cons, List.map_cons, List.sum_cons]
    exact (_root_.abs_sub_le _ _ _).trans (add_le_add (hx _ _ hab) ih)

/-- No decoder beats `min (2 * ε) (stepDist G s u v)`, whatever the edges. -/
theorem min_le_differenceError (hs : ∀ e, 0 ≤ s e) (hε : 0 ≤ ε) {D : (V → AddCircle P) → ℝ}
    (h : RecoversDifference G s P ε u v D C) : min (2 * ε) (stepDist G s u v) ≤ C := by
  set t := min (2 * ε) (stepDist G s u v) with ht
  have ht₀ : 0 ≤ t := le_min (by linarith) (stepDist_nonneg hs u v)
  have htε : t ≤ 2 * ε := min_le_left _ _
  let x : V → ℝ := fun a => min t (stepDist G s a v)
  have hx₀ : ∀ a, 0 ≤ x a := fun a => le_min ht₀ (stepDist_nonneg hs a v)
  have hxt : ∀ a, x a ≤ t := fun a => min_le_left _ _
  have hx : StepsWithin G s x := fun a b hab =>
    ((abs_min_sub_min_le_max t _ t _).trans (by simp)).trans (stepsWithin_stepDist hs v a b hab)
  have hx' : StepsWithin G s fun a => t - x a := fun a b hab => by
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact hx a b hab
  have h₁ := h.sub_le (y := fun _ => ((t / 2 : ℝ) : AddCircle P)) hx hx'
    (fun a => (norm_coe_sub_coe_le _ _).trans
      (abs_le.mpr ⟨by linarith [hxt a], by linarith [hx₀ a]⟩))
    (fun a => (norm_coe_sub_coe_le _ _).trans
      (abs_le.mpr ⟨by linarith [hx₀ a], by linarith [hxt a]⟩))
  have hu : x u = t := min_eq_left (min_le_right _ _)
  have hv : x v = 0 := (congrArg (min t) (stepDist_self hs v)).trans (min_eq_right ht₀)
  rw [hu, hv] at h₁
  linarith

/-- **Reliable edges suffice.** If they join `u` to `v`, the best worst-case error of any decoder is
exactly `min (2 * ε) (stepDist G s u v)`. -/
theorem isLeast_differenceError (hP : 0 < P) (hs : ∀ e, 0 ≤ s e) (hε : 0 ≤ ε)
    (h : (reliable G s P ε).Reachable u v) :
    IsLeast {C | ∃ D, RecoversDifference G s P ε u v D C} (min (2 * ε) (stepDist G s u v)) := by
  have : Fact (0 < P) := ⟨hP⟩
  refine ⟨?_, fun C ⟨D, hD⟩ => min_le_differenceError hs hε hD⟩
  obtain hc | hc := le_total (2 * ε) (stepDist G s u v)
  · rw [min_eq_left hc]
    obtain ⟨w⟩ := h
    exact ⟨fun y => unwrapAlong y w, fun x y hx hy => abs_unwrapAlong_sub_le hx hy w⟩
  · rw [min_eq_right hc]
    refine ⟨fun _ => 0, fun x y hx _ => ?_⟩
    rw [zero_sub, abs_neg]
    exact hx.abs_sub_le (h.mono reliable_le)

/-- **The other edges do not help.** If no reliable edges join `u` to `v`, every decoder of all the
readings can be wrong by `P / 2 - 2 * ε`, however many other edges there are. -/
theorem half_sub_le_of_not_reachable (hs : ∀ e, 0 ≤ s e) (hε : 0 ≤ ε)
    (h : ¬(reliable G s P ε).Reachable u v) {D : (V → AddCircle P) → ℝ}
    (hD : RecoversDifference G s P ε u v D C) : P / 2 - 2 * ε ≤ C := by
  classical
  obtain hc | hc := le_or_gt (P / 2 - 2 * ε) 0
  · exact hc.trans ((le_min (by linarith) (stepDist_nonneg hs u v)).trans
      (min_le_differenceError hs hε hD))
  -- Shift the part that reliable edges do not join to `v` by half a period, down or up.
  let S : Set V := {a | (reliable G s P ε).Reachable a v}
  have hstep : ∀ α β : ℝ, |α - β| ≤ P / 2 - 2 * ε →
      StepsWithin G s fun a => if a ∈ S then α else β := fun α β hαβ a b hab => by
    have hcross : ¬(reliable G s P ε).Adj a b → |α - β| ≤ s s(a, b) := fun hn => by
      have : P ≤ 2 * s s(a, b) + 4 * ε := not_lt.mp fun hlt => hn ⟨hab, hlt⟩
      linarith
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp only [ha, hb, ite_true, ite_false]
    · simpa using hs _
    · exact hcross fun hadj => hb (hadj.symm.reachable.trans ha)
    · rw [abs_sub_comm]
      exact hcross fun hadj => ha (hadj.reachable.trans hb)
    · simpa using hs _
  have hx := hstep 0 (-(P / 2 - 2 * ε)) (by rw [zero_sub, neg_neg, abs_of_pos hc])
  have hx' := hstep (2 * ε) (P / 2) (by rw [abs_sub_comm, abs_of_pos hc])
  have h₁ := hD.sub_le (y := fun a => ((if a ∈ S then ε else P / 2 + ε : ℝ) : AddCircle P)) hx' hx
    (fun a => ?_) (fun a => ?_)
  · have hv : v ∈ S := Reachable.refl v
    have hu : u ∉ S := h
    simp only [hv, hu, ite_true, ite_false] at h₁
    linarith
  · refine (norm_coe_sub_coe_le _ _).trans ?_
    split_ifs
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
  · dsimp only
    split_ifs
    · exact (norm_coe_sub_coe_le _ _).trans (abs_le.mpr ⟨by linarith, by linarith⟩)
    · rw [← AddCircle.coe_add_period P (-(P / 2 - 2 * ε))]
      exact (norm_coe_sub_coe_le _ _).trans (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- For readings good to an eighth of a period, the difference between `u` and `v` can be recovered
within `2 * ε` exactly when reliable edges join them. -/
theorem exists_recoversDifference_iff_reachable (hP : 0 < P) (hs : ∀ e, 0 ≤ s e) (hε : 0 ≤ ε)
    (h : 8 * ε < P) :
    (∃ D, RecoversDifference G s P ε u v D (2 * ε)) ↔ (reliable G s P ε).Reachable u v := by
  have : Fact (0 < P) := ⟨hP⟩
  refine ⟨fun ⟨D, hD⟩ => ?_, fun ⟨w⟩ =>
    ⟨fun y => unwrapAlong y w, fun x y hx hy => abs_unwrapAlong_sub_le hx hy w⟩⟩
  by_contra hn
  linarith [half_sub_le_of_not_reachable hs hε hn hD]

/-- **When a whole network can be unwrapped.** For readings good to an eighth of a period, one
reconstruction gets every difference right within `2 * ε` exactly when the reliable edges connect
the network. -/
theorem exists_recover_all_iff_preconnected (hP : 0 < P) (hs : ∀ e, 0 ≤ s e) (hε : 0 ≤ ε)
    (h : 8 * ε < P) :
    (∃ X : (V → AddCircle P) → V → ℝ, ∀ u v,
      RecoversDifference G s P ε u v (fun y => X y u - X y v) (2 * ε)) ↔
      (reliable G s P ε).Preconnected := by
  have : Fact (0 < P) := ⟨hP⟩
  refine ⟨fun ⟨X, hX⟩ u v =>
    (exists_recoversDifference_iff_reachable hP hs hε h).mp ⟨_, hX u v⟩, fun hc => ?_⟩
  obtain hV | ⟨⟨r⟩⟩ := isEmpty_or_nonempty V
  · exact ⟨fun _ _ => 0, fun u => hV.elim u⟩
  let w : ∀ a, (reliable G s P ε).Walk a r := fun a => (hc a r).some
  refine ⟨fun y a => unwrapAlong y (w a), fun u v x y hx hy => ?_⟩
  obtain ⟨z, rfl, hz, hz'⟩ := hy.exists_lift hx
  have h₁ := abs_le.mp (hz u)
  have h₂ := abs_le.mp (hz v)
  simp only [unwrapAlong_coe hz']
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### Readings at some of the vertices -/

theorem stepDist_le (hs : ∀ e, 0 ≤ s e) (w : G.Walk u v) :
    stepDist G s u v ≤ (w.edges.map s).sum := ciInf_le (bddBelow_walkSum hs) w

theorem stepDist_comm (G : SimpleGraph V) (s : Sym2 V → ℝ) (u v : V) :
    stepDist G s u v = stepDist G s v u :=
  Equiv.iInf_congr ⟨Walk.reverse, Walk.reverse, Walk.reverse_reverse, Walk.reverse_reverse⟩
    fun w => by simp [Walk.edges_reverse]

/-- With one bound for all edges, the distance is the number of edges times that bound. -/
theorem stepDist_const {L : ℝ} (hL : 0 ≤ L) (h : G.Reachable u v) :
    stepDist G (fun _ => L) u v = G.dist u v * L := by
  have hsum : ∀ w : G.Walk u v, (w.edges.map fun _ => L).sum = w.length * L := fun w => by simp
  have : Nonempty (G.Walk u v) := h
  obtain ⟨w, hw⟩ := h.exists_walk_length_eq_dist
  refine le_antisymm ?_ (le_ciInf fun w' => ?_)
  · rw [← hw, ← hsum w]
    exact stepDist_le (fun _ => hL) w
  · rw [hsum]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast dist_le w') hL

/-- A signal on a set of vertices extends to the whole network as soon as it changes by at most the
distance between any two of them (McShane's extension). -/
theorem exists_extension (hs : ∀ e, 0 ≤ s e) (hG : G.Preconnected) {M : Set V} {x : M → ℝ}
    (hx : ∀ a b : M, |x a - x b| ≤ stepDist G s a b) :
    ∃ z : V → ℝ, StepsWithin G s z ∧ ∀ a : M, z a = x a := by
  obtain hM | ⟨⟨a₀⟩⟩ := isEmpty_or_nonempty M
  · exact ⟨fun _ => 0, fun a b _ => by simpa using hs _, fun a => hM.elim a⟩
  have : Nonempty M := ⟨a₀⟩
  have hbdd : ∀ v, BddBelow (Set.range fun a : M => x a + stepDist G s a v) := fun v =>
    ⟨x a₀ - stepDist G s a₀ v, by
      rintro _ ⟨a, rfl⟩
      have h₁ := abs_le.mp (hx a₀ a)
      have h₂ := abs_le.mp ((stepsWithin_stepDist hs (a : V)).abs_sub_le (hG a₀ v))
      change _ ≤ x a + stepDist G s a v
      rw [stepDist_comm G s a v]
      linarith⟩
  have hle : ∀ p q, G.Adj p q → (⨅ a : M, x a + stepDist G s a p) - s s(p, q) ≤
      ⨅ a : M, x a + stepDist G s a q := fun p q h => le_ciInf fun a => by
    have h₁ := ciInf_le (hbdd p) a
    have h₂ := stepDist_le_add hs h (a : V)
    rw [stepDist_comm G s p, stepDist_comm G s q] at h₂
    linarith
  refine ⟨fun v => ⨅ a : M, x a + stepDist G s a v, fun p q h => ?_, fun a => ?_⟩
  · have h₁ := hle p q h
    have h₂ := hle q p h.symm
    rw [Sym2.eq_swap] at h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · refine le_antisymm ((ciInf_le (hbdd a) a).trans_eq (by simp [stepDist_self hs]))
      (le_ciInf fun b => ?_)
    have := abs_le.mp (hx a b)
    rw [stepDist_comm G s b a]
    linarith

/-- The distance, as a step bound for every pair of vertices in `M`. -/
def distOn (G : SimpleGraph V) (s : Sym2 V → ℝ) (M : Set V) : Sym2 M → ℝ :=
  Sym2.lift ⟨fun a b => stepDist G s a b, fun a b => stepDist_comm G s a b⟩

/-- **Where readings are needed.** Let only the vertices in `M` be read. Their differences can be
recovered within `2 * ε` exactly when `M` is connected by pairs at distance less than
`P / 2 - 2 * ε`, whether or not a vertex in between is read. -/
theorem exists_recover_readAt_iff (hP : 0 < P) (hs : ∀ e, 0 ≤ s e) (hε : 0 ≤ ε) (h : 8 * ε < P)
    (hG : G.Preconnected) (M : Set V) :
    (∃ X : (M → AddCircle P) → M → ℝ, ∀ x y, StepsWithin G s x →
      ReadsWithin P (fun a : M => x a) y ε →
        ∀ u v : M, |X y u - X y v - (x u - x v)| ≤ 2 * ε) ↔
      (reliable ⊤ (distOn G s M) P ε).Preconnected := by
  have hs' : ∀ e, 0 ≤ distOn G s M e := Sym2.ind fun a b => stepDist_nonneg hs (a : V) b
  rw [← exists_recover_all_iff_preconnected hP hs' hε h]
  refine exists_congr fun X => ⟨fun H u v x y hx hy => ?_, fun H x y hx hy u v =>
    H u v (fun a => x a) y (fun a b _ => hx.abs_sub_le (hG a b)) hy⟩
  obtain ⟨z, hz, hzx⟩ := exists_extension (x := x) hs hG fun a b => by
    by_cases hab : a = b
    · subst hab
      simpa using stepDist_nonneg hs (a : V) a
    · exact hx a b hab
  obtain rfl : (fun a : M => z a) = x := funext hzx
  exact H z y hz hy u v

/-! ### Images -/

/-- In a grid, reliable rows and a single reliable column connect everything. The steps along the
other columns may be as large as they like. -/
theorem reliable_boxProd_preconnected {A : SimpleGraph V} {B : SimpleGraph W} {s : Sym2 (V × W) → ℝ}
    (hA : A.Preconnected) (hB : B.Preconnected) (a₀ : V)
    (hrow : ∀ a a' b, A.Adj a a' → 2 * s s((a, b), (a', b)) + 4 * ε < P)
    (hcol : ∀ b b', B.Adj b b' → 2 * s s((a₀, b), (a₀, b')) + 4 * ε < P) :
    (reliable (A □ B) s P ε).Preconnected := by
  have h₁ : ∀ a b, (reliable (A □ B) s P ε).Reachable (a, b) (a₀, b) := fun a b =>
    (hA a a₀).map (⟨fun c => (c, b), fun {c d} hcd => ⟨by simpa using hcd, hrow c d b hcd⟩⟩ :
      A →g reliable (A □ B) s P ε)
  have h₂ : ∀ b b', (reliable (A □ B) s P ε).Reachable (a₀, b) (a₀, b') := fun b b' =>
    (hB b b').map (⟨fun c => (a₀, c), fun {c d} hcd => ⟨by simpa using hcd, hcol c d hcd⟩⟩ :
      B →g reliable (A □ B) s P ε)
  rintro ⟨a, b⟩ ⟨a', b'⟩
  exact (h₁ a b).trans ((h₂ b b').trans (h₁ a' b').symm)

end WaveLib.Sampling
