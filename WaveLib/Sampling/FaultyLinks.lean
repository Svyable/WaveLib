/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: 0BSD
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import WaveLib.Sampling.UnwrapNetwork

/-! # Differences over a network when some links are badly wrong

Every edge of a graph measures the difference `x a - x b` between its ends: the offset between two
clocks, the height between two survey points, the angle between two buses. A good reading on the
edge `e` is off by at most `η e`. Up to `k` readings are bad and may show anything, and nothing says
which ones they are. The quantity to recover is `x u - x v`.

* `exists_recoversBlind_iff`: some decoder is right within `C` if and only if, whichever `2 * k`
  edges are deleted, a walk from `u` to `v` with total error bound at most `C` remains (for
  infinite networks, walks whose bounds come as close to `C` as you like).
* `exists_recoversBlind_iff_informed`: so not knowing which `k` readings are bad costs exactly as
  much as losing twice as many links and knowing which.
* `exists_recoversBlind_of_routes`: `2 * k + 1` routes that share no edge are enough, and the error
  is then at most that of the longest one.
* `isLeast_blindError`: the best worst-case error is the largest distance between `u` and `v` left
  after deleting `2 * k` edges.
* `exists_bounded_iff_isEdgeReachable`: there is a finite error at all if and only if `u` and `v`
  stay connected after any `2 * k` deletions.
* `exists_recoversBlind_top_iff`: if all pairs among `n` points are measured, `k ≥ 1` bad readings
  can be repaired if and only if `2 * k + 2 ≤ n`, and then the best error is `2 * ε` for every such
  `k`, twice the error of one good reading.

The doubling is the usual one for errors against erasures in coding theory, and for real-valued
linear measurements it is in E. J. Candès and T. Tao, *Decoding by linear programming*, IEEE Trans.
Inform. Theory 51 (2005), and in H. Fawzi, P. Tabuada and S. Diggavi, *Secure estimation and
control for cyber-physical systems under adversarial attacks*, IEEE Trans. Automat. Control 59
(2014). Cuts as the weak spots of a measured network are standard for power grids: K. C. Sou,
H. Sandberg and K. H. Johansson, *Electric power network security analysis via minimum cut
relaxation*, CDC (2011). Largest distances after deletions are studied as fault diameters:
M. S. Krishnamoorthy and B. Krishnamurthy, *Fault diameter of interconnection networks*, Comput.
Math. Appl. 13 (1987). What this file adds is the exact error when the good readings have errors
too, and that it is such a distance.

The bounds are deterministic, and the decoder is the centre of all values that the readings allow.
Nothing is said about random errors or about how fast that centre can be computed.
-/

@[expose] public section

noncomputable section

open SimpleGraph

namespace WaveLib.Sampling

variable {V : Type*} {G H : SimpleGraph V} {η : Sym2 V → ℝ} {F F' : Set (Sym2 V)} {ε C : ℝ}
  {k m : ℕ} {u v : V}

/-- `y a b` is the reading of `x a - x b` on the edge between `a` and `b`. It is off by at most
`η s(a, b)`, except on the edges in `F`, where it may be anything. -/
def ReadsOutside (G : SimpleGraph V) (η : Sym2 V → ℝ) (F : Set (Sym2 V)) (x : V → ℝ)
    (y : V → V → ℝ) : Prop :=
  (∀ a b, y a b = -y b a) ∧
    ∀ a b, (G.deleteEdges F).Adj a b → |y a b - (x a - x b)| ≤ η s(a, b)

/-- `D` is right within `C` whenever at most `k` readings are bad. It is not told which. -/
def RecoversBlind (G : SimpleGraph V) (η : Sym2 V → ℝ) (k : ℕ) (u v : V)
    (D : (V → V → ℝ) → ℝ) (C : ℝ) : Prop :=
  ∀ (F : Set (Sym2 V)) x y, F.encard ≤ k → ReadsOutside G η F x y → |D y - (x u - x v)| ≤ C

/-- `D` is right within `C` whenever at most `k` readings are bad and it is told which. -/
def RecoversInformed (G : SimpleGraph V) (η : Sym2 V → ℝ) (k : ℕ) (u v : V)
    (D : Set (Sym2 V) → (V → V → ℝ) → ℝ) (C : ℝ) : Prop :=
  ∀ (F : Set (Sym2 V)) x y, F.encard ≤ k → ReadsOutside G η F x y → |D F y - (x u - x v)| ≤ C

/-! ### Two states with the same readings -/

/-- A value can be read off within `C` if and only if states with the same record never have values
further than `2 * C` apart. -/
theorem exists_decoder_iff {X Y : Type*} (R : X → Y → Prop) (T : X → ℝ) (C : ℝ) :
    (∃ D : Y → ℝ, ∀ x y, R x y → |D y - T x| ≤ C) ↔
      ∀ x x' y, R x y → R x' y → T x - T x' ≤ 2 * C := by
  refine ⟨fun ⟨D, hD⟩ x x' y h h' => ?_, fun h => ?_⟩
  · have h₁ := abs_le.mp (hD x y h)
    have h₂ := abs_le.mp (hD x' y h')
    linarith
  · refine ⟨fun y => sInf (T '' {x | R x y}) + C, fun x y hx => ?_⟩
    have hlow : T x - 2 * C ∈ lowerBounds (T '' {x | R x y}) := by
      rintro _ ⟨x', hx', rfl⟩
      linarith [h x x' y hx hx']
    have hmem : T x ∈ T '' {x | R x y} := ⟨x, hx, rfl⟩
    have h₁ := csInf_le ⟨_, hlow⟩ hmem
    have h₂ := le_csInf ⟨_, hmem⟩ hlow
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Half the difference of two states with the same readings respects the error bound of every edge
that is good for both. -/
theorem ReadsOutside.stepsWithin {x x' : V → ℝ} {y : V → V → ℝ} (h : ReadsOutside G η F x y)
    (h' : ReadsOutside G η F' x' y) :
    StepsWithin (G.deleteEdges (F ∪ F')) η fun a => (x a - x' a) / 2 := fun a b hab => by
  rw [deleteEdges_adj, Set.mem_union, not_or] at hab
  have h₁ := abs_le.mp (h.2 a b (deleteEdges_adj.mpr ⟨hab.1, hab.2.1⟩))
  have h₂ := abs_le.mp (h'.2 a b (deleteEdges_adj.mpr ⟨hab.1, hab.2.2⟩))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Conversely a state and its negative can have the same readings, each with its own bad set. -/
theorem exists_readsOutside_neg (hη : ∀ e, 0 ≤ η e) {z : V → ℝ}
    (hz : StepsWithin (G.deleteEdges (F ∪ F')) η z) :
    ∃ y, ReadsOutside G η F z y ∧ ReadsOutside G η F' (fun a => -z a) y := by
  classical
  let y : V → V → ℝ := fun a b =>
    if s(a, b) ∈ F then -(z a - z b) else if s(a, b) ∈ F' then z a - z b else 0
  have hy : ∀ a b, y a b = -y b a := fun a b => by
    simp only [y, Sym2.eq_swap (a := b) (b := a)]
    split_ifs <;> ring
  refine ⟨y, ⟨hy, fun a b hab => ?_⟩, hy, fun a b hab => ?_⟩
  · rw [deleteEdges_adj] at hab
    simp only [y, hab.2, ite_false]
    split_ifs with hF'
    · simpa using hη _
    · rw [zero_sub, abs_neg]
      exact hz a b (deleteEdges_adj.mpr ⟨hab.1, by simp [hab.2, hF']⟩)
  · rw [deleteEdges_adj] at hab
    simp only [y, hab.2, ite_false]
    split_ifs with hF
    · rw [show -(z a - z b) - (-z a - -z b) = 0 by ring, abs_zero]
      exact hη _
    · rw [show (0 : ℝ) - (-z a - -z b) = z a - z b by ring]
      exact hz a b (deleteEdges_adj.mpr ⟨hab.1, by simp [hab.2, hF]⟩)

/-- All signals with the given step bounds change by at most `C` from `v` to `u` if and only if the
network joins the two and their distance is at most `C`. -/
theorem forall_stepsWithin_sub_le_iff (hη : ∀ e, 0 ≤ η e) :
    (∀ z, StepsWithin H η z → z u - z v ≤ C) ↔ H.Reachable u v ∧ stepDist H η u v ≤ C := by
  classical
  refine ⟨fun h => ⟨?_, ?_⟩, fun h z hz => ((le_abs_self _).trans (hz.abs_sub_le h.1)).trans h.2⟩
  · by_contra hn
    have h₁ := h (fun a => if H.Reachable a v then 0 else |C| + 1) fun a b hab => by
      have : H.Reachable a v ↔ H.Reachable b v :=
        ⟨fun ha => hab.symm.reachable.trans ha, fun hb => hab.reachable.trans hb⟩
      simpa [this] using hη _
    simp only [hn, Reachable.refl v, ite_true, ite_false] at h₁
    linarith [le_abs_self C]
  · simpa [stepDist_self hη] using h _ (stepsWithin_stepDist hη v)

/-! ### Which decoders exist -/

/-- **When the bad links are known.** They are as good as deleted. -/
theorem exists_recoversInformed_iff (hη : ∀ e, 0 ≤ η e) :
    (∃ D, RecoversInformed G η m u v D C) ↔ ∀ F : Set (Sym2 V), F.encard ≤ m →
      (G.deleteEdges F).Reachable u v ∧ stepDist (G.deleteEdges F) η u v ≤ C := by
  have key : ∀ F, (∃ D : (V → V → ℝ) → ℝ, ∀ x y, ReadsOutside G η F x y →
      |D y - (x u - x v)| ≤ C) ↔
      (G.deleteEdges F).Reachable u v ∧ stepDist (G.deleteEdges F) η u v ≤ C := fun F => by
    rw [exists_decoder_iff (ReadsOutside G η F) (fun x => x u - x v),
      ← forall_stepsWithin_sub_le_iff hη]
    refine ⟨fun h z hz => ?_, fun h x x' y hx hx' => ?_⟩
    · rw [← Set.union_self F] at hz
      obtain ⟨y, h₁, h₂⟩ := exists_readsOutside_neg hη hz
      linarith [h _ _ y h₁ h₂]
    · have h₁ := hx.stepsWithin hx'
      rw [Set.union_self] at h₁
      linarith [h _ h₁]
  refine ⟨fun ⟨D, hD⟩ F hF => (key F).mp ⟨D F, fun x y h => hD F x y hF h⟩, fun h => ?_⟩
  have h' : ∀ F : Set (Sym2 V), ∃ D : (V → V → ℝ) → ℝ, F.encard ≤ m → ∀ x y,
      ReadsOutside G η F x y → |D y - (x u - x v)| ≤ C := fun F => by
    by_cases hF : F.encard ≤ m
    · obtain ⟨D, hD⟩ := (key F).mpr (h F hF)
      exact ⟨D, fun _ => hD⟩
    · exact ⟨0, fun hF' => absurd hF' hF⟩
  choose D hD using h'
  exact ⟨D, fun F x y hF h => hD F hF x y h⟩

/-- A set of at most `2 * k` edges is the union of two sets of at most `k`. -/
theorem exists_union_eq_of_encard_le (hF : F.encard ≤ (2 * k : ℕ)) :
    ∃ A B : Set (Sym2 V), A.encard ≤ k ∧ B.encard ≤ k ∧ A ∪ B = F := by
  obtain hk | hk := le_total F.encard k
  · exact ⟨F, ∅, hk, by simp, by simp⟩
  · obtain ⟨A, hA, hAk⟩ := Set.exists_subset_encard_eq hk
    refine ⟨A, F \ A, hAk.le, ?_, Set.union_sdiff_cancel hA⟩
    have h := Set.encard_sdiff_add_encard_of_subset hA
    rw [hAk] at h
    rw [← h, two_mul, Nat.cast_add] at hF
    exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top k)).mp hF

/-- **When the bad links are not known.** A decoder that is right within `C` exists if and only if
`u` and `v` stay joined at distance at most `C` whichever `2 * k` links are deleted. -/
theorem exists_recoversBlind_iff (hη : ∀ e, 0 ≤ η e) :
    (∃ D, RecoversBlind G η k u v D C) ↔ ∀ F : Set (Sym2 V), F.encard ≤ (2 * k : ℕ) →
      (G.deleteEdges F).Reachable u v ∧ stepDist (G.deleteEdges F) η u v ≤ C := by
  have hswap : (∃ D, RecoversBlind G η k u v D C) ↔ ∃ D : (V → V → ℝ) → ℝ, ∀ x y,
      (∃ F : Set (Sym2 V), F.encard ≤ k ∧ ReadsOutside G η F x y) → |D y - (x u - x v)| ≤ C :=
    exists_congr fun D => ⟨fun h x y ⟨F, hF, hy⟩ => h F x y hF hy,
      fun h F x y hF hy => h x y ⟨F, hF, hy⟩⟩
  rw [hswap, exists_decoder_iff _ fun x : V → ℝ => x u - x v]
  refine ⟨fun h F hF => (forall_stepsWithin_sub_le_iff hη).mp fun z hz => ?_, fun h => ?_⟩
  · obtain ⟨A, B, hA, hB, rfl⟩ := exists_union_eq_of_encard_le hF
    obtain ⟨y, h₁, h₂⟩ := exists_readsOutside_neg hη hz
    linarith [h _ _ y ⟨A, hA, h₁⟩ ⟨B, hB, h₂⟩]
  · rintro x x' y ⟨A, hA, hx⟩ ⟨B, hB, hx'⟩
    have hAB : (A ∪ B).encard ≤ (2 * k : ℕ) := by
      rw [two_mul, Nat.cast_add]
      exact (Set.encard_union_le A B).trans (add_le_add hA hB)
    linarith [(forall_stepsWithin_sub_le_iff hη).mpr (h _ hAB) _ (hx.stepsWithin hx')]

/-- **The price of not knowing which links are bad** is exactly twice as many lost links. -/
theorem exists_recoversBlind_iff_informed (hη : ∀ e, 0 ≤ η e) :
    (∃ D, RecoversBlind G η k u v D C) ↔ ∃ D, RecoversInformed G η (2 * k) u v D C :=
  (exists_recoversBlind_iff hη).trans (exists_recoversInformed_iff hη).symm

/-- **Separate routes are enough.** With `2 * k + 1` routes from `u` to `v` that share no edge, each
with total error bound at most `C`, some decoder is right within `C` despite `k` bad readings. -/
theorem exists_recoversBlind_of_routes (hη : ∀ e, 0 ≤ η e) (p : Fin (2 * k + 1) → G.Walk u v)
    (hp : Pairwise fun i j => (p i).edges.Disjoint (p j).edges)
    (hC : ∀ i, ((p i).edges.map η).sum ≤ C) : ∃ D, RecoversBlind G η k u v D C := by
  refine (exists_recoversBlind_iff hη).mpr fun F hF => ?_
  obtain ⟨i, hi⟩ : ∃ i, ∀ e ∈ (p i).edges, e ∉ F := by
    by_contra! hn
    choose g hg hgF using hn
    have hinj : Function.Injective g := fun i j hij => by
      by_contra hne
      exact hp hne (hg i) (hij ▸ hg j)
    have h := (Set.encard_le_encard_of_injOn (s := Set.univ) (fun i _ => hgF i)
      hinj.injOn).trans hF
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_le] at h
    omega
  have hlen := stepDist_le hη ((p i).toDeleteEdges F hi)
  rw [Walk.edges_transfer] at hlen
  exact ⟨⟨(p i).toDeleteEdges F hi⟩, hlen.trans (hC i)⟩

/-! ### The exact error -/

/-- The largest distance between `u` and `v` that deleting at most `2 * k` edges can leave. -/
def blindError (G : SimpleGraph V) (η : Sym2 V → ℝ) (k : ℕ) (u v : V) : ℝ :=
  ⨆ F : {F : Set (Sym2 V) // F.encard ≤ (2 * k : ℕ)}, stepDist (G.deleteEdges F.1) η u v

theorem reachable_deleteEdges (h : G.IsEdgeReachable (2 * k + 1 : ℕ) u v)
    (hF : F.encard ≤ (2 * k : ℕ)) : (G.deleteEdges F).Reachable u v :=
  h (hF.trans_lt (by exact_mod_cast Nat.lt_succ_self (2 * k)))

/-- **The exact error.** In a finite network where `u` and `v` stay connected after any `2 * k`
deletions, no decoder beats `blindError`, and one attains it. -/
theorem isLeast_blindError [Finite V] (hη : ∀ e, 0 ≤ η e)
    (h : G.IsEdgeReachable (2 * k + 1 : ℕ) u v) :
    IsLeast {C | ∃ D, RecoversBlind G η k u v D C} (blindError G η k u v) := by
  have : Nonempty {F : Set (Sym2 V) // F.encard ≤ (2 * k : ℕ)} := ⟨⟨∅, by simp⟩⟩
  refine ⟨(exists_recoversBlind_iff hη).mpr fun F hF => ⟨reachable_deleteEdges h hF, ?_⟩,
    fun C hC => ciSup_le fun F => ((exists_recoversBlind_iff hη).mp hC F.1 F.2).2⟩
  exact le_ciSup (f := fun F : {F : Set (Sym2 V) // F.encard ≤ (2 * k : ℕ)} =>
    stepDist (G.deleteEdges F.1) η u v) (Set.finite_range _).bddAbove ⟨F, hF⟩

/-- **When bad links can be repaired at all.** Some decoder has a finite worst-case error if and
only if `u` and `v` stay connected after any `2 * k` deletions. -/
theorem exists_bounded_iff_isEdgeReachable [Finite V] (hη : ∀ e, 0 ≤ η e) :
    (∃ C D, RecoversBlind G η k u v D C) ↔ G.IsEdgeReachable (2 * k + 1 : ℕ) u v := by
  refine ⟨fun ⟨C, hC⟩ F hF => ((exists_recoversBlind_iff hη).mp hC F ?_).1,
    fun h => ⟨_, (isLeast_blindError hη h).1⟩⟩
  rw [Nat.cast_add, Nat.cast_one] at hF
  exact Order.le_of_lt_add_one hF

/-! ### All pairs measured -/

/-- After few enough deletions from a complete network, `u` and `v` are still joined directly or
through one other point. -/
theorem exists_short_walk [Fintype V] (huv : u ≠ v) (hk : 2 * k + 2 ≤ Fintype.card V)
    (hF : F.encard ≤ (2 * k : ℕ)) :
    ((⊤ : SimpleGraph V).deleteEdges F).Adj u v ∨
      ∃ w, ((⊤ : SimpleGraph V).deleteEdges F).Adj u w ∧
        ((⊤ : SimpleGraph V).deleteEdges F).Adj w v := by
  classical
  by_contra! hn
  obtain ⟨h₀, h₁⟩ := hn
  have hmem : s(u, v) ∈ F := by simpa [deleteEdges_adj, huv] using h₀
  have hmem' : ∀ w, w ≠ u → w ≠ v → s(u, w) ∉ F → s(w, v) ∈ F := fun w hu hv hw => by
    simpa [deleteEdges_adj, hv] using h₁ w (by simp [deleteEdges_adj, hu.symm, hw])
  -- Each point other than `v` has an edge of its own in `F`.
  let g : V → Sym2 V := fun w => if w = u then s(u, v) else if s(u, w) ∈ F then s(u, w) else s(w, v)
  have hg : Set.MapsTo g {v}ᶜ F := fun w hw => by
    by_cases hu : w = u
    · simpa [g, hu] using hmem
    · by_cases hw' : s(u, w) ∈ F
      · simp [g, hu, hw']
      · simpa [g, hu, hw'] using hmem' w hu hw hw'
  have hg' : Set.InjOn g {v}ᶜ := fun w hw w' hw' h => by
    have hv : w ≠ v := hw
    have hv' : w' ≠ v := hw'
    simp only [g] at h
    split_ifs at h <;> simp only [Sym2.eq_iff] at h <;> grind
  have h₂ := (Set.encard_le_encard_of_injOn hg hg').trans hF
  have h₃ : ({v}ᶜ : Set V).encard = (Fintype.card V - 1 : ℕ) := by
    rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_compl, Set.toFinset_singleton,
      Finset.card_compl, Finset.card_singleton]
  rw [h₃, Nat.cast_le] at h₂
  omega

/-- **All pairs measured.** Among `n` points with every pair compared within `ε`, at least one and
at most `k` bad comparisons can be repaired if and only if `2 * k + 2 ≤ n`. The best error is then
`2 * ε`, whatever `k` is. -/
theorem exists_recoversBlind_top_iff [Fintype V] (huv : u ≠ v) (hk : 1 ≤ k) (hε : 0 ≤ ε) :
    (∃ D, RecoversBlind (⊤ : SimpleGraph V) (fun _ => ε) k u v D C) ↔
      2 * k + 2 ≤ Fintype.card V ∧ 2 * ε ≤ C := by
  classical
  rw [exists_recoversBlind_iff fun _ => hε]
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨hn, hC⟩ F hF => ?_⟩
  · -- Otherwise all comparisons with `u` may be bad.
    by_contra! hn
    let F : Set (Sym2 V) := (fun w => s(u, w)) '' {u}ᶜ
    have hF : F.encard ≤ (2 * k : ℕ) := by
      refine (Set.encard_image_le _ _).trans ?_
      rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_compl, Set.toFinset_singleton,
        Finset.card_compl, Finset.card_singleton, Nat.cast_le]
      omega
    obtain ⟨⟨w⟩, -⟩ := h F hF
    cases w with
    | nil => exact huv rfl
    | cons hab p =>
      rw [deleteEdges_adj] at hab
      exact hab.2 ⟨_, hab.1.ne', rfl⟩
  · have hF : ({s(u, v)} : Set (Sym2 V)).encard ≤ (2 * k : ℕ) := by
      rw [Set.encard_singleton]
      exact_mod_cast (by omega : 1 ≤ 2 * k)
    obtain ⟨hr, hd⟩ := h _ hF
    rw [stepDist_const hε hr] at hd
    have h₂ : 1 < ((⊤ : SimpleGraph V).deleteEdges {s(u, v)}).dist u v :=
      hr.one_lt_dist_of_ne_of_not_adj huv (by simp [deleteEdges_adj])
    have h₃ : (2 : ℝ) ≤ ((⊤ : SimpleGraph V).deleteEdges {s(u, v)}).dist u v := by
      exact_mod_cast h₂
    exact (mul_le_mul_of_nonneg_right h₃ hε).trans hd
  · obtain h | ⟨w, h₁, h₂⟩ := exists_short_walk huv hn hF
    · exact ⟨h.reachable, (stepDist_le (fun _ => hε) (.cons h .nil)).trans (by simp; linarith)⟩
    · exact ⟨h₁.reachable.trans h₂.reachable,
        (stepDist_le (fun _ => hε) (.cons h₁ (.cons h₂ .nil))).trans (by simp; linarith)⟩

end WaveLib.Sampling
