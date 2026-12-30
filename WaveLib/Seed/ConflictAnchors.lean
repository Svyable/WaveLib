-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.Seed.BinaryDesign

/-!
# Bounded adaptivity from a small set of reference states

For a pair with different targets, consider all queries separating it.
If that set always contains the separating queries of some conflicting
pair touching a reference state, it suffices to record the path of each
reference state. Binary linear codes give a one-reference example.
In a chain of thresholds on 2n levels the minimum is exactly n.
-/

@[expose] public section
namespace WaveLib.Experiment

variable {Θ Q Y : Type*}

/-- Every target conflict dominates one incident to a reference state. -/
def Anchors (live : Θ → Prop) (test : Θ → Q → Bool) (target : Θ → Y)
    (refs : Finset Θ) : Prop :=
  ∀ x, live x → ∀ y, live y → target x ≠ target y →
    ∃ a ∈ refs, live a ∧ ∃ b, live b ∧ target a ≠ target b ∧
      ∀ q, test a q ≠ test b q → test x q ≠ test y q

/-- Queries on just the branch taken by a particular state. -/
def Plan.path [DecidableEq Q] (bits : Q → Bool) : Plan Q Y → Finset Q
  | .done _ => ∅
  | .ask q l r => insert q (if bits q then r.path bits else l.path bits)

theorem Plan.path_card [DecidableEq Q] (bits : Q → Bool) (p : Plan Q Y) :
    (p.path bits).card ≤ p.depth := by
  induction p with
  | done y => simp [Plan.path, Plan.depth]
  | ask q l r hl hr =>
    rw [Plan.path, Plan.depth]
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    split
    · exact hr.trans (le_max_right _ _)
    · exact hl.trans (le_max_left _ _)

theorem Plan.path_congr [DecidableEq Q] (p : Plan Q Y) (u v : Q → Bool)
    (h : ∀ q ∈ p.path u, u q = v q) : p.run u = p.run v := by
  induction p with
  | done y => rfl
  | ask q l r hl hr =>
    rw [Plan.path] at h
    rw [Plan.run, Plan.run, ← h q (Finset.mem_insert_self _ _)]
    cases e : u q with
    | false =>
      simp only [e, Bool.false_eq_true, ite_false] at h
      exact hl (fun i hi => h i (Finset.mem_insert_of_mem hi))
    | true =>
      simp only [e, ite_true] at h
      exact hr (fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- At most one path per anchor is needed, even for infinite state spaces. -/
theorem Anchors.fixed {live : Θ → Prop} {test : Θ → Q → Bool} {target : Θ → Y}
    {refs : Finset Θ} (h : Anchors live test target refs)
    {p : Plan Q Y} (hp : Correct live test target p) :
    ∃ s : Finset Q, s.card ≤ refs.card * p.depth ∧ Covers live test target s := by
  classical
  let path := fun a => p.path (test a)
  refine ⟨refs.biUnion path, ?_, ?_⟩
  · calc
      _ ≤ ∑ a ∈ refs, (path a).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ refs, p.depth := Finset.sum_le_sum fun a _ => p.path_card (test a)
      _ = _ := by simp
  · intro x hx y hy ne
    obtain ⟨a,ha,la,b,lb,diff,sub⟩ := h x hx y hy ne
    by_contra missed
    apply diff
    rw [← hp a la, ← hp b lb]
    apply p.path_congr
    intro q hq
    exact Classical.byContradiction fun d =>
      missed ⟨q,Finset.mem_biUnion.mpr ⟨a,ha,hq⟩,sub q d⟩

/-- Boundedly many anchors uniformly rule out unbounded advantage. -/
theorem bounded_of_anchors [Nonempty Y] {models : ℕ → Θ → Prop}
    {test : Θ → Q → Bool} {target : Θ → Y} {m : ℕ}
    (h : ∀ i, ∃ refs : Finset Θ, refs.card ≤ m ∧ Anchors (models i) test target refs) :
    ¬ Unbounded models test target := by
  intro gap
  obtain ⟨i,p,hp,hf⟩ := gap m
  obtain ⟨refs,hr,ha⟩ := h i
  obtain ⟨s,hs,hc⟩ := ha.fixed hp
  exact hf s (hs.trans (Nat.mul_le_mul_right _ hr)) ((fixed_decoder_iff _ _ _ _).mpr hc)

/-- In a binary code containing zero and closed under XOR, every disagreement
can be translated to a disagreement with zero. The result is uniform over all
coordinate strategies, and allows infinite coordinate sets. -/
theorem xor_anchors (code : (Q → Bool) → Prop) (zero : code (fun _ => false))
    (closed : ∀ x, code x → ∀ y, code y → code (fun q => xor (x q) (y q))) :
    Anchors code (fun x q => x q) id {fun _ => false} := by
  intro x hx y hy ne
  refine ⟨fun _ => false, Finset.mem_singleton_self _, zero,
    fun q => xor (x q) (y q), closed x hx y hy, ?_, ?_⟩
  · intro e
    apply ne
    change x = y
    funext q
    have eq : false = xor (x q) (y q) := congrFun e q
    revert eq
    cases x q <;> cases y q <;> decide
  · intro q d e
    suffices eq : false = xor (x q) (y q) from d eq
    rw [show x q = y q from e]
    cases y q <;> rfl

theorem xor_no_advantage {code : (Q → Bool) → Prop} (zero : code (fun _ => false))
    (closed : ∀ x, code x → ∀ y, code y → code (fun q => xor (x q) (y q)))
    {p : Plan Q (Q → Bool)} (hp : Correct code (fun x q => x q) id p) :
    ∃ s : Finset Q, s.card ≤ p.depth ∧ Covers code (fun x q => x q) id s := by
  obtain ⟨s,hs,hc⟩ := (xor_anchors code zero closed).fixed hp
  exact ⟨s,by simpa using hs,hc⟩

/-- Adjacent levels force at least one reference per disjoint pair.
Conversely the even levels suffice. -/
theorem threshold_anchors_iff (n m : ℕ) :
    (∃ refs : Finset ℕ, refs.card ≤ m ∧ Anchors (fun x => x < 2*n) above id refs) ↔
      n ≤ m := by
  constructor
  · rintro ⟨refs,hm,h⟩
    have incl : Finset.range n ⊆ refs.image (fun a => a / 2) := by
      intro i hi
      rw [Finset.mem_range] at hi
      obtain ⟨a,ha,_,b,_,ne,sub⟩ := h (2*i) (by omega) (2*i+1) (by omega) (by simp)
      change a ≠ b at ne
      refine Finset.mem_image.mpr ⟨a,ha,?_⟩
      rcases lt_or_gt_of_ne ne with hab | hba
      · have t := sub a (by simp [above, hab])
        simp [above] at t
        omega
      · have t := sub (a-1) (by simp [above]; omega)
        simp [above] at t
        omega
    have hcard := (Finset.card_le_card incl).trans (Finset.card_image_le.trans hm)
    rwa [Finset.card_range] at hcard
  · intro hm
    refine ⟨(Finset.range n).image (fun i => 2*i), ?_, ?_⟩
    · exact Finset.card_image_le.trans (by simpa using hm)
    intro x hx y hy ne
    change x ≠ y at ne
    let z := min x y
    have hz : z + 1 < 2*n := by unfold z; omega
    by_cases he : z = 2 * (z/2)
    · refine ⟨z,Finset.mem_image.mpr ⟨z/2, Finset.mem_range.mpr (by omega), he.symm⟩,
        by omega,z+1,hz,by simp,?_⟩
      intro q hq
      simp [above] at hq ⊢
      unfold z at *
      omega
    · have even : 2 * ((z+1)/2) = z+1 := by omega
      refine ⟨z+1,Finset.mem_image.mpr ⟨(z+1)/2, Finset.mem_range.mpr (by omega), even⟩,
        hz,z,by omega,by simp,?_⟩
      intro q hq
      simp [above] at hq ⊢
      unfold z at *
      omega

end WaveLib.Experiment
