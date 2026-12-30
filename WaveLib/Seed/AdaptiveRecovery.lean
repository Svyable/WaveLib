-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.Seed.SpectralRecovery

/-!
# Adaptive measurements versus fixed Fourier masks

A deterministic decision tree can stop early or revisit a bin. Every query
may get a fresh adversarial complex error within its radius. A budget can be
any predicate on the set of distinct queried bins. The all-zero branch
certifies that one fixed mask matches the guaranteed performance of the tree.
-/

@[expose] public noncomputable section
namespace WaveLib.Spectrum.Recovery

/-- Branches are indexed by actual replies, with an array at every leaf. -/
inductive Policy (N : ℕ) where
  | finish (z : Fin N → ℂ)
  | query (k : Fin N) (next : ℂ → Policy N)

variable {N : ℕ}

/-- A possible execution on the actual time signal x. Collect the distinct
queries, even when a later reading of the same bin has a different error. -/
inductive Runs (E : Fin N → ℝ) (x : Fin N → ℂ) :
    Policy N → Finset (Fin N) → (Fin N → ℂ) → Prop where
  | finish (z) : Runs E x (.finish z) ∅ z
  | query {k : Fin N} {next : ℂ → Policy N} {a : ℂ} {s : Finset (Fin N)}
      {z : Fin N → ℂ} (ok : ‖dftBin x k - a‖ ≤ E k)
      (rest : Runs E x (next a) s z) :
      Runs E x (.query k next) (insert k s) z

variable {A E : Fin N → ℝ} {x : Fin N → ℂ}

theorem can_run (he : ∀ k, 0 ≤ E k) (x : Fin N → ℂ) (p : Policy N) :
    ∃ s z, Runs E x p s z := by
  induction p with
  | finish z => exact ⟨_, _, .finish z⟩
  | query k next ih =>
    obtain ⟨s,z,h⟩ := ih (dftBin x k)
    exact ⟨_, _, .query (a := dftBin x k) (by simpa using he k) h⟩

theorem zero_path (E : Fin N → ℝ) (p : Policy N) :
    ∃ s z, ∀ x, Observes E s x (fun _ => 0) → Runs E x p s z := by
  induction p with
  | finish z => exact ⟨∅, z, fun _ _ => .finish _⟩
  | query k next ih =>
    obtain ⟨s,z,h⟩ := ih 0
    refine ⟨insert k s, z, fun x hx => .query (a := 0)
      (hx k (Finset.mem_insert_self _ _)) (h x ?_)⟩
    exact fun j hj => hx j (Finset.mem_insert_of_mem hj)

/-- Compile a predetermined list of measurements and a decoder into a tree.
If a bin repeats, retain its first reply. -/
def batch : List (Fin N) → ((Fin N → ℂ) → Fin N → ℂ) → Policy N
  | [], D => .finish (D (fun _ => 0))
  | k :: ks, D => .query k (fun a => batch ks (fun y => D (Function.update y k a)))

theorem batch_spec (ks : List (Fin N)) (D : (Fin N → ℂ) → Fin N → ℂ)
    {s : Finset (Fin N)} {z : Fin N → ℂ} (h : Runs E x (batch ks D) s z) :
    s = ks.toFinset ∧ ∃ y, Observes E s x y ∧ z = D y := by
  induction ks generalizing D s z with
  | nil =>
    rw [batch] at h
    cases h
    exact ⟨rfl, fun _ => 0, by simp [Observes], rfl⟩
  | cons k ks ih =>
    rw [batch] at h
    cases h with
    | @query _ _ a t _ ok rest =>
      obtain ⟨ht,y,hy,e⟩ := ih _ rest
      refine ⟨by rw [List.toFinset_cons, ht], Function.update y k a, ?_, e⟩
      intro j hj
      by_cases hkj : j = k
      · subst j
        rw [Function.update_self]
        exact ok
      rw [Function.update_of_ne hkj]
      exact hy j ((Finset.mem_insert.mp hj).resolve_left hkj)

/-- The constraint need hold only on executions consistent with a possible input. -/
def Guarantees (A E : Fin N → ℝ) (allowed : Finset (Fin N) → Prop)
    (C : ℝ) (p : Policy N) : Prop :=
  ∀ x, Admissible A x → ∀ s z, Runs E x p s z → allowed s ∧ loss x z ≤ C

/-- No advantage from adaptive queries in the product-disc uncertainty model.
The reverse implication gives a nonadaptive policy in the same operational model. -/
theorem adaptive_iff [NeZero N] (ha : ∀ k, 0 ≤ A k) (he : ∀ k, 0 ≤ E k)
    (allowed : Finset (Fin N) → Prop) (C : ℝ) :
    (∃ p, Guarantees A E allowed C p) ↔ ∃ s, allowed s ∧ risk A E s ≤ C := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨s,z,h⟩ := zero_path E p
    have h1 := extremal_feasible ha he s (sign := 1) (by simp)
    have h2 := extremal_feasible ha he s (sign := -1) (by simp)
    have plus := hp _ h1.1 s z (h _ h1.2)
    have minus := hp _ h2.1 s z (h _ h2.2)
    have bound := (unavoidable A E s z).trans (max_le plus.2 minus.2)
    exact ⟨s, plus.1, (le_add_of_nonneg_right (loss_nonneg _ _)).trans bound⟩
  · rintro ⟨s,hs,hc⟩
    refine ⟨batch s.toList (decode A E s), ?_⟩
    intro x hx t z h
    obtain ⟨ht,y,hy,hz⟩ := batch_spec _ _ h
    rw [Finset.toList_toFinset] at ht
    subst t
    subst z
    exact ⟨hs, (decode_le hx hy).trans hc⟩

/-- Reduction in unnormalized squared risk when bin k is acquired. -/
def saving (A E : Fin N → ℝ) (k : Fin N) : ℝ :=
  A k ^ 2 - min (A k) (E k) ^ 2

/-- A threshold between the accepted and rejected savings certifies optimality.
Ties at the cutoff can be resolved either way. -/
theorem threshold_optimal {s t : Finset (Fin N)} {q : ℝ} (hq : 0 ≤ q)
    (inside : ∀ k ∈ s, q ≤ saving A E k) (outside : ∀ k ∉ s, saving A E k ≤ q)
    (size : t.card ≤ s.card) : risk A E s ≤ risk A E t := by
  have step (k : Fin N) :
      radius A E s k ^ 2 + (if k ∈ s then q else 0) ≤
      radius A E t k ^ 2 + (if k ∈ t then q else 0) := by
    by_cases hs : k ∈ s <;> by_cases ht : k ∈ t
    · simp [radius, hs, ht]
    · have h := inside k hs
      unfold saving at h
      simp only [radius, ite_eq_left hs, ite_eq_right ht]
      linarith
    · have h := outside k hs
      unfold saving at h
      simp only [radius, ite_eq_right hs, ite_eq_left ht]
      linarith
    · simp [radius, hs, ht]
  have total := Finset.sum_le_sum (s := Finset.univ) (fun k _ => step k)
  have price (u : Finset (Fin N)) :
      (∑ k, if k ∈ u then q else 0) = (u.card : ℝ) * q := by
    rw [← Finset.sum_filter]
    have eq : Finset.univ.filter (fun k => k ∈ u) = u := by ext; simp
    rw [eq, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, price s, price t] at total
  have cost := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size : (t.card : ℝ) ≤ s.card) hq
  unfold risk
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith

/-- The threshold rule is optimal even against adaptive trees of the same budget. -/
theorem optimal_iff [NeZero N] (ha : ∀ k, 0 ≤ A k) (he : ∀ k, 0 ≤ E k)
    (s : Finset (Fin N)) {q : ℝ} (hq : 0 ≤ q)
    (inside : ∀ k ∈ s, q ≤ saving A E k) (outside : ∀ k ∉ s, saving A E k ≤ q)
    (C : ℝ) :
    (∃ p, Guarantees A E (fun t => t.card ≤ s.card) C p) ↔ risk A E s ≤ C := by
  rw [adaptive_iff ha he]
  constructor
  · rintro ⟨t,ht,h⟩
    exact (threshold_optimal hq inside outside ht).trans h
  · exact fun h => ⟨s,le_rfl,h⟩

/-- With one read, the largest allowed bin gives no information.
The second bin strictly beats it, even allowing early stopping. -/
theorem three_bins (C : ℝ) :
    (∃ p, Guarantees ![5,4,1] ![5,1,1/2] (fun t => t.card ≤ 1) C p) ↔
      9 ≤ C := by
  let a : Fin 3 → ℝ := ![5,4,1]
  let e : Fin 3 → ℝ := ![5,1,1/2]
  have ha : ∀ k, 0 ≤ a k := by intro k; fin_cases k <;> norm_num [a]
  have he : ∀ k, 0 ≤ e k := by intro k; fin_cases k <;> norm_num [e]
  have hi : ∀ k ∈ ({1} : Finset (Fin 3)), (1 : ℝ) ≤ saving a e k := by
    intro k hk
    rw [Finset.mem_singleton] at hk
    subst k
    norm_num [saving, a, e, min_def]
  have ho : ∀ k ∉ ({1} : Finset (Fin 3)), saving a e k ≤ 1 := by
    intro k hk
    fin_cases k
    · norm_num [saving, a, e, min_def]
    · exact (hk (Finset.mem_singleton_self _)).elim
    · norm_num [saving, a, e, min_def]
  have val : risk a e {1} = 9 := by
    norm_num [risk, radius, a, e, Fin.sum_univ_three, min_def]
  have h := optimal_iff ha he {1} (by norm_num : (0 : ℝ) ≤ 1) hi ho C
  rw [val, Finset.card_singleton] at h
  exact h

theorem largest_bin_fails :
    risk ![5,4,1] ![5,1,1/2] ({0} : Finset (Fin 3)) = 14 := by
  norm_num [risk, radius, Fin.sum_univ_three, min_def]

end WaveLib.Spectrum.Recovery
