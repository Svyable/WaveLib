-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.Seed.DecisionCompression
public import Mathlib

/-!
# Decision depth and the largest possible binary adaptation advantage

State sets may be infinite. A query returns one noiseless bit. Costs are
worst-case tree depth and cardinality of the fixed set. Leaves may return
a statistic, so the theory includes both recovery and decision problems.
-/
@[expose] public section
namespace WaveLib.Experiment

inductive Plan (Q Y : Type*) where
  | done (a : Y)
  | ask (q : Q) (no yes : Plan Q Y)

variable {Θ Q Y : Type*}

def Plan.run (bits : Q → Bool) : Plan Q Y → Y
  | .done a => a
  | .ask q l r => if bits q then r.run bits else l.run bits

def Plan.depth : Plan Q Y → ℕ
  | .done _ => 0
  | .ask _ l r => max l.depth r.depth + 1

def Correct (live : Θ → Prop) (test : Θ → Q → Bool) (target : Θ → Y)
    (p : Plan Q Y) : Prop := ∀ x, live x → p.run (test x) = target x

/-- A recursive condition on restrictions, with no decoders. -/
def Splits (test : Θ → Q → Bool) (target : Θ → Y) : ℕ → (Θ → Prop) → Prop
  | 0, live => ∃ a, ∀ x, live x → a = target x
  | k+1, live => (∃ a, ∀ x, live x → a = target x) ∨
      ∃ q, Splits test target k (fun x => live x ∧ test x q = false) ∧
           Splits test target k (fun x => live x ∧ test x q = true)

theorem splits_iff (test : Θ → Q → Bool) (target : Θ → Y) (k : ℕ) (live : Θ → Prop) :
    Splits test target k live ↔
      ∃ p : Plan Q Y, p.depth ≤ k ∧ Correct live test target p := by
  induction k generalizing live with
  | zero =>
    rw [Splits]
    constructor
    · rintro ⟨a,h⟩
      exact ⟨.done a, le_rfl, h⟩
    · rintro ⟨p,hp,h⟩
      cases p with
      | done a => exact ⟨a,h⟩
      | ask q l r => simp [Plan.depth] at hp
  | succ k ih =>
    rw [Splits]
    constructor
    · rintro (⟨a,h⟩ | ⟨q,hl,hr⟩)
      · exact ⟨.done a, Nat.zero_le _, h⟩
      obtain ⟨l,dl,cl⟩ := (ih _).mp hl
      obtain ⟨r,dr,cr⟩ := (ih _).mp hr
      refine ⟨.ask q l r, Nat.succ_le_succ (max_le dl dr), ?_⟩
      intro x hx
      cases e : test x q with
      | false => simpa [Plan.run, e] using cl x ⟨hx,e⟩
      | true => simpa [Plan.run, e] using cr x ⟨hx,e⟩
    · rintro ⟨p,hp,h⟩
      cases p with
      | done a => exact Or.inl ⟨a,h⟩
      | ask q l r =>
        have dp := max_le_iff.mp (Nat.le_of_succ_le_succ
          (show max l.depth r.depth + 1 ≤ k+1 from hp))
        refine Or.inr ⟨q, (ih _).mpr ⟨l,dp.1,?_⟩, (ih _).mpr ⟨r,dp.2,?_⟩⟩
        · rintro x ⟨hx,e⟩
          simpa [Plan.run, e] using h x hx
        · rintro x ⟨hx,e⟩
          simpa [Plan.run, e] using h x hx

/-- Query every label used anywhere in the tree. -/
def Plan.support [DecidableEq Q] : Plan Q Y → Finset Q
  | .done _ => ∅
  | .ask q l r => insert q (l.support ∪ r.support)

theorem Plan.run_congr [DecidableEq Q] (p : Plan Q Y) (u v : Q → Bool)
    (h : ∀ q ∈ p.support, u q = v q) : p.run u = p.run v := by
  induction p with
  | done a => rfl
  | ask q l r hl hr =>
    rw [Plan.support] at h
    have left := hl (fun i hi => h i (Finset.mem_insert_of_mem (Finset.mem_union_left _ hi)))
    have right := hr (fun i hi => h i (Finset.mem_insert_of_mem (Finset.mem_union_right _ hi)))
    simp only [Plan.run, h q (Finset.mem_insert_self _ _), left, right]

theorem Plan.support_size [DecidableEq Q] (p : Plan Q Y) :
    p.support.card + 1 ≤ 2 ^ p.depth := by
  induction p with
  | done a => simp [Plan.support, Plan.depth]
  | ask q l r hl hr =>
    have lu : l.support.card + 1 ≤ 2 ^ max l.depth r.depth :=
      hl.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have ru : r.support.card + 1 ≤ 2 ^ max l.depth r.depth :=
      hr.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    rw [Plan.support, Plan.depth, pow_succ]
    have h := Finset.card_insert_le q (l.support ∪ r.support)
    have u := Finset.card_union_le l.support r.support
    omega

/-- The same fixed measurements suffice for every leaf, even on infinite models. -/
theorem simulate_fixed {test : Θ → Q → Bool} {target : Θ → Y} {live : Θ → Prop}
    {k : ℕ} (h : Splits test target k live) :
    ∃ s : Finset Q, s.card + 1 ≤ 2 ^ k ∧ Covers live test target s := by
  classical
  obtain ⟨p,d,c⟩ := (splits_iff test target k live).mp h
  refine ⟨p.support,p.support_size.trans (Nat.pow_le_pow_right (by decide) d),?_⟩
  apply (covers_iff live test target _).mpr
  intro x hx y hy e
  rw [← c x hx, ← c y hy]
  exact p.run_congr _ _ (fun q hq => congrFun e ⟨q,hq⟩)

/-- The gap can beat every fixed multiplier along a sequence of uncertainty
sets. Only queries, target labels and the model vary. -/
def Unbounded (models : ℕ → Θ → Prop) (test : Θ → Q → Bool) (target : Θ → Y) : Prop :=
  ∀ c : ℕ, ∃ i, ∃ p : Plan Q Y, Correct (models i) test target p ∧
    ∀ s : Finset Q, s.card ≤ c * p.depth →
      ¬ ∃ d : (↥s → Bool) → Y, ∀ x, models i x → d (observe test s x) = target x

/-- A decoder-free criterion. The first condition is the binary splitting
recursion, the second is a missed conflict in every small fixed design. -/
theorem unbounded_iff [Nonempty Y] (models : ℕ → Θ → Prop) (test : Θ → Q → Bool)
    (target : Θ → Y) :
    Unbounded models test target ↔ ∀ c : ℕ, ∃ i k, Splits test target k (models i) ∧
      ∀ s : Finset Q, s.card ≤ c * k → ∃ x, models i x ∧ ∃ y, models i y ∧
        target x ≠ target y ∧ ∀ q ∈ s, test x q = test y q := by
  classical
  constructor
  · intro h c
    obtain ⟨i,p,hp,hf⟩ := h c
    refine ⟨i,p.depth,(splits_iff _ _ _ _).mpr ⟨p,le_rfl,hp⟩,?_⟩
    intro s hs
    have fail : ¬ Covers (models i) test target s := fun hc =>
      hf s hs ((fixed_decoder_iff _ _ _ _).mpr hc)
    unfold Covers at fail
    push Not at fail
    exact fail
  · intro h c
    obtain ⟨i,k,hk,fail⟩ := h c
    obtain ⟨p,hd,hp⟩ := (splits_iff _ _ _ _).mp hk
    refine ⟨i,p,hp,?_⟩
    intro s hs ok
    have hc := (fixed_decoder_iff _ _ _ _).mp ok
    obtain ⟨x,hx,y,hy,ne,agree⟩ := fail s (hs.trans (Nat.mul_le_mul_left c hd))
    obtain ⟨q,hq,diff⟩ := hc x hx y hy ne
    exact diff (agree q hq)

/-- Binary comparator with a programmable integer threshold. -/
def above (x q : ℕ) : Bool := decide (q < x)

/-- The experiment at resolution k has 2^k possible levels. -/
def levels (k x : ℕ) : Prop := x < 2^k

theorem bisect (k lo : ℕ) (live : ℕ → Prop)
    (h : ∀ x, live x → lo ≤ x ∧ x < lo + 2^k) :
    Splits above id k live := by
  induction k generalizing lo live with
  | zero =>
    rw [Splits]
    refine ⟨lo,fun x hx => ?_⟩
    have hr := h x hx
    change lo = x
    omega
  | succ k ih =>
    rw [Splits]
    refine Or.inr ⟨lo + 2^k - 1, ih lo _ ?_, ih (lo + 2^k) _ ?_⟩
    · rintro x ⟨hx,e⟩
      have hr := h x hx
      have pos : 0 < (2:ℕ)^k := by positivity
      simp [above] at e
      omega
    · rintro x ⟨hx,e⟩
      have hr := h x hx
      rw [pow_succ] at hr
      simp [above] at e
      omega

theorem levels_split (k : ℕ) : Splits above id k (levels k) := by
  apply bisect k 0
  exact fun x hx => ⟨Nat.zero_le _, by simpa using (show x < 2^k from hx)⟩

/-- Adjacent levels i and i+1 differ on exactly the query i. -/
theorem mandatory {k : ℕ} {s : Finset ℕ} (h : Covers (levels k) above id s) :
    Finset.range (2^k - 1) ⊆ s := by
  intro i hi
  rw [Finset.mem_range] at hi
  obtain ⟨q,hq,hne⟩ := h i (by unfold levels; omega) (i+1)
    (by unfold levels; omega) (by simp)
  have e : q = i := by
    by_contra ne
    have t : q < i ↔ q < i+1 := by omega
    exact hne (by simp [above, t])
  exact e ▸ hq

/-- The exponential bound is sharp for every depth, including zero. -/
theorem levels_fixed_iff (k m : ℕ) :
    (∃ s : Finset ℕ, s.card ≤ m ∧ Covers (levels k) above id s) ↔ 2^k - 1 ≤ m := by
  constructor
  · rintro ⟨s,hs,h⟩
    have hmin := Finset.card_le_card (mandatory h)
    rw [Finset.card_range] at hmin
    exact hmin.trans hs
  · intro h
    obtain ⟨s,hs,hc⟩ := simulate_fixed (levels_split k)
    exact ⟨s,by omega,hc⟩

theorem levels_adaptive_iff (k d : ℕ) : Splits above id d (levels k) ↔ k ≤ d := by
  constructor
  · intro h
    obtain ⟨s,hs,hc⟩ := simulate_fixed h
    have hm := (levels_fixed_iff k s.card).mp ⟨s,le_rfl,hc⟩
    by_contra! hd
    have hlt := Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) hd
    omega
  · intro h
    obtain ⟨p,hp,c⟩ := (splits_iff _ _ _ _).mp (levels_split k)
    exact (splits_iff _ _ _ _).mpr ⟨p,hp.trans h,c⟩

theorem levels_unbounded : Unbounded levels above id := by
  intro c
  have grow : ∀ n : ℕ, 4 ≤ n → n*n ≤ 2^n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ]
      nlinarith
  let k := c + 4
  obtain ⟨p,hp,hc⟩ := (splits_iff _ _ _ _).mp (levels_split k)
  refine ⟨k,p,hc,?_⟩
  intro s hs ok
  have hfixed := (levels_fixed_iff k (c*k)).mp
    ⟨s,hs.trans (Nat.mul_le_mul_left _ hp),(fixed_decoder_iff _ _ _ _).mp ok⟩
  have hg := grow k (by omega)
  have hcmp : c*k+1 < k*k := by unfold k; nlinarith
  omega

end WaveLib.Experiment
