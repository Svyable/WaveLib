-- SPDX-License-Identifier: 0BSD
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi

/-!
# Which measurements preserve a decision?

A target may be a whole signal or just a downstream statistic. We separate
the exact information order from any choice of optimizer. The external
MathEconLib adapter consumes this same refinement relation.
-/
@[expose] public section
namespace WaveLib.Experiment

variable {Θ X Y A Q : Type*}

/-- Equal reports never collapse two different targets on the model class. -/
def RefinesOn (live : Θ → Prop) (report : Θ → X) (target : Θ → Y) : Prop :=
  ∀ x, live x → ∀ y, live y → report x = report y → target x = target y

def Refines (report : Θ → X) (target : Θ → Y) : Prop :=
  RefinesOn (fun _ => True) report target

theorem factor_iff [Nonempty Y] (live : Θ → Prop) (report : Θ → X) (target : Θ → Y) :
    RefinesOn live report target ↔
      ∃ decode : X → Y, ∀ x, live x → decode (report x) = target x := by
  classical
  constructor
  · intro h
    have good (v : X) : ∃ a, ∀ x, live x → report x = v → a = target x := by
      by_cases hit : ∃ x, live x ∧ report x = v
      · obtain ⟨x,hx,e⟩ := hit
        exact ⟨target x, fun y hy f => h x hx y hy (e.trans f.symm)⟩
      · exact ⟨Classical.arbitrary Y, fun x hx e => (hit ⟨x,hx,e⟩).elim⟩
    exact ⟨fun v => (good v).choose, fun x hx => (good _).choose_spec x hx rfl⟩
  · rintro ⟨d,hd⟩ x hx y hy e
    exact (hd x hx).symm.trans ((congrArg d e).trans (hd y hy))

theorem refines_iff [Nonempty Y] (report : Θ → X) (target : Θ → Y) :
    Refines report target ↔ ∃ decode : X → Y, ∀ x, decode (report x) = target x := by
  simpa only [Refines, true_implies] using factor_iff (fun _ => True) report target

theorem Refines.compose {r : Θ → X} {s : Θ → Y} {u : Θ → A}
    (h : Refines r s) (g : Refines s u) : Refines r u :=
  fun x hx y hy e => g x hx y hy (h x hx y hy e)

/-- A report suffices to implement every two-action rule on the target.
A single cut separating any collapsed pair witnesses failure. -/
theorem binary_rules_iff (report : Θ → X) (target : Θ → Y) :
    (∀ f : Y → Bool, ∃ d : X → Bool, ∀ x, d (report x) = f (target x)) ↔
      Refines report target := by
  classical
  constructor
  · intro h x _ y _ e
    obtain ⟨d,hd⟩ := h (fun a => decide (a = target x))
    have t := (hd y).symm.trans ((congrArg d e.symm).trans (hd x))
    have reverse : target y = target x := by simpa using t
    exact reverse.symm
  · intro h f
    apply (refines_iff report (fun x => f (target x))).mp
    exact fun x hx y hy e => congrArg f (h x hx y hy e)

/-- If the target is the entire state, the minimum report alphabet has
exactly as many letters as states. -/
theorem alphabet_lower [Fintype Θ] [Fintype X] (report : Θ → X)
    (h : Refines report id) : Fintype.card Θ ≤ Fintype.card X :=
  Fintype.card_le_of_injective report (fun x y e => h x trivial y trivial e)

/-- A fixed mask must hit the disagreement set of every conflicting pair. -/
def Covers (live : Θ → Prop) (test : Θ → Q → Bool) (target : Θ → Y)
    (s : Finset Q) : Prop :=
  ∀ x, live x → ∀ y, live y → target x ≠ target y →
    ∃ q ∈ s, test x q ≠ test y q

def observe (test : Θ → Q → Bool) (s : Finset Q) (x : Θ) : ↥s → Bool :=
  fun q => test x q.val

theorem covers_iff (live : Θ → Prop) (test : Θ → Q → Bool) (target : Θ → Y)
    (s : Finset Q) : Covers live test target s ↔
      RefinesOn live (observe test s) target := by
  classical
  constructor
  · intro h x hx y hy e
    by_contra neq
    obtain ⟨q,hq,d⟩ := h x hx y hy neq
    exact d (congrFun e ⟨q,hq⟩)
  · intro h x hx y hy neq
    by_contra hn
    apply neq
    apply h x hx y hy
    funext q
    exact Classical.byContradiction fun d => hn ⟨q,q.property,d⟩

theorem fixed_decoder_iff [Nonempty Y] (live : Θ → Prop) (test : Θ → Q → Bool)
    (target : Θ → Y) (s : Finset Q) :
    (∃ d : (↥s → Bool) → Y, ∀ x, live x → d (observe test s x) = target x) ↔
      Covers live test target s :=
  ((covers_iff live test target s).trans (factor_iff live _ target)).symm

end WaveLib.Experiment
