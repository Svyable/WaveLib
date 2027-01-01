-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.Seed.DecisionCompression
public import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic

/-!
# Calibrated recovery of undetectable block motion

Independent WaveLib client of the block-motion mechanism in Ranbaixin,
`three-weight-code-involutions/results/switch-motion`, MIT, exact revision
13e2b7fdbfef9f06c5801627ee7016cc14a3825e. No donor Lean code imported.

The measurement is a pairwise color matrix on an additive exponent-two
group. A calibrated mask probe returns the actual switch bit at a specified
point. The theorem concerns exact noiseless observations, not physical waves.
-/

@[expose] public section

namespace WaveLib.Experiment.CosetProbes

variable {G Q C : Type*}

/-- Masks constant on the fibers of a given calibrated block label. -/
def FiberConstant (label : G → Q) (f : G → Bool) : Prop :=
  ∀ x y, label x = label y → f x = f y

/-- Each state has a probed point in its own block. -/
def HitsFibers (label : G → Q) (s : Finset G) : Prop :=
  ∀ x, ∃ y ∈ s, label y = label x

/-- Point probes identify every block-constant bit mask exactly when they hit
every nonempty fiber. No extra color statistic can help if it is constant
throughout the model class. -/
theorem fiber_refines_iff (label : G → Q) (s : Finset G)
    (background : (G → Bool) → C)
    (hinv : ∀ f, FiberConstant label f → background f = background (fun _ => false)) :
    RefinesOn (FiberConstant label)
      (fun f => (background f, observe (fun mask g => mask g) s f)) id ↔
      HitsFibers label s := by
  classical
  constructor
  · intro h x
    by_contra miss
    let f : G → Bool := fun _ => false
    let k : G → Bool := fun y => decide (label y = label x)
    have hf : FiberConstant label f := fun _ _ _ => rfl
    have hk : FiberConstant label k := by
      intro y z hyz
      simp only [k, hyz]
    have he : (background f, observe (fun mask g => mask g) s f) =
        (background k, observe (fun mask g => mask g) s k) := by
      apply Prod.ext
      · exact (hinv f hf).trans (hinv k hk).symm
      · funext y
        have hn : label y.val ≠ label x := fun hz => miss ⟨y.val, y.property, hz⟩
        simp [observe, f, k, hn]
    have bad := congrFun (h f hf k hk he) x
    change false = decide (label x = label x) at bad
    simp at bad
  · intro h f hf k hk he
    funext x
    obtain ⟨y, hy, hl⟩ := h x
    have hv := congrFun (congrArg Prod.snd he) ⟨y, hy⟩
    change f y = k y at hv
    exact (hf y x hl).symm.trans (hv.trans (hk y x hl))

/-- Equivalent decoder statement in WaveLib's existing information-order API. -/
theorem fiber_decoder_iff (label : G → Q) (s : Finset G)
    (background : (G → Bool) → C)
    (hinv : ∀ f, FiberConstant label f → background f = background (fun _ => false)) :
    (∃ d : C × (↥s → Bool) → (G → Bool),
      ∀ f, FiberConstant label f → d (background f, observe (fun mask g => mask g) s f) = f) ↔
      HitsFibers label s := by
  exact (factor_iff (FiberConstant label) _ id).symm.trans
    (fiber_refines_iff label s background hinv)

/-- Surjectivity means the label type has no fictitious empty blocks. -/
theorem probe_count_lower [Fintype Q] [DecidableEq Q] (label : G → Q)
    (hlabel : Function.Surjective label) (s : Finset G) (hs : HitsFibers label s) :
    Fintype.card Q ≤ s.card := by
  have he : s.image label = Finset.univ := by
    ext q
    constructor
    · intro _
      exact Finset.mem_univ q
    · intro _
      obtain ⟨x, hx⟩ := hlabel q
      obtain ⟨y, hy, hyl⟩ := hs x
      exact Finset.mem_image.mpr ⟨y, hy, hyl.trans hx⟩
  calc
    Fintype.card Q = (s.image label).card := by rw [he, Finset.card_univ]
    _ ≤ s.card := Finset.card_image_le

/-- A representative section supplies a probe set of exactly the number of
nonempty block labels, attaining the lower bound. -/
theorem probe_count_attained [Fintype Q] [DecidableEq G] (label : G → Q)
    (hlabel : Function.Surjective label) :
    ∃ s : Finset G, HitsFibers label s ∧ s.card = Fintype.card Q := by
  classical
  let lift : Q → G := fun q => (hlabel q).choose
  have hl (q : Q) : label (lift q) = q := (hlabel q).choose_spec
  have hi : Function.Injective lift := by
    intro a b he
    exact (hl a).symm.trans ((congrArg label he).trans (hl b))
  refine ⟨Finset.univ.map ⟨lift, hi⟩, ?_, by simp⟩
  intro x
  refine ⟨lift (label x), Finset.mem_map.mpr ⟨label x, Finset.mem_univ _, rfl⟩, hl _⟩

section Group

variable [AddCommGroup G]

/-- The calibrated switch moves each point by the one permitted displacement
or leaves it fixed. -/
def move (u : G) (f : G → Bool) (x : G) : G :=
  if f x then x + u else x

/-- Full pairwise color report on the switched labels. -/
def colors (A : G → C) (u : G) (f : G → Bool) : G → G → C :=
  fun x y => A (move u f x + move u f y)

/-- Fiber labels are calibrated by a subgroup: in exponent two,
the sum belongs to the subgroup exactly for two points in the same coset. -/
def LabelsCosets (H : AddSubgroup G) (label : G → Q) : Prop :=
  ∀ x y, label x = label y ↔ x + y ∈ H

/-- On coset-constant masks, pairwise color readings cannot distinguish motion
when every color-changing direction is inside the subgroup. -/
theorem colors_invariant (A : G → C) (u : G) (H : AddSubgroup G) (label : G → Q)
    (htwo : ∀ x : G, x + x = 0)
    (hlabel : LabelsCosets H label)
    (hchange : ∀ v, A (v + u) ≠ A v → v ∈ H)
    (f : G → Bool) (hf : FiberConstant label f) :
    colors A u f = colors A u (fun _ => false) := by
  funext x y
  have hshift (hne : f x ≠ f y) : A (x+y+u) = A (x+y) := by
    by_contra hn
    exact hne (hf x y ((hlabel x y).mpr (hchange (x+y) hn)))
  have hcancel : x + u + (y + u) = x + y := by
    calc
      x + u + (y + u) = x + y + (u + u) := by abel
      _ = x + y := by rw [htwo u, add_zero]
  cases hx : f x <;> cases hy : f y
  · simp [colors, move, hx, hy]
  · have hs := hshift (by simp [hx, hy])
    simpa [colors, move, hx, hy, add_assoc] using hs
  · have hs := hshift (by simp [hx, hy])
    have he : x + u + y = x + y + u := by abel
    simpa [colors, move, hx, hy, he] using hs
  · simp [colors, move, hx, hy, hcancel]

/-- No color information is lost by such a switch, yet the actual switched
mask needs a probe in every coset. This is an identification claim on the
coset-constant model class, not a claim about arbitrary physical permutations. -/
theorem coset_refines_iff (A : G → C) (u : G) (H : AddSubgroup G) (label : G → Q)
    (htwo : ∀ x : G, x + x = 0)
    (hlabel : LabelsCosets H label)
    (hchange : ∀ v, A (v + u) ≠ A v → v ∈ H)
    (s : Finset G) :
    RefinesOn (FiberConstant label)
      (fun f => (colors A u f, observe (fun mask g => mask g) s f)) id ↔
      ∀ x, ∃ y ∈ s, y + x ∈ H := by
  rw [fiber_refines_iff label s (colors A u)
    (colors_invariant A u H label htwo hlabel hchange)]
  change (∀ x, ∃ y ∈ s, label y = label x) ↔ ∀ x, ∃ y ∈ s, y + x ∈ H
  constructor
  · intro h x
    obtain ⟨y, hy, e⟩ := h x
    exact ⟨y, hy, (hlabel y x).mp e⟩
  · intro h x
    obtain ⟨y, hy, e⟩ := h x
    exact ⟨y, hy, (hlabel y x).mpr e⟩

/-- If the shift itself belongs to the subgroup, every live switch is an
involution; this excludes arbitrary bit masks which need not act bijectively. -/
theorem move_involutive (u : G) (H : AddSubgroup G) (label : G → Q)
    (htwo : ∀ x : G, x + x = 0) (hu : u ∈ H) (hlabel : LabelsCosets H label)
    (f : G → Bool) (hf : FiberConstant label f) :
    Function.Involutive (move u f) := by
  intro x
  have hsum : x + (x + u) = u := by rw [← add_assoc, htwo x, zero_add]
  have he : f x = f (x + u) := hf x _ ((hlabel x _).mpr (by simpa only [hsum] using hu))
  cases hx : f x
  · simp [move, hx]
  · have hxu : f (x + u) = true := he.symm.trans hx
    simp [move, hx, hxu, add_assoc, htwo u]

end Group

end WaveLib.Experiment.CosetProbes
