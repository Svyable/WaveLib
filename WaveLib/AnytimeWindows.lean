-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.AdaptiveWindows

/-! # Interruptible peak search at complete layer boundaries -/
@[expose] public section
noncomputable section
namespace WaveLib.Windows.DP
open Quantization

variable {fs : Cells} {s L B U V ε : ℝ} {i h : ℕ}

/-- Include the attained floor even if all survivors disappear. -/
def ceiling (B : ℝ) (u : List ℝ → ℝ) (live : Layer) : ℝ :=
  (insert B (live.image u)).max' (Finset.insert_nonempty _ _)

theorem ceiling_le_iff (u : List ℝ → ℝ) (live : Layer) :
    ceiling B u live ≤ U ↔ B ≤ U ∧ ∀ q ∈ live, u q ≤ U := by
  unfold ceiling
  simp [Finset.max'_le_iff]

/-- Transfer a continuation bound to every completion of a full layer.
The states here specify the semantics and need never be built by the solver. -/
theorem completion_bound
    (ok : ∀ q ∈ states fs s L i, ∀ w, |response fs s L h q w| ≤ U) :
    ∀ t ∈ states fs s L (i+h), |t.headD 0| ≤ U := by
  induction h generalizing i with
  | zero =>
    intro t ht
    exact ok t ht Fin.elim0
  | succ h ih =>
    rw [show i+(h+1) = i+1+h by omega]
    apply ih
    intro t ht w
    rw [states] at ht
    obtain ⟨⟨k,q⟩,hm,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hk,hq⟩ := Finset.mem_product.mp hm
    have z := ok q hq (Fin.cons (⟨k,hk⟩ : ↥(codes s L)) w)
    simpa only [response, Fin.cons_zero, Fin.cons_succ] using z

/-- A witnessed lower bound and universal upper bound on physical inputs. -/
def Bracket (fs : Cells) (s L B U : ℝ) : Prop :=
  (∃ x : Fin (fs.length+1) → ℝ, (∀ i, |x i| ≤ L) ∧
    |run fs (fun i => clippedQuantizer s L (x i))| = B) ∧
  ∀ x : Fin (fs.length+1) → ℝ, (∀ i, |x i| ≤ L) →
    |run fs (fun i => clippedQuantizer s L (x i))| ≤ U

/-- Any completed depth, including zero. No consistency between successive
upper bounds or quality assumption on proposals is required. -/
theorem anytime (hs : 0 < s) (hl : 0 ≤ L)
    (base : Trial s L (fs.length+1))
    (probe : ℕ → Layer → Trial s L (fs.length+1) → Trial s L (fs.length+1))
    (upper : ℕ → List ℝ → ℝ)
    (sound : ∀ j q w, |response fs s L j q w| ≤ upper j q)
    (hi : i ≤ fs.length+1) :
    let p := adaptive fs base probe upper i
    Bracket fs s L (score fs p.1)
      (ceiling (score fs p.1) (upper (fs.length+1-i)) p.2) := by
  let p := adaptive fs base probe upper i
  let u := upper (fs.length+1-i)
  let cap := ceiling (score fs p.1) u p.2
  have bounds : score fs p.1 ≤ cap ∧ ∀ q ∈ p.2, u q ≤ cap :=
    (ceiling_le_iff u p.2).mp le_rfl
  have cv := adaptive_cover base probe upper sound hi
  have ok : ∀ q ∈ states fs s L i, ∀ w,
      |response fs s L (fs.length+1-i) q w| ≤ cap := by
    intro q hq w
    rcases cv.2 q hq w with small | ⟨t,ht,le⟩
    · exact small.trans bounds.1
    exact le.trans ((sound _ _ _).trans (bounds.2 t ht))
  have all := completion_bound ok
  rw [Nat.add_sub_of_le hi] at all
  constructor
  · have hb : replay fs p.1 ∈ states fs s L (fs.length+1) :=
      (reachable fs _ _).mpr ⟨p.1,rfl⟩
    obtain ⟨x,hx,e⟩ := (exact_outputs hs hl fs _).mp ⟨_,hb,rfl⟩
    exact ⟨x,hx,congrArg abs e⟩
  intro x hx
  obtain ⟨t,ht,e⟩ := (exact_outputs hs hl fs _).mpr ⟨x,hx,rfl⟩
  exact (congrArg abs e).symm.le.trans (all t ht)

theorem Bracket.ordered (c : Bracket fs s L B U) : B ≤ U := by
  obtain ⟨x,hx,e⟩ := c.1
  exact e.symm.le.trans (c.2 x hx)

/-- Keep the tighter ceiling even when the newest enclosure is looser. -/
theorem Bracket.tighten {D : ℝ} (old : Bracket fs s L D V)
    (now : Bracket fs s L B U) : Bracket fs s L B (min V U) :=
  ⟨now.1, fun x hx => le_min (old.2 x hx) (now.2 x hx)⟩

theorem Bracket.tolerance (c : Bracket fs s L B U) (gap : U - B ≤ ε) :
    ∃ x : Fin (fs.length+1) → ℝ, (∀ i, |x i| ≤ L) ∧
      ∀ y : Fin (fs.length+1) → ℝ, (∀ i, |y i| ≤ L) →
        |run fs (fun i => clippedQuantizer s L (y i))| -
        |run fs (fun i => clippedQuantizer s L (x i))| ≤ ε := by
  obtain ⟨x,hx,e⟩ := c.1
  refine ⟨x,hx,fun y hy => ?_⟩
  rw [e]
  exact (sub_le_sub (c.2 y hy) (le_refl B)).trans gap

/-- At zero gap the witness decides every headroom budget. -/
theorem Bracket.closed (c : Bracket fs s L B U) (gap : U ≤ B) (C : ℝ) :
    (∀ x : Fin (fs.length+1) → ℝ, (∀ i, |x i| ≤ L) →
      |run fs (fun i => clippedQuantizer s L (x i))| ≤ C) ↔ B ≤ C := by
  obtain ⟨x,hx,e⟩ := c.1
  exact ⟨fun a => e.symm.le.trans (a x hx),
    fun a y hy => (c.2 y hy).trans (gap.trans a)⟩

end WaveLib.Windows.DP
