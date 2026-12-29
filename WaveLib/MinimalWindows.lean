-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.WindowDP

/-! # Minimal fixed-horizon machines for the signed window response -/
@[expose] public section
noncomputable section
namespace WaveLib.Windows.DP
open Quantization

variable (fs : Cells) (s L : ℝ)

/-- Remaining inputs in scan order (right to left). -/
def response : (h : ℕ) → List ℝ → (Fin h → ↥(codes s L)) → ℝ
  | 0, q, _ => q.headD 0
  | h+1, q, w => response h (step fs ((w 0).val * s) q) (fun i => w i.succ)

/-- At positive horizon use the ordered tuple of child classes as the key. -/
theorem refine_iff (h : ℕ) (q t : List ℝ) :
    response fs s L (h+1) q = response fs s L (h+1) t ↔
    ∀ k : ↥(codes s L),
      response fs s L h (step fs (k.val * s) q) =
      response fs s L h (step fs (k.val * s) t) := by
  constructor
  · intro e k
    funext w
    have a := congrFun e (Fin.cons k w)
    simpa only [response, Fin.cons_zero, Fin.cons_succ] using a
  · intro e
    funext w
    exact congrFun (e (w 0)) (fun i => w i.succ)

/-- Distinct response classes admit a distinguishing word. -/
theorem separates {h : ℕ} {q t : List ℝ}
    (hne : response fs s L h q ≠ response fs s L h t) :
    ∃ w, response fs s L h q w ≠ response fs s L h t w := by
  by_contra! bad
  exact hne (funext bad)

/-- One label per distinct response on the reachable layer. -/
def classes (n h : ℕ) : Finset ((Fin h → ↥(codes s L)) → ℝ) := by
  classical
  exact (states fs s L n).image (response fs s L h)

theorem represents (n h : ℕ) (f : (Fin h → ↥(codes s L)) → ℝ) :
    f ∈ classes fs s L n h ↔
    ∃ q ∈ states fs s L n, response fs s L h q = f := by
  classical
  exact Finset.mem_image

/-- Every exact encoding, even with an arbitrary decoder, needs at least
as many reachable labels as there are response classes. -/
theorem minimal {α : Type*} [DecidableEq α] (n h : ℕ)
    (label : List ℝ → α) (decode : α → (Fin h → ↥(codes s L)) → ℝ)
    (ok : ∀ q ∈ states fs s L n, ∀ w, decode (label q) w = response fs s L h q w) :
    (classes fs s L n h).card ≤ ((states fs s L n).image label).card := by
  classical
  have sub : classes fs s L n h ⊆ ((states fs s L n).image label).image decode := by
    intro f hf
    obtain ⟨q,hq,rfl⟩ := (represents fs s L n h f).mp hf
    exact Finset.mem_image.mpr ⟨label q, Finset.mem_image_of_mem label hq, funext (ok q hq)⟩
  exact (Finset.card_le_card sub).trans Finset.card_image_le

/-- The transition on classes is just partial application to the next input. -/
theorem advance (n h : ℕ) {f : (Fin (h+1) → ↥(codes s L)) → ℝ}
    (hf : f ∈ classes fs s L n (h+1)) (k : ↥(codes s L)) :
    (fun w : Fin h → ↥(codes s L) => f (Fin.cons k w)) ∈ classes fs s L (n+1) h := by
  obtain ⟨q,hq,rfl⟩ := (represents fs s L n (h+1) f).mp hf
  apply (represents fs s L (n+1) h _).mpr
  refine ⟨step fs (k.val * s) q, ?_, ?_⟩
  · rw [states]
    exact Finset.mem_image.mpr ⟨(k.val,q), Finset.mem_product.mpr ⟨k.property,hq⟩, rfl⟩
  · funext w
    simp only [response, Fin.cons_zero, Fin.cons_succ]

/-- Every representative gives a bounded raw suffix with the same response
to every remaining word, including a maximizing continuation. -/
theorem suffix_witness (hs : 0 < s) (hl : 0 ≤ L) (n h : ℕ)
    {f : (Fin h → ↥(codes s L)) → ℝ} (hf : f ∈ classes fs s L n h) :
    ∃ x : Fin n → ℝ, (∀ i, |x i| ≤ L) ∧
      response fs s L h (scan fs n (fun i => clippedQuantizer s L (x i))) = f := by
  obtain ⟨q,hq,rfl⟩ := (represents fs s L n h f).mp hf
  obtain ⟨w,rfl⟩ := (reachable fs n q).mp hq
  refine ⟨fun i => saturatingClip L (((w i).val : ℝ) * s),
    fun _ => clip_enclosure hl _, ?_⟩
  apply congrArg (response fs s L h)
  apply congrArg (scan fs n)
  funext i
  exact code_witness hs hl (w i).property

/-- Terminal classes preserve the exact attainable peak of the original cascade. -/
theorem minimal_peak (hs : 0 < s) (hl : 0 ≤ L) :
    ∃ f ∈ classes fs s L (fs.length+1) 0,
      (∃ x : Fin (fs.length+1) → ℝ, (∀ i, |x i| ≤ L) ∧
        run fs (fun i => clippedQuantizer s L (x i)) = f Fin.elim0) ∧
      ∀ C : ℝ, (∀ t ∈ classes fs s L (fs.length+1) 0, |t Fin.elim0| ≤ C) ↔
        |f Fin.elim0| ≤ C := by
  obtain ⟨q,hq,hx,hmax⟩ := peak hs hl fs
  refine ⟨response fs s L 0 q, (represents fs s L _ _ _).mpr ⟨q,hq,rfl⟩, hx, ?_⟩
  intro C
  constructor
  · exact fun a => a _ ((represents fs s L _ _ _).mpr ⟨q,hq,rfl⟩)
  · intro a t ht
    obtain ⟨u,hu,rfl⟩ := (represents fs s L _ _ t).mp ht
    exact (hmax C).mpr a u hu

end WaveLib.Windows.DP
