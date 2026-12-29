-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.Windows

/-! # Dynamic programming on the boundary of overlapping nonlinear windows -/
@[expose] public section
noncomputable section
namespace WaveLib.Windows.DP
open Quantization

abbrev Cells := List (ℝ → ℝ → ℝ)

/-- One zero per level. Startup values wash out after depth + 1 inputs. -/
def seed : Cells → List ℝ
  | [] => [0]
  | _ :: fs => 0 :: seed fs

/-- Read right to left. Each new left child meets the stored right child. -/
def step : Cells → ℝ → List ℝ → List ℝ
  | [], x, _ => [x]
  | f :: fs, x, q =>
    let t := step fs x q.tail
    f (t.headD 0) (q.tail.headD 0) :: t

def scan (fs : Cells) : (n : ℕ) → (Fin n → ℝ) → List ℝ
  | 0, _ => seed fs
  | n+1, x => step fs (x 0) (scan fs n (fun i => x i.succ))

theorem drop_level (f : ℝ → ℝ → ℝ) (fs : Cells) (n : ℕ) (x : Fin n → ℝ) :
    (scan (f :: fs) n x).tail = scan fs n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [scan, step, List.tail_cons, ih]

/-- The top of a sufficiently long scan equals the original triangular evaluator. -/
theorem readout (fs : Cells) (n : ℕ) (x : Fin n → ℝ) (y : Fin (fs.length+1) → ℝ)
    (size : fs.length + 1 ≤ n)
    (agree : ∀ (i : Fin n) (j : Fin (fs.length+1)), i.val = j.val → x i = y j) :
    (scan fs n x).headD 0 = run fs y := by
  induction fs generalizing n with
  | nil =>
    cases n with
    | zero => simp at size
    | succ n => exact agree 0 0 rfl
  | cons f fs ih =>
    cases n with
    | zero => simp at size
    | succ n =>
      simp only [List.length_cons] at size
      have left := ih (n+1) x (fun i => y i.castSucc) (by omega)
        (fun i j h => agree i j.castSucc h)
      have right := ih n (fun i => x i.succ) (fun i => y i.succ) (by omega)
        (fun i j h => agree i.succ j.succ (congrArg Nat.succ h))
      rw [scan] at left
      rw [scan, step, drop_level]
      rw [run]
      exact congrArg₂ f left right

/-- Deduplicate the image at each layer before extending it. -/
def states (fs : Cells) (s L : ℝ) : ℕ → Finset (List ℝ)
  | 0 => {seed fs}
  | n+1 => ((codes s L) ×ˢ (states fs s L n)).image
      (fun p => step fs ((p.1 : ℝ) * s) p.2)

variable {s L : ℝ}

/-- Exact reachability with a reconstructible code word in the reverse direction. -/
theorem reachable (fs : Cells) (n : ℕ) (q : List ℝ) :
    q ∈ states fs s L n ↔ ∃ w : Fin n → ↥(codes s L),
      scan fs n (fun i => ((w i).val : ℝ) * s) = q := by
  induction n generalizing q with
  | zero =>
    constructor
    · intro h
      exact ⟨Fin.elim0, (Finset.mem_singleton.mp h).symm⟩
    · rintro ⟨w, rfl⟩
      exact Finset.mem_singleton_self _
  | succ n ih =>
    rw [states]
    constructor
    · intro h
      obtain ⟨⟨k,t⟩, hm, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hk,ht⟩ := Finset.mem_product.mp hm
      obtain ⟨w,hw⟩ := (ih t).mp ht
      refine ⟨Fin.cons (⟨k,hk⟩ : ↥(codes s L)) w, ?_⟩
      simp only [scan, Fin.cons_zero, Fin.cons_succ, hw]
    · rintro ⟨w, rfl⟩
      let t := scan fs n (fun i => ((w i.succ).val : ℝ) * s)
      exact Finset.mem_image.mpr ⟨((w 0).val,t), Finset.mem_product.mpr
        ⟨(w 0).property, (ih t).mpr ⟨fun i => w i.succ, rfl⟩⟩, rfl⟩

theorem exact_outputs (hs : 0 < s) (hl : 0 ≤ L) (fs : Cells) (v : ℝ) :
    (∃ q ∈ states fs s L (fs.length+1), q.headD 0 = v) ↔
    ∃ x : Fin (fs.length+1) → ℝ, (∀ i, |x i| ≤ L) ∧
      run fs (fun i => clippedQuantizer s L (x i)) = v := by
  have top (y : Fin (fs.length+1) → ℝ) :
      (scan fs (fs.length+1) y).headD 0 = run fs y :=
    readout fs _ y y le_rfl (fun _ _ h => congrArg y (Fin.ext h))
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨w,rfl⟩ := (reachable fs _ q).mp hq
    refine ⟨fun i => saturatingClip L (((w i).val : ℝ) * s),
      fun _ => clip_enclosure hl _, ?_⟩
    rw [top]
    apply congrArg (run fs)
    funext i
    exact code_witness hs hl (w i).property
  · rintro ⟨x,_,rfl⟩
    exact ⟨_, (reachable fs _ _).mpr ⟨fun i => ⟨_,code_mem hs hl (x i)⟩, rfl⟩,
      top (fun i => clippedQuantizer s L (x i))⟩

/-- A maximizing stored state has a bounded input witness and decides every limit. -/
theorem peak (hs : 0 < s) (hl : 0 ≤ L) (fs : Cells) :
    ∃ q ∈ states fs s L (fs.length+1),
      (∃ x : Fin (fs.length+1) → ℝ, (∀ i, |x i| ≤ L) ∧
        run fs (fun i => clippedQuantizer s L (x i)) = q.headD 0) ∧
      ∀ C : ℝ, (∀ t ∈ states fs s L (fs.length+1), |t.headD 0| ≤ C) ↔
        |q.headD 0| ≤ C := by
  obtain ⟨u,hu,_⟩ := (exact_outputs hs hl fs _).mpr
    ⟨fun _ => 0, fun _ => ((abs_zero : |(0 : ℝ)| = 0).le.trans hl), rfl⟩
  obtain ⟨q,hq,hmax⟩ := Finset.exists_max_image (states fs s L (fs.length+1))
    (fun t => |t.headD 0|) ⟨u,hu⟩
  exact ⟨q,hq,(exact_outputs hs hl fs _).mp ⟨q,hq,rfl⟩,
    fun _ => ⟨fun h => h q hq, fun h t ht => (hmax t ht).trans h⟩⟩

end WaveLib.Windows.DP
