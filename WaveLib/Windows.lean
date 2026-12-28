-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.ClipRound

/-! # Exact reachable windows after a clipped uniform quantizer -/
@[expose] public section
noncomputable section
namespace WaveLib.Windows
open Quantization

variable {s L : ℝ}

/-- Integer codes between the two rounded rails, including both endpoints. -/
def codes (s L : ℝ) : Finset ℤ :=
  Finset.Icc (quantizerIndex s (-L)) (quantizerIndex s L)

theorem index_mono (hs : 0 < s) : Monotone (quantizerIndex s) := by
  intro a b h
  exact Int.floor_mono (add_le_add (div_le_div_of_nonneg_right h hs.le) le_rfl)

theorem code_mem (hs : 0 < s) (hl : 0 ≤ L) (x : ℝ) :
    quantizerIndex s (saturatingClip L x) ∈ codes s L := by
  obtain ⟨a,b⟩ := abs_le.mp (clip_enclosure hl x)
  exact Finset.mem_Icc.mpr ⟨index_mono hs a, index_mono hs b⟩

/-- Even an overhanging end code is reached by clipping its grid point. -/
theorem code_witness (hs : 0 < s) (hl : 0 ≤ L) {k : ℤ} (hk : k ∈ codes s L) :
    clippedQuantizer s L (saturatingClip L (k * s)) = k * s := by
  have grid : quantizerIndex s ((k : ℝ) * s) = k := by
    rw [quantizerIndex, mul_div_cancel_right₀ _ hs.ne', Int.floor_eq_iff]
    constructor <;> linarith
  obtain ⟨a,b⟩ := Finset.mem_Icc.mp hk
  rw [clippedQuantizer, clip_idempotent hl, quantizedValue]
  have e : quantizerIndex s (saturatingClip L ((k : ℝ) * s)) = k := by
    unfold saturatingClip
    rcases le_total ((k : ℝ) * s) L with h | h
    · rw [min_eq_right h]
      rcases le_total (-L) ((k : ℝ) * s) with u | u
      · rw [max_eq_right u, grid]
      · rw [max_eq_left u]
        exact le_antisymm a (grid.symm.le.trans (index_mono hs u))
    · rw [min_eq_left h, max_eq_right (by linarith : -L ≤ L)]
      exact le_antisymm ((index_mono hs h).trans grid.le) b
  rw [e]

variable {n : ℕ}

/-- Every bounded real window has a code word and every word has a bounded preimage. -/
theorem window_iff (hs : 0 < s) (hl : 0 ≤ L) (P : (Fin n → ℝ) → Prop) :
    (∀ x : Fin n → ℝ, (∀ i, |x i| ≤ L) → P (fun i => clippedQuantizer s L (x i))) ↔
    (∀ w : Fin n → ↥(codes s L), P (fun i => ((w i).val : ℝ) * s)) := by
  constructor
  · intro h w
    have a := h (fun i => saturatingClip L (((w i).val : ℝ) * s))
      (fun _ => clip_enclosure hl _)
    have e : (fun i => clippedQuantizer s L (saturatingClip L (((w i).val : ℝ) * s))) =
        (fun i => ((w i).val : ℝ) * s) := by
      funext i
      exact code_witness hs hl (w i).property
    rw [e] at a
    exact a
  · intro h x _
    exact h (fun i => ⟨_, code_mem hs hl (x i)⟩)

/-- A finite maximum with a raw input witness, for any deterministic downstream map. -/
theorem sharp (hs : 0 < s) (hl : 0 ≤ L) (F : (Fin n → ℝ) → ℝ) :
    ∃ w : Fin n → ↥(codes s L),
      (∃ x : Fin n → ℝ, (∀ i, |x i| ≤ L) ∧
        F (fun i => clippedQuantizer s L (x i)) = F (fun i => ((w i).val : ℝ) * s)) ∧
      ∀ C : ℝ, (∀ x : Fin n → ℝ, (∀ i, |x i| ≤ L) →
        |F (fun i => clippedQuantizer s L (x i))| ≤ C) ↔
        |F (fun i => ((w i).val : ℝ) * s)| ≤ C := by
  classical
  let f := fun w : Fin n → ↥(codes s L) => |F (fun i => ((w i).val : ℝ) * s)|
  let z : Fin n → ↥(codes s L) := fun _ => ⟨_, code_mem hs hl 0⟩
  obtain ⟨w, _, hw⟩ := Finset.exists_max_image Finset.univ f ⟨z, Finset.mem_univ _⟩
  refine ⟨w, ⟨fun i => saturatingClip L (((w i).val : ℝ) * s),
    fun _ => clip_enclosure hl _, ?_⟩, ?_⟩
  · apply congrArg F
    funext i
    exact code_witness hs hl (w i).property
  · intro C
    have e := window_iff hs hl (fun y => |F y| ≤ C)
    exact e.trans ⟨fun h => h w, fun h v => (hw v (Finset.mem_univ _)).trans h⟩

/-- One two-tap filter with its own saturation and rounding. -/
def cell (a b step rail u v : ℝ) : ℝ := clippedQuantizer step rail (a*u + b*v)

/-- Output stage first. Neighboring windows share all their overlapping samples. -/
def run : (fs : List (ℝ → ℝ → ℝ)) → (Fin (fs.length + 1) → ℝ) → ℝ
  | [], x => x 0
  | f :: fs, x => f (run fs (fun i => x i.castSucc)) (run fs (fun i => x i.succ))

theorem cascade_iff (hs : 0 < s) (hl : 0 ≤ L) (fs : List (ℝ → ℝ → ℝ)) (C : ℝ) :
    (∀ x : Fin (fs.length + 1) → ℝ, (∀ i, |x i| ≤ L) →
      |run fs (fun i => clippedQuantizer s L (x i))| ≤ C) ↔
    (∀ w : Fin (fs.length + 1) → ↥(codes s L),
      |run fs (fun i => ((w i).val : ℝ) * s)| ≤ C) :=
  window_iff hs hl (fun y => |run fs y| ≤ C)

/-- Full-scale corners miss the peak of a clipped sum followed by a difference. -/
theorem corners_fail :
    (∀ a b c : ℝ, (a = -1 ∨ a = 1) → (b = -1 ∨ b = 1) → (c = -1 ∨ c = 1) →
      |cell 1 (-1) 1 2 (cell 1 1 1 1 a b) (cell 1 1 1 1 b c)| ≤ 1) ∧
    cell 1 (-1) 1 2 (cell 1 1 1 1 1 0) (cell 1 1 1 1 0 (-1)) = 2 := by
  constructor
  · intro a b c ha hb hc
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
      norm_num [cell, clippedQuantizer, saturatingClip, quantizedValue, quantizerIndex]
  · norm_num [cell, clippedQuantizer, saturatingClip, quantizedValue, quantizerIndex]

end WaveLib.Windows
