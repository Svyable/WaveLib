-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.OnlineWindows

/-! # Adaptive branch and bound with witnessed thresholds -/
@[expose] public section
noncomputable section
namespace WaveLib.Windows.DP

variable {fs : Cells} {s L B D : ℝ} {h : ℕ} {a b : Layer}

/-- Every earlier deletion remains valid when a better incumbent is found. -/
theorem Covers.raiseBound (ab : Covers fs s L B h a b) (le : B ≤ D) :
    Covers fs s L D h a b := by
  refine ⟨ab.1, ?_⟩
  intro q hq w
  exact (ab.2 q hq w).imp_left (fun small => small.trans le)

/-- Legal complete code words, in the same order as the input window. -/
abbrev Trial (s L : ℝ) (N : ℕ) := Fin N → ↥(codes s L)

def replay (fs : Cells) {N : ℕ} (w : Trial s L N) :=
  scan fs N (fun i => ((w i).val : ℝ) * s)

def score (fs : Cells) {N : ℕ} (w : Trial s L N) : ℝ :=
  |(replay fs w).headD 0|

def improve (fs : Cells) {N : ℕ} (old candidate : Trial s L N) :=
  if score fs old < score fs candidate then candidate else old

theorem improve_score (fs : Cells) {N : ℕ} (u v : Trial s L N) :
    score fs (improve fs u v) = max (score fs u) (score fs v) := by
  unfold improve
  split
  · rename_i hlt
    exact (max_eq_right hlt.le).symm
  · rename_i hn
    exact (max_eq_left (le_of_not_gt hn)).symm

/-- The proposal can depend on all current survivors and the best word so far.
Only the incumbent and live frontier are carried between layers. -/
def adaptive (fs : Cells) {N : ℕ} (base : Trial s L N)
    (probe : ℕ → Layer → Trial s L N → Trial s L N)
    (upper : ℕ → List ℝ → ℝ) : ℕ → Trial s L N × Layer
  | 0 => (base, {seed fs})
  | i+1 =>
    let p := adaptive fs base probe upper i
    let best := improve fs p.1 (probe (N-i) p.2 p.1)
    (best, expand fs s L (prune upper (score fs best) (N-i) p.2))

variable {N : ℕ} (base : Trial s L N)
    (probe : ℕ → Layer → Trial s L N → Trial s L N)
    (upper : ℕ → List ℝ → ℝ)

theorem adaptive_mono (fs : Cells) :
    Monotone (fun i => score fs (adaptive fs base probe upper i).1) := by
  apply monotone_nat_of_le_succ
  intro i
  simp only [adaptive, improve_score]
  exact le_max_left _ _

/-- Transfer the cover to the improved threshold before pruning and expanding. -/
theorem adaptive_cover
    (sound : ∀ j q w, |response fs s L j q w| ≤ upper j q)
    {i : ℕ} (hi : i ≤ N) :
    Covers fs s L (score fs (adaptive fs base probe upper i).1)
      (N-i) (states fs s L i) (adaptive fs base probe upper i).2 := by
  induction i with
  | zero => exact ⟨fun _ hx => hx, fun q hq _ => Or.inr ⟨q,hq,le_rfl⟩⟩
  | succ i ih =>
    have lifted := (ih (by omega)).raiseBound
      (adaptive_mono base probe upper fs (Nat.le_succ i))
    have cut := lifted.trans (prune_cover upper sound _ _)
    rw [show N-i = N-(i+1)+1 by omega] at cut
    have result := cut.extend
    rw [show N-(i+1)+1 = N-i by omega] at result
    exact result

/-- The entire live layer can be dropped when no bound beats the incumbent. -/
theorem exhausted {j : ℕ} (u : Layer) (small : ∀ q ∈ u, upper (j+1) q ≤ B) :
    prune upper B (j+1) u = ∅ := by
  have e : u.filter (fun q => B < upper (j+1) q) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨hu,hlt⟩ := Finset.mem_filter.mp hq
    exact (not_lt.mpr (small q hu)) hlt
  rw [prune, ite_eq_right (Nat.succ_ne_zero j)]
  simp only [e, Finset.image_empty]

/-- Every terminal survivor is reachable, and the replayed best word covers
the case of an empty frontier. A winner has a bounded raw preimage. -/
theorem adaptive_peak (fs : Cells) (hs : 0 < s) (hl : 0 ≤ L)
    (start : Trial s L (fs.length+1))
    (propose : ℕ → Layer → Trial s L (fs.length+1) → Trial s L (fs.length+1))
    (bound : ℕ → List ℝ → ℝ)
    (sound : ∀ j q w, |response fs s L j q w| ≤ bound j q) :
    let final := adaptive fs start propose bound (fs.length+1)
    ∃ t ∈ insert (replay fs final.1) final.2,
      (∃ x : Fin (fs.length+1) → ℝ, (∀ i, |x i| ≤ L) ∧
        run fs (fun i => Quantization.clippedQuantizer s L (x i)) = t.headD 0) ∧
      ∀ C : ℝ, (∀ q ∈ states fs s L (fs.length+1), |q.headD 0| ≤ C) ↔
        |t.headD 0| ≤ C := by
  let p := adaptive fs start propose bound (fs.length+1)
  have hb : replay fs p.1 ∈ states fs s L (fs.length+1) :=
    (reachable fs _ _).mpr ⟨p.1,rfl⟩
  have cv := adaptive_cover start propose bound sound (le_refl (fs.length+1))
  rw [Nat.sub_self] at cv
  obtain ⟨q,hq,_,hm⟩ := peak hs hl fs
  have pick : ∃ t ∈ insert (replay fs p.1) p.2, |q.headD 0| ≤ |t.headD 0| := by
    rcases cv.2 q hq Fin.elim0 with small | ⟨t,ht,le⟩
    · exact ⟨_,Finset.mem_insert_self _ _,small⟩
    exact ⟨t,Finset.mem_insert.mpr (Or.inr ht),le⟩
  obtain ⟨t,ht,le⟩ := pick
  have real : t ∈ states fs s L (fs.length+1) := by
    rcases Finset.mem_insert.mp ht with e | h
    · rw [e]; exact hb
    exact cv.1 h
  exact ⟨t,ht,(exact_outputs hs hl fs _).mp ⟨t,real,rfl⟩,
    fun C => ⟨fun a => a t real, fun a => (hm C).mpr (le.trans a)⟩⟩

end WaveLib.Windows.DP
