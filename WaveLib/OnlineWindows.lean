-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.MinimalWindows

/-! # Online peak search with local dominance certificates -/
@[expose] public section
noncomputable section
namespace WaveLib.Windows.DP
open Quantization

abbrev Layer := Finset (List ℝ)
variable (fs : Cells) (s L : ℝ)

/-- The current readout is dead as soon as another input is due. -/
theorem tail_merge (h : ℕ) {q t : List ℝ} (e : q.tail = t.tail) :
    response fs s L (h+1) q = response fs s L (h+1) t := by
  apply (refine_iff fs s L h q t).mpr
  intro k
  cases fs with
  | nil => rfl
  | cons f gs => simp only [step, e]

/-- Forward enclosure certificate. A box may depend on the number of inputs left.
Only one-step inclusions and a terminal bound need checking. -/
theorem box_bound (I : ℕ → List ℝ → Prop) (B : ℝ)
    (terminal : ∀ q, I 0 q → |q.headD 0| ≤ B)
    (next : ∀ j q, I (j+1) q → ∀ k : ↥(codes s L),
      I j (step fs (k.val * s) q)) (h : ℕ) (q : List ℝ) (hq : I h q) :
    ∀ w, |response fs s L h q w| ≤ B := by
  induction h generalizing q with
  | zero => exact fun _ => terminal q hq
  | succ h ih =>
    intro w
    exact ih _ (next h q hq (w 0)) (fun i => w i.succ)

/-- A discarded state is covered by a replayed incumbent or a retained
state on each continuation. The dominating representative can depend on the word. -/
def Covers (B : ℝ) (h : ℕ) (a b : Layer) : Prop :=
  b ⊆ a ∧ ∀ q ∈ a, ∀ w, |response fs s L h q w| ≤ B ∨
    ∃ t ∈ b, |response fs s L h q w| ≤ |response fs s L h t w|

variable {fs s L} {B : ℝ} {h : ℕ} {a b c : Layer}

theorem Covers.trans (ab : Covers fs s L B h a b) (bc : Covers fs s L B h b c) :
    Covers fs s L B h a c := by
  refine ⟨fun _ hx => ab.1 (bc.1 hx), ?_⟩
  intro q hq w
  rcases ab.2 q hq w with small | ⟨t,ht,le⟩
  · exact Or.inl small
  rcases bc.2 t ht w with small | ⟨u,hu,ltu⟩
  · exact Or.inl (le.trans small)
  exact Or.inr ⟨u,hu,le.trans ltu⟩

/-- Sufficient online rule. Equal tails can share a representative, while
any state with a certified continuation bound below the incumbent can go. -/
theorem trim_sound (sub : b ⊆ a)
    (rule : ∀ q ∈ a, (∀ w, |response fs s L (h+1) q w| ≤ B) ∨
      ∃ t ∈ b, q.tail = t.tail) : Covers fs s L B (h+1) a b := by
  refine ⟨sub, ?_⟩
  intro q hq w
  rcases rule q hq with small | ⟨t,ht,e⟩
  · exact Or.inl (small w)
  exact Or.inr ⟨t,ht,by rw [tail_merge fs s L h e]⟩

/-- Choose one live representative per tail, with no comparison of future words. -/
def pickTail (a : Layer) (key : List ℝ) : List ℝ := by
  classical
  exact if h : ∃ q ∈ a, q.tail = key then h.choose else []

/-- The bound is computed before expanding a layer. At horizon zero keep
the whole terminal layer because the readout is no longer dead. -/
def prune (upper : ℕ → List ℝ → ℝ) (B : ℝ) (j : ℕ) (u : Layer) : Layer :=
  if j = 0 then u else
    let live := u.filter (fun q => B < upper j q)
    (live.image List.tail).image (pickTail live)

theorem prune_cover (upper : ℕ → List ℝ → ℝ)
    (sound : ∀ j q w, |response fs s L j q w| ≤ upper j q) (j : ℕ) (u : Layer) :
    Covers fs s L B j u (prune upper B j u) := by
  classical
  cases j with
  | zero =>
    rw [prune, ite_eq_left rfl]
    exact ⟨fun _ hx => hx, fun q hq _ => Or.inr ⟨q,hq,le_rfl⟩⟩
  | succ j =>
    let live := u.filter (fun q => B < upper (j+1) q)
    have spec (v : List ℝ) (hv : v ∈ live.image List.tail) :
        pickTail live v ∈ live ∧ (pickTail live v).tail = v := by
      have e : ∃ q ∈ live, q.tail = v := Finset.mem_image.mp hv
      rw [pickTail, dite_eq_left e]
      exact e.choose_spec
    rw [prune, ite_eq_right (Nat.succ_ne_zero j)]
    apply trim_sound
    · intro q hq
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hq
      exact (Finset.mem_filter.mp (spec v hv).1).1
    · intro q hq
      rcases le_or_gt (upper (j+1) q) B with small | big
      · exact Or.inl fun w => (sound _ _ w).trans small
      have hv : q.tail ∈ live.image List.tail :=
        Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,big⟩,rfl⟩
      exact Or.inr ⟨pickTail live q.tail, Finset.mem_image.mpr ⟨q.tail,hv,rfl⟩,
        (spec _ hv).2.symm⟩

def expand (fs : Cells) (s L : ℝ) (a : Layer) : Layer :=
  ((codes s L) ×ˢ a).image (fun p => step fs ((p.1 : ℝ) * s) p.2)

/-- Extension preserves the cover without expanding discarded states in the search. -/
theorem Covers.extend (ab : Covers fs s L B (h+1) a b) :
    Covers fs s L B h (expand fs s L a) (expand fs s L b) := by
  constructor
  · intro u hu
    obtain ⟨⟨i,q⟩,hm,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hi,hq⟩ := Finset.mem_product.mp hm
    exact Finset.mem_image.mpr ⟨(i,q),Finset.mem_product.mpr ⟨hi,ab.1 hq⟩,rfl⟩
  intro u hu w
  obtain ⟨⟨i,q⟩,hm,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨hi,hq⟩ := Finset.mem_product.mp hm
  have z := ab.2 q hq (Fin.cons (⟨i,hi⟩ : ↥(codes s L)) w)
  simp only [response, Fin.cons_zero, Fin.cons_succ] at z
  rcases z with small | ⟨t,ht,le⟩
  · exact Or.inl small
  exact Or.inr ⟨step fs (i * s) t,
    Finset.mem_image.mpr ⟨(i,t),Finset.mem_product.mpr ⟨hi,ht⟩,rfl⟩,le⟩

/-- Keep only the previous frontier. The reducer receives the remaining horizon. -/
def online (fs : Cells) (s L : ℝ) (N : ℕ) (trim : ℕ → Layer → Layer) : ℕ → Layer
  | 0 => {seed fs}
  | i+1 => trim (N - (i+1)) (expand fs s L (online fs s L N trim i))

theorem online_cover {trim : ℕ → Layer → Layer}
    (ok : ∀ j u, Covers fs s L B j u (trim j u)) {N i : ℕ} (hi : i ≤ N) :
    Covers fs s L B (N-i) (states fs s L i) (online fs s L N trim i) := by
  induction i with
  | zero =>
    exact ⟨fun _ hx => hx, fun q hq _ => Or.inr ⟨q,hq,le_rfl⟩⟩
  | succ i ih =>
    have prev := ih (by omega)
    rw [show N-i = N-(i+1)+1 by omega] at prev
    exact prev.extend.trans (ok _ _)

/-- The incumbent must be reachable. Reinsert it to cover even an empty final
frontier. Some survivor has a raw witness and decides every original budget. -/
theorem online_peak (hs : 0 < s) (hl : 0 ≤ L) (fs : Cells)
    (base : List ℝ) (hb : base ∈ states fs s L (fs.length+1))
    (trim : ℕ → Layer → Layer)
    (ok : ∀ j u, Covers fs s L |base.headD 0| j u (trim j u)) :
    ∃ t ∈ insert base (online fs s L (fs.length+1) trim (fs.length+1)),
      (∃ x : Fin (fs.length+1) → ℝ, (∀ i, |x i| ≤ L) ∧
        run fs (fun i => clippedQuantizer s L (x i)) = t.headD 0) ∧
      ∀ C : ℝ, (∀ q ∈ states fs s L (fs.length+1), |q.headD 0| ≤ C) ↔
        |t.headD 0| ≤ C := by
  have cv := online_cover ok (le_refl (fs.length+1))
  rw [Nat.sub_self] at cv
  obtain ⟨q,hq,_,hm⟩ := peak hs hl fs
  have pick : ∃ t ∈ insert base (online fs s L (fs.length+1) trim (fs.length+1)),
      |q.headD 0| ≤ |t.headD 0| := by
    rcases cv.2 q hq Fin.elim0 with small | ⟨t,ht,le⟩
    · exact ⟨base,Finset.mem_insert_self _ _,small⟩
    exact ⟨t,Finset.mem_insert.mpr (Or.inr ht),le⟩
  obtain ⟨t,ht,le⟩ := pick
  have real : t ∈ states fs s L (fs.length+1) := by
    rcases Finset.mem_insert.mp ht with e | h
    · rw [e]; exact hb
    exact cv.1 h
  exact ⟨t,ht,(exact_outputs hs hl fs _).mp ⟨t,real,rfl⟩,
    fun C => ⟨fun a => a t real, fun a => (hm C).mpr (le.trans a)⟩⟩

end WaveLib.Windows.DP
