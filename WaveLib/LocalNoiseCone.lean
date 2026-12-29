-- SPDX-License-Identifier: 0BSD
module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Finite nearest-neighbor fault cones

Inspired by Peter Gács's reliable-memory program and Andy Walters's formal
trace and cone arguments in constant-sized neighborhoods, specifically
https://github.com/andywalters47/reliable-memory/blob/b768293bce3a15d01b15ca559da3ab2be9e4be51/Paper/Cone.lean
(blob 906769d7917f05bb806629d1dfca101ac9404ba5).
Here a finite joint distribution is specified by nonnegative scenario weights,
not by the donor's measure-theoretic conditional noise law. No independence is
required; faults are explicitly identified events and the local invariant must
hold on steps without a fault. This is a finite-horizon union certificate, not
a proof of reliable memory. The cyclic refinement removes duplicate positions
within a depth layer.
-/

@[expose] public noncomputable section
open scoped BigOperators
namespace WaveLib.LocalNoiseCone

variable {X Ω : Type*} [CommRing X] [DecidableEq X]

/-- Sites at backward depth (k), counted once even if a ring wraps. -/
def layer (k : ℕ) (x : X) : Finset X :=
  (Finset.range (2*k+1)).image (fun i : ℕ => x + (i:X) - (k:X))

/-- Distinct depth-site pairs for the (n) updates affecting a readout.
Depth (k) corresponds to update (n-1-k). -/
def footprint (n : ℕ) (x : X) : Finset (Σ _ : ℕ, X) :=
  (Finset.range n).sigma (fun k => layer k x)

/-- No fault and three good predecessors imply a good successor. -/
def ClosedNoise (bad fault : Ω → ℕ → X → Prop) : Prop :=
  ∀ w t x, ¬fault w t x → ¬bad w t (x-1) → ¬bad w t x →
    ¬bad w t (x+1) → ¬bad w (t+1) x

omit [DecidableEq X] in
/-- Follow any bad readout to a fault along a nearest-neighbor path. -/
theorem trace_offset {bad fault : Ω → ℕ → X → Prop}
    (closed : ClosedNoise bad fault) (start : ∀ w x, ¬bad w 0 x)
    (w : Ω) (n : ℕ) (x : X) (hbad : bad w n x) :
    ∃ k < n, ∃ j < 2*k+1, fault w (n-1-k) (x + (j:X) - (k:X)) := by
  classical
  induction n generalizing x with
  | zero => exact (start w x hbad).elim
  | succ n ih =>
    by_cases hf : fault w n x
    · refine ⟨0, by omega, 0, by omega, ?_⟩
      simpa using hf
    have hprev : ∃ d : ℕ, d < 3 ∧ bad w n (x + (d:X) - 1) := by
      by_contra hn
      push Not at hn
      have h0 := hn 0 (by omega)
      have h1 := hn 1 (by omega)
      have h2 := hn 2 (by omega)
      apply closed w n x hf ?_ ?_ ?_ hbad
      · simpa using h0
      · simpa using h1
      · have he : x + ((2:ℕ):X) - 1 = x+1 := by norm_num <;> ring
        rw [he] at h2
        exact h2
    obtain ⟨d,hd,hp⟩ := hprev
    obtain ⟨k,hk,j,hj,hf'⟩ := ih _ hp
    refine ⟨k+1, by omega, j+d, by omega, ?_⟩
    rw [show n+1-1-(k+1) = n-1-k by omega]
    have he : x + ((j+d:ℕ):X) - ((k+1:ℕ):X) =
        (x+(d:X)-1) + (j:X) - (k:X) := by push_cast; ring
    rw [he]
    exact hf'

/-- The path witness lies in the deduplicated geometric footprint. -/
theorem trace {bad fault : Ω → ℕ → X → Prop}
    (closed : ClosedNoise bad fault) (start : ∀ w x, ¬bad w 0 x)
    (w : Ω) (n : ℕ) (x : X) (hbad : bad w n x) :
    ∃ p ∈ footprint n x, fault w (n-1-p.1) p.2 := by
  obtain ⟨k,hk,j,hj,hf⟩ := trace_offset closed start w n x hbad
  refine ⟨⟨k,x + (j:X) - (k:X)⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hk, ?_⟩, hf⟩
  exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩

/-- The count sums the layer sizes; the depth tag distinguishes update times. -/
theorem footprint_card (n : ℕ) (x : X) :
    (footprint n x).card = ∑ k ∈ Finset.range n, (layer k x).card :=
  Finset.card_sigma _ _

/-- On the line there are exactly (2k+1) different offsets at depth (k). -/
theorem line_layer_card (k : ℕ) (x : ℤ) : (layer k x).card = 2*k+1 := by
  rw [layer, Finset.card_image_of_injOn, Finset.card_range]
  intro a _ b _ hab
  change x + (a:ℤ) - (k:ℤ) = x + (b:ℤ) - (k:ℤ) at hab
  omega

/-- Exact distinct update-site count on the infinite line. -/
theorem line_footprint_card (n : ℕ) (x : ℤ) : (footprint n x).card = n^2 := by
  rw [footprint_card]
  simp only [line_layer_card]
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- Exact wrapped layer count on a nonempty cyclic lattice. -/
theorem ring_layer_card (N : ℕ) [NeZero N] (k : ℕ) (x : ZMod N) :
    (layer k x).card = min (2*k+1) N := by
  classical
  by_cases h : 2*k+1 ≤ N
  · rw [min_eq_left h, layer, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    have ha' : a < N := (Finset.mem_range.mp ha).trans_le h
    have hb' : b < N := (Finset.mem_range.mp hb).trans_le h
    have hc : (a : ZMod N) = (b : ZMod N) := by
      have hc' := congrArg (fun y : ZMod N => y + (k:ZMod N) - x) hab
      simpa only [sub_add_cancel, add_sub_cancel_left] using hc'
    have hv := congrArg ZMod.val hc
    rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hv
  · rw [min_eq_right (by omega : N ≤ 2*k+1)]
    have heq : layer k x = Finset.univ := by
      ext y
      simp only [Finset.mem_univ, iff_true, layer, Finset.mem_image, Finset.mem_range]
      let z := y + (k:ZMod N) - x
      refine ⟨z.val, (ZMod.val_lt z).trans_le (by omega), ?_⟩
      rw [ZMod.natCast_zmod_val]
      dsimp [z]
      ring
    rw [heq, Finset.card_univ, ZMod.card]

/-- Width saturation is exact at each depth, not just at the total horizon. -/
theorem ring_footprint_card (N : ℕ) [NeZero N] (n : ℕ) (x : ZMod N) :
    (footprint n x).card = ∑ k ∈ Finset.range n, min (2*k+1) N := by
  rw [footprint_card]
  simp only [ring_layer_card]

/-- Deduplication beats both coarse bounds. -/
theorem ring_footprint_le (N : ℕ) [NeZero N] (n : ℕ) (x : ZMod N) :
    (footprint n x).card ≤ min (n^2) (n*N) := by
  rw [ring_footprint_card]
  apply le_min
  · calc
      _ ≤ ∑ k ∈ Finset.range n, (2*k+1) :=
        Finset.sum_le_sum fun _ _ => min_le_left _ _
      _ = n^2 := by
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  · calc
      _ ≤ ∑ _ ∈ Finset.range n, N :=
        Finset.sum_le_sum fun _ _ => min_le_right _ _
      _ = n*N := by simp

section Probability
variable [Fintype Ω]

/-- Event mass of an arbitrary finite ensemble. Weights need not factorize. -/
def mass (w : Ω → ℝ) (P : Ω → Prop) : ℝ := by
  classical
  exact ∑ a, if P a then w a else 0

/-- A finite event cover implies the marginal union bound. No independence. -/
theorem mass_cover {J : Type*} (w : Ω → ℝ) (hw : ∀ a, 0 ≤ w a)
    (T : Finset J) (P : Ω → Prop) (Q : J → Ω → Prop)
    (cover : ∀ a, P a → ∃ j ∈ T, Q j a) :
    mass w P ≤ ∑ j ∈ T, mass w (Q j) := by
  classical
  simp only [mass]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : P a
  · obtain ⟨j,hj,hq⟩ := cover a ha
    rw [ite_eq_left ha]
    calc
      w a = (if Q j a then w a else 0) := (ite_eq_left hq).symm
      _ ≤ _ := Finset.single_le_sum (f := fun i : J => if Q i a then w a else 0)
        (fun i _ => by split_ifs <;> simp [hw]) hj
  · rw [ite_eq_right ha]
    exact Finset.sum_nonneg fun j _ => by split_ifs <;> simp [hw]

/-- Each distinct possible local fault contributes at most its marginal cap. -/
theorem cone {bad fault : Ω → ℕ → X → Prop}
    (closed : ClosedNoise bad fault) (start : ∀ a x, ¬bad a 0 x)
    (w : Ω → ℝ) (hw : ∀ a, 0 ≤ w a) (ε : ℝ) (n : ℕ) (x : X)
    (cap : ∀ p ∈ footprint n x, mass w (fun a => fault a (n-1-p.1) p.2) ≤ ε) :
    mass w (fun a => bad a n x) ≤ (footprint n x).card * ε := by
  calc
    _ ≤ ∑ p ∈ footprint n x, mass w (fun a => fault a (n-1-p.1) p.2) :=
      mass_cover w hw _ _ _ fun a ha => trace closed start a n x ha
    _ ≤ ∑ _ ∈ footprint n x, ε := Finset.sum_le_sum cap
    _ = _ := by simp [nsmul_eq_mul]

/-- Line risk grows at most quadratically in the number of local updates. -/
theorem cone_line {bad fault : Ω → ℕ → ℤ → Prop}
    (closed : ClosedNoise bad fault) (start : ∀ a x, ¬bad a 0 x)
    (w : Ω → ℝ) (hw : ∀ a, 0 ≤ w a) (ε : ℝ)
    (cap : ∀ t x, mass w (fun a => fault a t x) ≤ ε) (n : ℕ) (x : ℤ) :
    mass w (fun a => bad a n x) ≤ (n:ℝ)^2 * ε := by
  have h := cone closed start w hw ε n x (fun p _ => cap _ _)
  rwa [line_footprint_card, Nat.cast_pow] at h

/-- Exact wrapped footprint gives the strongest corresponding marginal union cap. -/
theorem cone_ring_exact {N : ℕ} [NeZero N] {bad fault : Ω → ℕ → ZMod N → Prop}
    (closed : ClosedNoise bad fault) (start : ∀ a x, ¬bad a 0 x)
    (w : Ω → ℝ) (hw : ∀ a, 0 ≤ w a) (ε : ℝ)
    (cap : ∀ t x, mass w (fun a => fault a t x) ≤ ε) (n : ℕ) (x : ZMod N) :
    mass w (fun a => bad a n x) ≤ (↑(∑ k ∈ Finset.range n, min (2*k+1) N):ℝ) * ε := by
  have h := cone closed start w hw ε n x (fun p _ => cap _ _)
  rwa [ring_footprint_card] at h

/-- Donor's two coarse caps recovered simultaneously. -/
theorem cone_ring {N : ℕ} [NeZero N] {bad fault : Ω → ℕ → ZMod N → Prop}
    (closed : ClosedNoise bad fault) (start : ∀ a x, ¬bad a 0 x)
    (w : Ω → ℝ) (hw : ∀ a, 0 ≤ w a) (ε : ℝ) (hε : 0 ≤ ε)
    (cap : ∀ t x, mass w (fun a => fault a t x) ≤ ε) (n : ℕ) (x : ZMod N) :
    mass w (fun a => bad a n x) ≤ (↑(min (n^2) (n*N)):ℝ) * ε := by
  apply (cone closed start w hw ε n x (fun p _ => cap _ _)).trans
  apply mul_le_mul_of_nonneg_right _ hε
  exact_mod_cast ring_footprint_le N n x

end Probability
end WaveLib.LocalNoiseCone
