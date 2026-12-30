-- SPDX-License-Identifier: 0BSD
import WaveLib.NMR.Edge

/-! # Sharp global diffusion loss under pulse jitter

Ideal pulses are at a,3a,...,(2n−1)a. Use signed displacements dᵢ =
(−1)^(i−1) δᵢ. This change of coordinates is involutive and preserves
the box. Exact terminal refocusing is sum dᵢ = 0. In the local slope
frame the ith pulse height is a+s(u+v), where u,v are consecutive partial
sums and s is the current sign. Integration telescopes to two thirds
the sum of the cubed heights, even for negative heights. Only endpoint
refocusing is imposed. The maximum uses the parity formulas in Edge.
-/

namespace WaveLib.NMR.Global
open WaveLib.NMR.Edge
noncomputable section

def flip (s : ℝ) : List ℝ → List ℝ
  | [] => []
  | d :: ds => s*d :: flip (-s) ds

theorem square {s : ℝ} (hs : |s| = 1) : s^2 = 1 := by
  rw [← sq_abs, hs, one_pow]

theorem involution (s : ℝ) (ds : List ℝ) (hs : |s| = 1) :
    flip s (flip s ds) = ds := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih =>
    rw [flip, flip, ih (-s) (by simpa using hs), ← mul_assoc, ← sq, square hs, one_mul]

def box (e : ℝ) (ds : List ℝ) := ∀ d ∈ ds, |d| ≤ e

theorem flip_box (s e : ℝ) (ds : List ℝ) (hs : |s| = 1) :
    box e (flip s ds) ↔ box e ds := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih =>
    rw [flip]
    simp only [box, List.forall_mem_cons, abs_mul, hs, one_mul]
    exact and_congr_right fun _ => ih (-s) (by simpa using hs)

theorem balance (s : ℝ) (ds : List ℝ) :
    (flip s ds).sum = s * Design.alternating ds := by
  induction ds generalizing s with
  | nil => simp [flip, Design.alternating]
  | cons d ds ih =>
    rw [flip, List.sum_cons, ih, Design.alternating]
    ring

def heights (a s u : ℝ) : List ℝ → List ℝ
  | [] => []
  | d :: ds => (a + s*(u+(u+d))) :: heights a (-s) (u+d) ds

theorem gap (a s u d f : ℝ) :
    (a+s*(u+(u+d))) + (a+(-s)*((u+d)+(u+d+f))) =
      2*a + (-s)*f - s*d := by ring

/-- Integrated square along the piecewise linear path from zero, visiting
alternating signed heights, then returning to zero. -/
def integral (q : ℝ) : List ℝ → ℝ
  | [] => q^3/3
  | x :: xs => (x+q)^3/12 + (x+q)*((x-q)/2)^2 + integral x xs

def cubes (xs : List ℝ) := (xs.map fun x => 2*x^3/3).sum

theorem integrate (q : ℝ) (xs : List ℝ) : integral q xs = q^3/3 + cubes xs := by
  induction xs generalizing q with
  | nil => simp [integral, cubes]
  | cons x xs ih =>
    rw [integral, ih]
    simp only [cubes, List.map_cons, List.sum_cons]
    ring

def energy (a : ℝ) (ds : List ℝ) := integral 0 (heights a 1 0 ds)

def potential (a e u : ℝ) := 2*(a^2-e^2)*u + 8*u^3/3

def charge (a e s u : ℝ) : List ℝ → ℝ
  | [] => 0
  | d :: ds => cost a e s u (u+d) + charge a e (-s) (u+d) ds

lemma step (a e s u v : ℝ) (hs : |s| = 1) :
    2*(a+s*(u+v))^3/3 - 2*a^3/3 =
      cost a e s u v + s*(potential a e u + potential a e v) := by
  unfold cost potential
  have h := square hs
  linear_combination (2/3*s*(u+v)^3 + 2*a*(u+v)^2) * h

theorem telescope (a e s u : ℝ) (ds : List ℝ) (hs : |s| = 1) (hu : u+ds.sum = 0) :
    cubes (heights a s u ds) - ds.length*(2*a^3/3) =
      charge a e s u ds + s*potential a e u := by
  induction ds generalizing s u with
  | nil =>
    simp at hu
    simp [heights, cubes, charge, potential, hu]
  | cons d ds ih =>
    rw [List.sum_cons, ← add_assoc] at hu
    have ht := ih (-s) (u+d) (by simpa using hs) hu
    rw [heights, charge, List.length_cons, Nat.cast_add, Nat.cast_one]
    unfold cubes at ht ⊢
    rw [List.map_cons, List.sum_cons]
    linarith only [ht, step a e s u (u+d) hs]

theorem exact_loss (a e : ℝ) (ds : List ℝ) (h : ds.sum = 0) :
    energy a ds - ds.length*(2*a^3/3) = charge a e 1 0 ds := by
  rw [energy, integrate]
  simpa [potential] using telescope a e 1 0 ds abs_one (by simp [h])

lemma snoc (a e s u : ℝ) (ds : List ℝ) (y : ℝ) (hs : |s| = 1) :
    ∃ t : ℝ, |t| = 1 ∧ charge a e s u (ds ++ [y]) =
      charge a e s u ds + cost a e t (u+ds.sum) (u+ds.sum+y) := by
  induction ds generalizing s u with
  | nil => exact ⟨s,hs,by simp [charge]⟩
  | cons d ds ih =>
    obtain ⟨t,ht,h⟩ := ih (-s) (u+d) (by simpa using hs)
    refine ⟨t,ht,?_⟩
    rw [List.cons_append, charge, charge, h, List.sum_cons]
    simp only [add_assoc]

lemma split_last {α : Type} (ds : List α) (h : ds ≠ []) :
    ∃ ys y, ds = ys ++ [y] := by
  induction ds using List.reverseRecOn with
  | nil => contradiction
  | append_singleton ys y _ => exact ⟨ys,y,rfl⟩

lemma reverse_cost (a e t u v : ℝ) : cost a e t u v = cost a e t v u := by
  unfold cost
  ring

theorem upper (a e : ℝ) (he : 0 ≤ e) (ha : e ≤ a) (n : ℕ)
    (s k u : ℝ) (ds : List ℝ) (hl : ds.length = n) (hs : |s| = 1)
    (hu : |u| ≤ k) (hv : |u+ds.sum| ≤ k) (hb : box e ds) :
    charge a e s u ds ≤ bound a e k n := by
  induction n using Nat.twoStepInduction generalizing s k u ds with
  | zero =>
    have hd := List.length_eq_zero_iff.mp hl
    subst ds
    simp [charge, bound]
  | one =>
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp hl
    have hx : |x| ≤ e := hb x (by simp)
    simp only [List.sum_singleton] at hv
    rw [charge, charge, add_zero, bound]
    exact middle a e s k u (u+x) he ha hs hu hv (by simpa using hx)
  | more n ih _ =>
    cases ds with
    | nil => simp at hl
    | cons d tail =>
      obtain ⟨ys,y,rfl⟩ := split_last tail (by intro h; simp [h] at hl)
      simp only [List.length_cons, List.length_append, List.length_nil] at hl
      simp only [List.sum_cons, List.sum_append, List.sum_nil, add_zero, ← add_assoc] at hv
      have hd := hb d (by simp)
      have hy := hb y (by simp)
      have hm : box e ys := fun x hx => hb x (by simp [hx])
      have h1 : |u+d| ≤ k+e := (abs_add_le _ _).trans (add_le_add hu hd)
      have h2 : |u+d+ys.sum| ≤ k+e := by
        have ht := abs_add_le (u+d+ys.sum+y) (-y)
        rw [add_neg_cancel_right, abs_neg] at ht
        exact ht.trans (add_le_add hv hy)
      have hn : |-s| = 1 := by simpa using hs
      obtain ⟨t,ht,hc⟩ := snoc a e (-s) (u+d) ys y hn
      have mid := ih (-s) (k+e) (u+d) ys (by omega) hn h1 h2 hm
      have left := edge a e s k u (u+d) he ha hs hu (by simpa using hd)
      have right := edge a e t k (u+d+ys.sum+y) (u+d+ys.sum) he ha ht hv
        (by rw [show u+d+ys.sum-(u+d+ys.sum+y) = -y by ring, abs_neg]; exact hy)
      rw [charge, hc, reverse_cost a e t, bound]
      linarith only [left,mid,right]

lemma saturated (a e s k z : ℝ) (hz : |z| = 1) :
    cost a e s (z*k) (z*(k+e)) = 2*a*(2*k+e)^2 := by
  unfold cost
  rw [show z*(k+e) - z*k = z*e by ring, mul_pow, square hz,
    show z*k+z*(k+e) = z*(2*k+e) by ring, mul_pow, square hz]
  ring

/-- Walk out at full speed and back. For odd length use a stationary
middle step, with the orientation chosen by the sign of that pulse. -/
theorem witness (a e : ℝ) (he : 0 ≤ e) (n : ℕ) (s k : ℝ) (hs : |s| = 1) :
    ∃ (z : ℝ) (ds : List ℝ), |z| = 1 ∧ ds.length = n ∧ box e ds ∧
      ds.sum = 0 ∧ charge a e s (z*k) ds = bound a e k n := by
  induction n using Nat.twoStepInduction generalizing s k with
  | zero => exact ⟨1, [], abs_one, rfl, by simp [box], rfl, by simp [charge,bound]⟩
  | one =>
    refine ⟨s,[0],hs,rfl,by simpa [box] using he,by simp,?_⟩
    rw [charge, charge, add_zero, add_zero, bound]
    unfold cost
    linear_combination (8*a*k^2+4*k*e^2) * square hs
  | more n ih _ =>
    have hn : |-s| = 1 := by simpa using hs
    obtain ⟨z,ys,hz,hl,hb,hy,hc⟩ := ih (-s) (k+e) hn
    obtain ⟨t,_,ht⟩ := snoc a e (-s) (z*(k+e)) ys (-(z*e)) hn
    refine ⟨z,z*e :: (ys ++ [-(z*e)]),hz,by simp [hl],?_,by simp [hy],?_⟩
    · intro d hd
      simp at hd
      rcases hd with rfl | hd | rfl
      · simp [abs_mul,hz,abs_of_nonneg he]
      · exact hb d hd
      · simp [abs_mul,hz,abs_of_nonneg he]
    · rw [charge, show z*k+z*e = z*(k+e) by ring, ht, hc, hy, add_zero,
        show z*(k+e) + -(z*e) = z*k by ring, reverse_cost a e t,
        saturated a e s k z hz, saturated a e t k z hz, bound]
      ring

theorem sharp (a e : ℝ) (he : 0 ≤ e) (ha : e ≤ a) (n : ℕ) :
    IsGreatest {b : ℝ | ∃ ds : List ℝ, ds.length = n ∧ box e ds ∧
      ds.sum = 0 ∧ b = energy a ds} (n*(2*a^3/3) + bound a e 0 n) := by
  constructor
  · obtain ⟨z,ds,_,hl,hb,hy,hc⟩ := witness a e he n 1 0 abs_one
    refine ⟨ds,hl,hb,hy,?_⟩
    rw [mul_zero] at hc
    have h := exact_loss a e ds hy
    rw [hl, hc] at h
    linarith
  · rintro b ⟨ds,hl,hb,hy,rfl⟩
    have h := exact_loss a e ds hy
    rw [hl] at h
    have hmax := upper a e he ha n 1 0 0 ds hl abs_one (by simp) (by simp [hy]) hb
    linarith

end
end WaveLib.NMR.Global
