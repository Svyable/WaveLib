-- SPDX-License-Identifier: 0BSD
import WaveLib.NMR.Global

/-! # Global maximum for every timestamp budget

Nonnegative gaps allow coincident pulses. Once the budget reaches half
a spacing, the entire echo triangle is attainable. The cap therefore
depends on min(budget, half spacing), including the odd parity term.
-/
namespace WaveLib.NMR.Saturation
open WaveLib.NMR.Global WaveLib.NMR.Edge
noncomputable section

/-- Each segment has length given by the sum of the signed local heights. -/
def legal (q : ℝ) : List ℝ → Prop
  | [] => 0 ≤ q
  | x :: xs => 0 ≤ q+x ∧ legal x xs

lemma legal_mono (x y : ℝ) (xs : List ℝ) (h : x ≤ y) (hx : legal x xs) :
    legal y xs := by
  cases xs with
  | nil => exact le_trans hx h
  | cons a as' =>
    rw [legal] at hx ⊢
    exact ⟨by linarith [hx.1],hx.2⟩

theorem small_ordered (a s u q : ℝ) (ds : List ℝ) (hs : |s| = 1)
    (h : box a ds) (hu : u+ds.sum = 0) (hq : 0 ≤ q+s*(2*u)) :
    legal q (heights a s u ds) := by
  induction ds generalizing s u q with
  | nil =>
    simp at hu
    simpa [hu,heights,legal] using hq
  | cons d ds ih =>
    have hd : |s*d| ≤ a := by rw [abs_mul, hs, one_mul]; exact h d (by simp)
    obtain ⟨l,r⟩ := abs_le.mp hd
    rw [List.sum_cons, ← add_assoc] at hu
    rw [heights, legal]
    exact ⟨by linarith, ih (-s) (u+d) _ (by simpa using hs)
      (fun y hy => h y (by simp [hy])) hu (by linarith)⟩

theorem total_height (a s u : ℝ) (ds : List ℝ) (hu : u+ds.sum = 0) :
    (heights a s u ds).sum = ds.length*a + s*u := by
  induction ds generalizing s u with
  | nil => simp at hu; simp [heights,hu]
  | cons d ds ih =>
    rw [List.sum_cons, ← add_assoc] at hu
    rw [heights, List.sum_cons, ih (-s) (u+d) hu, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

lemma triangle_aux (n : ℕ) (x : ℝ) (xs : List ℝ)
    (hn : xs.length = n) (hx : 0 ≤ x) (hl : legal x xs) :
    2*x^3/3 + cubes xs ≤ 2*(x+xs.sum)^3/3 := by
  induction n using Nat.strong_induction_on generalizing x xs with
  | ind n ih =>
    cases xs with
    | nil => simp [cubes]
    | cons y ys =>
      rw [legal] at hl
      have hp := hl.1
      by_cases hy : 0 ≤ y
      · have step := ih ys.length (by simp at hn; omega) (x+y) ys rfl hp
          (legal_mono y (x+y) ys (by linarith) hl.2)
        have hh := mul_nonneg (mul_nonneg hx hy) hp
        unfold cubes at step ⊢
        rw [List.map_cons, List.sum_cons, List.sum_cons]
        linarith only [step, hh]
      · cases ys with
        | nil =>
          have hh := hl.2
          rw [legal] at hh
          contradiction
        | cons z zs =>
          have hh := hl.2
          rw [legal] at hh
          have hz : 0 ≤ z := by linarith [hh.1]
          have step := ih zs.length (by simp at hn; omega) (x+y+z) zs rfl
            (by linarith) (legal_mono z (x+y+z) zs (by linarith) hh.2)
          have hw := mul_nonneg (mul_nonneg hp hh.1) (add_nonneg hz hx)
          unfold cubes at step ⊢
          simp only [List.map_cons,List.sum_cons]
          linarith only [step,hw]

theorem triangle (a : ℝ) (ds : List ℝ) (hb : ds.sum = 0)
    (hl : legal 0 (heights a 1 0 ds)) :
    energy a ds ≤ 2*(ds.length*a)^3/3 := by
  have ht := total_height a 1 0 ds (by simp [hb])
  have h := triangle_aux _ 0 (heights a 1 0 ds) rfl le_rfl hl
  rw [ht] at h
  simpa [energy, integrate] using h

lemma cap (a : ℝ) (n : ℕ) :
    n*(2*a^3/3) + bound a a 0 n = 2*(n*a)^3/3 := by
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨m,rfl⟩ := he
    rw [← two_mul, even_closed]
    push_cast
    ring
  · obtain ⟨m,rfl⟩ := ho
    rw [odd_closed]
    push_cast
    ring

/-- Exact maximum of the integrated square for n pulses at total time 2na,
with any globally refocused, ordered perturbation of radius δ. -/
theorem all_budgets (a δ : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ δ) (n : ℕ) :
    IsGreatest {b : ℝ | ∃ ds : List ℝ, ds.length = n ∧ box δ ds ∧ ds.sum = 0 ∧
      legal 0 (heights a 1 0 ds) ∧ b = energy a ds}
      (n*(2*a^3/3) + bound a (min δ a) 0 n) := by
  have h := sharp a (min δ a) (le_min hd ha) (min_le_right _ _) n
  constructor
  · obtain ⟨ds,hl,hb,hz,he⟩ := h.1
    exact ⟨ds,hl,fun d hmem => (hb d hmem).trans (min_le_left _ _),hz,
      small_ordered a 1 0 0 ds abs_one (fun d hmem => (hb d hmem).trans (min_le_right _ _))
        (by simp [hz]) (by simp),he⟩
  · rintro _ ⟨ds,hl,hb,hz,ho,rfl⟩
    rcases le_total δ a with hδ | hδ
    · exact h.2 ⟨ds,hl,by rwa [min_eq_left hδ],hz,rfl⟩
    · rw [min_eq_right hδ, cap, ← hl]
      exact triangle a ds hz ho

end
end WaveLib.NMR.Saturation
