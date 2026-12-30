-- SPDX-License-Identifier: 0BSD
import WaveLib.NMR.Saturation
import WaveLib.NMR.Physical
import WaveLib.NMR.Mixture

/-! # Timestamp and exponential forms of the NMR frontier

Here the input list contains actual timestamp errors, before alternating
signs. Pulse order is weak, so zero-length segments are permitted.
The mixture corollary uses positive sample spacing and relaxation rates.
-/
namespace WaveLib.NMR.Frontier
noncomputable section

theorem flip_length (s : ℝ) (xs : List ℝ) :
    (Global.flip s xs).length = xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => rw [Global.flip, List.length_cons, ih, List.length_cons]

def values (a δ : ℝ) (n : ℕ) : Set ℝ :=
  {b | ∃ xs : List ℝ, xs.length = n ∧ Global.box δ xs ∧ Design.alternating xs = 0 ∧
    Saturation.legal 0 (Global.heights a 1 0 (Global.flip 1 xs)) ∧
    b = Global.energy a (Global.flip 1 xs)}

theorem timestamps (a δ : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ δ) (n : ℕ) :
    IsGreatest (values a δ n) (n*(2*a^3/3) + Edge.bound a (min δ a) 0 n) := by
  have h := Saturation.all_budgets a δ ha hd n
  constructor
  · obtain ⟨ds,hl,hb,hz,ho,hv⟩ := h.1
    have he := Global.balance 1 (Global.flip 1 ds)
    rw [Global.involution 1 ds abs_one, one_mul] at he
    refine ⟨Global.flip 1 ds, (flip_length 1 ds).trans hl,
      (Global.flip_box 1 δ ds abs_one).mpr hb, he.symm.trans hz, ?_, ?_⟩
    · rwa [Global.involution 1 ds abs_one]
    · rwa [Global.involution 1 ds abs_one]
  · rintro _ ⟨xs,hl,hb,hz,ho,rfl⟩
    exact h.2 ⟨Global.flip 1 xs, (flip_length 1 xs).trans hl,
      (Global.flip_box 1 δ xs abs_one).mpr hb, by rw [Global.balance,hz,mul_zero],ho,rfl⟩

theorem even (a δ : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ δ) (m : ℕ) :
    let n : ℝ := 2*m
    let e := min δ a
    IsGreatest (values a δ (2*m)) (n*(2*a^3/3) + 2*a*n*(n^2-1)*e^2/3) := by
  have h := timestamps a δ ha hd (2*m)
  rw [Edge.even_closed] at h
  push_cast at h
  exact h

theorem odd (a δ : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ δ) (m : ℕ) :
    let n : ℝ := 2*m+1
    let e := min δ a
    IsGreatest (values a δ (2*m+1))
      (n*(2*a^3/3) + 2*a*n*(n^2-1)*e^2/3 - 2*(n-1)*(a-e)*e^2) := by
  have h := timestamps a δ ha hd (2*m+1)
  rw [Edge.odd_closed] at h
  push_cast at h
  simpa only [add_sub_cancel_right, ← add_sub_assoc] using h

/-- Identifiability in the original rate coordinates, with repeated rates pooled. -/
theorem rates {ι κ : Type} (m : ℕ) (s : Finset ι) (t : Finset κ)
    (R w : ι → ℝ) (S v : κ → ℝ) (Δ : ℝ) (hΔ : 0 < Δ)
    (hs : s.card ≤ m) (ht : t.card ≤ m)
    (h : ∀ k : ℕ, k < 2*m →
      Mixture.sample s (fun i => Real.exp (-Δ*R i)) w k =
      Mixture.sample t (fun j => Real.exp (-Δ*S j)) v k) :
    Mixture.mass s R w = Mixture.mass t S v := by
  have hi : Function.Injective (fun x : ℝ => Real.exp (-Δ*x)) := by
    intro x y he
    exact mul_left_cancel₀ (neg_ne_zero.mpr hΔ.ne') (Real.exp_injective he)
  have hu := Mixture.identify m s t (fun i => Real.exp (-Δ*R i)) w
    (fun j => Real.exp (-Δ*S j)) v hs ht h
  funext z
  have he (x : ℝ) : Real.exp (-Δ*x) = Real.exp (-Δ*z) ↔ x = z := hi.eq_iff
  simpa only [Mixture.mass,he] using congrFun hu (Real.exp (-Δ*z))

end
end WaveLib.NMR.Frontier

