/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathFinLib.Markets.Execution.CriticalTransactionCost
public import MathFinLib.Probability.Analysis.FlatDecayFineGrid

/-!
# Trading often enough brings orders of the wrong sign at every transaction cost

In the market impact game without risk aversion (`impactGameMatrix`), an order of the wrong sign
trades against the direction of the position. For a kernel flat at zero,
`exists_equilibriumFractions_neg` finds such an order at every transaction cost on some grid, whose
dates are close together in groups. Here the grid is not chosen. Let the kernel have a continuous
derivative on `[0, T]`, zero at `0` and negative on `(0, T]`, like the Gaussian kernel. Then for
every horizon `T`, every weight `c > 0` and every cost `θ ≥ 0`, **all** grids of `[0, T]` that are
fine enough leave an order of the wrong sign (`exists_mesh_forall_equilibriumFractions_neg`), and so
do all evenly spaced grids with enough dates (`exists_forall_ge_equilibriumFractions_neg`).

For two traders (`c = 2`) this is the case of Question 4.3 of Deep and Rachev where the dates are
evenly spaced, for kernels with such a derivative. For a single trader (`c = 1`) it concerns the
cheapest schedule (`isMinOn_impactCost_add_iff`).

## Main results

* `exists_mesh_forall_equilibriumFractions_neg`: every fine grid.
* `exists_forall_ge_equilibriumFractions_neg`: every evenly spaced grid with enough dates.
* `exists_forall_ge_equilibriumFractions_gaussian_neg`: the Gaussian kernel.

## What is not proved

How fine the grid must be, as a function of the cost. Kernels flat at zero whose slope vanishes
again later. The weight `c = 0`. That the fractions describe the Nash equilibrium is taken from
Schied and Zhang, except for a single trader. Traders are not risk averse.

## References

* [Deep and Rachev, *The critical transaction cost in market impact games: a proof for convex decay
  kernels, and counterexamples*][DeepRachev2026], Question 4.3
* [Schied and Zhang, *A market impact game under transient price impact*][SchiedZhang2013]
* [Alfonsi, Schied and Slynko, *Order book resilience, price manipulation, and the positive
  portfolio problem*][AlfonsiSchiedSlynko2012], §2

## Tags

price impact, market impact game, transaction cost, trading frequency,
transaction-triggered price manipulation, JEL G14, JEL C72, MSC 91G80
-/

@[expose] public section

namespace MathFinLib.Propagator

open Finset Matrix FlatDecay

variable {G G' : ℝ → ℝ} {θ c T : ℝ}

/-- **Every fine grid leaves an order of the wrong sign, at every transaction cost.** Let the kernel
be strictly positive definite and nonnegative on `[0, T]`, with a continuous derivative that is `0`
at `0` and negative on `(0, T]`. For every weight `c > 0` and every cost `θ ≥ 0` there is a mesh
`h > 0` such that on every grid of dates in `[0, T]` within `h` of each point of `[0, T]` the
equilibrium contains an order of the wrong sign. -/
theorem exists_mesh_forall_equilibriumFractions_neg
    (hΓ : ∀ (n : ℕ) (t : Fin n → ℝ), Function.Injective t → (propagatorMatrix G t).PosDef)
    (hT : 0 < T) (hG₀ : ∀ s ∈ Set.Icc 0 T, 0 ≤ G s)
    (hd : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt G (G' s) (Set.Icc 0 T) s)
    (hG' : ContinuousOn G' (Set.Icc 0 T)) (h0 : G' 0 = 0) (hneg : ∀ s ∈ Set.Ioc 0 T, G' s < 0)
    (hc : 0 < c) (hθ : 0 ≤ θ) :
    ∃ h, 0 < h ∧ ∀ (n : ℕ) (t : Fin n → ℝ), StrictMono t → (∀ i, t i ∈ Set.Icc 0 T) →
      (∀ s ∈ Set.Icc 0 T, ∃ i, |t i - s| ≤ h) → ∃ i, equilibriumFractions G θ c t i < 0 := by
  obtain ⟨h, hh, H⟩ := exists_mesh_forall_neg_of_hasDerivWithinAt
    (D := (c + 1) / 2 * G 0 + 2 * θ) hT hG₀ hd hG' h0 hneg hc one_pos (by linarith)
  refine ⟨h, hh, fun n t ht htm hnet ↦ ?_⟩
  obtain ⟨hdet, hsum⟩ := isUnit_det_impactGameMatrix (hΓ n t ht.injective) hθ hc.le
  have hsol := mulVec_inv_one hdet
  obtain ⟨i, hi⟩ := H n t _ ht htm hnet (by rw [← impactGameMatrix_eq_weightedMatrix]; exact hsol)
  exact ⟨i, div_neg_of_neg_of_pos hi (hsum _ (fun hz ↦ by simp [hz] at hi) hsol)⟩

/-- **Trading often enough brings orders of the wrong sign back.** Under the same hypotheses, for
every cost `θ ≥ 0` all evenly spaced grids of `[0, T]` with enough dates leave an order of the wrong
sign. -/
theorem exists_forall_ge_equilibriumFractions_neg
    (hΓ : ∀ (n : ℕ) (t : Fin n → ℝ), Function.Injective t → (propagatorMatrix G t).PosDef)
    (hT : 0 < T) (hG₀ : ∀ s ∈ Set.Icc 0 T, 0 ≤ G s)
    (hd : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt G (G' s) (Set.Icc 0 T) s)
    (hG' : ContinuousOn G' (Set.Icc 0 T)) (h0 : G' 0 = 0) (hneg : ∀ s ∈ Set.Ioc 0 T, G' s < 0)
    (hc : 0 < c) (hθ : 0 ≤ θ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ i,
      equilibriumFractions G θ c (fun k : Fin (N + 1) ↦ (k : ℕ) * (T / N)) i < 0 := by
  obtain ⟨h, hh, H⟩ :=
    exists_mesh_forall_equilibriumFractions_neg hΓ hT hG₀ hd hG' h0 hneg hc hθ
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (T / h)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hN1 : T / h < N := hN₀.trans_le (by exact_mod_cast hN)
  have hN0 : (0 : ℝ) < N := (div_pos hT hh).trans hN1
  have hτ : 0 < T / N := div_pos hT hN0
  have hNτ : N * (T / N) = T := mul_div_cancel₀ T hN0.ne'
  have hτh : T / N ≤ h := by
    rw [div_le_iff₀ hN0, mul_comm]
    exact ((div_lt_iff₀ hh).1 hN1).le
  refine H _ _ (fun a b hab ↦ ?_) (fun k ↦ ⟨by positivity, ?_⟩) fun s hs ↦ ?_
  · exact mul_lt_mul_of_pos_right (by exact_mod_cast hab) hτ
  · have h1 : ((k : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 k.isLt
    exact (mul_le_mul_of_nonneg_right h1 hτ.le).trans_eq hNτ
  · have h1 : 0 ≤ s / (T / N) := div_nonneg hs.1 hτ.le
    have h2 : s / (T / N) ≤ N := by
      rw [div_le_iff₀ hτ, hNτ]
      exact hs.2
    have h3 : ⌊s / (T / N)⌋₊ < N + 1 := Nat.lt_succ_of_le (Nat.floor_le_of_le h2)
    refine ⟨⟨⌊s / (T / N)⌋₊, h3⟩, ?_⟩
    have h4 := (le_div_iff₀ hτ).1 (Nat.floor_le h1)
    have h5 := (div_lt_iff₀ hτ).1 (Nat.lt_floor_add_one (s / (T / N)))
    rw [abs_le]
    constructor <;> simp only <;> linarith

/-- With the Gaussian kernel, at every horizon and every transaction cost, all evenly spaced grids
with enough dates leave an order of the wrong sign. -/
theorem exists_forall_ge_equilibriumFractions_gaussian_neg {ρ : ℝ} (hρ : 0 < ρ) (hT : 0 < T)
    (hc : 0 < c) (hθ : 0 ≤ θ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ i, equilibriumFractions (fun s ↦ Real.exp (-ρ * s ^ 2)) θ c
      (fun k : Fin (N + 1) ↦ (k : ℕ) * (T / N)) i < 0 := by
  refine exists_forall_ge_equilibriumFractions_neg
    (G' := fun s ↦ Real.exp (-ρ * s ^ 2) * (-ρ * (2 * s)))
    ((posDefKernel_iff_posDef _).1 (posDefKernel_gaussian hρ)) hT
    (fun _ _ ↦ (Real.exp_pos _).le) (fun s _ ↦ ?_) (by fun_prop) (by simp) (fun s hs ↦ ?_) hc hθ
  · have h1 : HasDerivAt (fun s : ℝ ↦ -ρ * s ^ 2) (-ρ * (2 * s)) s := by
      simpa using (hasDerivAt_pow 2 s).const_mul (-ρ)
    exact h1.exp.hasDerivWithinAt
  · have h1 : 0 < ρ * (2 * s) := mul_pos hρ (by linarith [hs.1])
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith)

end MathFinLib.Propagator
