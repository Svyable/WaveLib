/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: 0BSD
Authors: Sven Hardy Benson
-/
module
public import WaveLib.Seed.NativeFourier
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.VecNotation
import Lean.Elab.Tactic.Omega

/-!
# Real-input one-sided Fourier energy

The unnormalized DFT of a real signal has conjugate mirror bins. Its exact
one-sided energy must count DC and even-length Nyquist once and other bins
twice. The sample count is essential, even given the number of stored bins.
-/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace WaveLib.Spectrum

variable {N : ℕ} [NeZero N]

/-- Negative-frequency partner of a finite bin, modulo the sample count. -/
def mirrorBin (k : Fin N) : Fin N :=
  (ZMod.finEquiv N).symm (-ZMod.finEquiv N k)

private theorem char_conj (t : ZMod N) :
    (starRingEnd ℂ) (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj]

/-- Real-input Fourier coefficients at mirrored bins are complex conjugates. -/
theorem dftBin_real_conj (x : Fin N → ℝ) (k : Fin N) :
    dftBin (fun i => (x i : ℂ)) (mirrorBin k) =
      (starRingEnd ℂ) (dftBin (fun i => (x i : ℂ)) k) := by
  rw [dftBin_eq_native, dftBin_eq_native, mirrorBin, RingEquiv.apply_symm_apply]
  simp only [ZMod.dft_apply, smul_eq_mul, map_sum, map_mul, char_conj,
    Complex.conj_ofReal, mul_neg, neg_neg]

/-- The mirror map is an involution. -/
theorem mirrorBin_involutive : Function.Involutive (mirrorBin : Fin N → Fin N) := by
  intro k
  simp [mirrorBin]

private theorem equiv_val (k : Fin N) : (ZMod.finEquiv N k).val = k.val := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

/-- Away from DC, the mirror index is exactly N minus the bin index. -/
theorem mirrorBin_val (k : Fin N) (hk : k.val ≠ 0) :
    (mirrorBin k).val = N - k.val := by
  have h : ZMod.finEquiv N k ≠ 0 := by
    intro h
    apply hk
    rw [← equiv_val k, h, ZMod.val_zero]
  let _ : NeZero (ZMod.finEquiv N k) := ⟨h⟩
  rw [← equiv_val (mirrorBin k), mirrorBin, RingEquiv.apply_symm_apply,
    ZMod.val_neg_of_ne_zero, equiv_val]

/-- DC has itself as its mirror. -/
theorem mirrorBin_dc (k : Fin N) (hk : k.val = 0) : mirrorBin k = k := by
  have h : ZMod.finEquiv N k = 0 := by
    apply ZMod.val_injective N
    rw [equiv_val, hk, ZMod.val_zero]
  apply (ZMod.finEquiv N).injective
  rw [mirrorBin, RingEquiv.apply_symm_apply, h, neg_zero]

/-- Retained bins of a real-input one-sided spectrum: DC through floor(N/2). -/
def oneSidedBins (N : ℕ) : Finset (Fin N) :=
  univ.filter fun k => 2 * k.val ≤ N

/-- Weight 1 at DC and Nyquist, weight 2 at other retained bins. -/
def oneSidedWeight (k : Fin N) : ℝ :=
  if k.val = 0 ∨ 2 * k.val = N then 1 else 2

/-- Weighted energy from the stored one-sided squared magnitudes. -/
def oneSidedEnergy (X : Fin N → ℝ) : ℝ :=
  ∑ k ∈ oneSidedBins N, oneSidedWeight k * X k

/-- Pairing identity for any mirror-invariant finite bin values. -/
theorem sum_eq_oneSidedEnergy (X : Fin N → ℝ)
    (hX : ∀ k, X (mirrorBin k) = X k) :
    (∑ k, X k) = oneSidedEnergy X := by
  let inside : Finset (Fin N) := univ.filter fun k => 0 < k.val ∧ 2 * k.val < N
  let outside : Finset (Fin N) := univ.filter fun k => N < 2 * k.val
  have hmem (k : Fin N) (hk : k ∈ inside) : mirrorBin k ∈ outside := by
    simp only [inside, mem_filter, mem_univ, true_and] at hk
    simp only [outside, mem_filter, mem_univ, true_and]
    rw [mirrorBin_val k (by omega)]
    have := k.isLt
    omega
  have hout (k : Fin N) (hk : k ∈ outside) : mirrorBin k ∈ inside := by
    simp only [outside, mem_filter, mem_univ, true_and] at hk
    simp only [inside, mem_filter, mem_univ, true_and]
    rw [mirrorBin_val k (by omega)]
    have := k.isLt
    omega
  have hsum : (∑ k ∈ inside, X k) = ∑ k ∈ outside, X k := by
    refine sum_bij (fun k _ => mirrorBin k) hmem ?_ ?_ ?_
    · intro a ha b hb hab
      exact mirrorBin_involutive.injective hab
    · intro b hb
      exact ⟨mirrorBin b, hout b hb, mirrorBin_involutive b⟩
    · intro k hk
      exact (hX k).symm
  have hsplit : (∑ k ∈ oneSidedBins N, X k) +
      (∑ k ∈ outside, X k) = ∑ k, X k := by
    simpa only [oneSidedBins, outside, not_le] using
      (sum_filter_add_sum_filter_not (s := (univ : Finset (Fin N)))
        (p := fun k => 2 * k.val ≤ N) (f := X))
  have hweighted : oneSidedEnergy X =
      (∑ k ∈ oneSidedBins N, X k) + ∑ k ∈ inside, X k := by
    have hfilter : (oneSidedBins N).filter (fun k => 0 < k.val ∧ 2 * k.val < N) = inside := by
      ext k
      simp only [oneSidedBins, inside, mem_filter, mem_univ, true_and]
      omega
    rw [oneSidedEnergy, ← hfilter, sum_filter]
    rw [← sum_add_distrib]
    refine sum_congr rfl ?_
    intro k hk
    simp only [oneSidedBins, mem_filter, mem_univ, true_and] at hk
    change (if k.val = 0 ∨ 2 * k.val = N then (1 : ℝ) else 2) * X k =
      X k + if 0 < k.val ∧ 2 * k.val < N then X k else 0
    by_cases h : k.val = 0 ∨ 2 * k.val = N
    · have h' : ¬(0 < k.val ∧ 2 * k.val < N) := by omega
      rw [ite_eq_left h, ite_eq_right h', one_mul, add_zero]
    · have h' : 0 < k.val ∧ 2 * k.val < N := by omega
      rw [ite_eq_right h, ite_eq_left h']
      ring
  rw [hweighted, hsum, hsplit]

/-- Exact Parseval energy from real-input one-sided bins. -/
theorem oneSided_parseval (x : Fin N → ℝ) :
    oneSidedEnergy (fun k => binEnergy (dftBin (fun i => (x i : ℂ)) k)) =
      (N : ℝ) * ∑ i, x i ^ 2 := by
  rw [← sum_eq_oneSidedEnergy _ (fun k => by
    rw [dftBin_real_conj, binEnergy, binEnergy]
    simp)]
  rw [dftBin_energy]
  simp [binEnergy, Real.norm_eq_abs, sq_abs]

/-- A retained readout index embeds in the full DFT bin set. -/
def storedBin (k : Fin (N / 2 + 1)) : Fin N :=
  ⟨k.val, by have hn := Nat.pos_of_ne_zero (NeZero.ne N); have hk := k.isLt; omega⟩

/-- Weighted full DFT energy computed from exactly floor(N/2)+1 stored values. -/
def readoutEnergy (N : ℕ) [NeZero N] (P : Fin (N / 2 + 1) → ℝ) : ℝ :=
  ∑ k, oneSidedWeight (storedBin k) * P k

/-- The compact readout convention agrees exactly with the retained-bin sum. -/
theorem oneSidedEnergy_eq_readout (X : Fin N → ℝ) :
    oneSidedEnergy X = readoutEnergy N (fun k => X (storedBin k)) := by
  rw [oneSidedEnergy, readoutEnergy]
  symm
  refine sum_bij (fun k _ => storedBin k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [oneSidedBins, mem_filter, mem_univ, true_and]
    change 2 * k.val ≤ N
    have := k.isLt
    omega
  · intro a ha b hb hab
    apply Fin.ext
    exact congrArg (fun j : Fin N => j.val) hab
  · intro b hb
    simp only [oneSidedBins, mem_filter, mem_univ, true_and] at hb
    exact ⟨⟨b.val, by omega⟩, mem_univ _, Fin.ext rfl⟩
  · intro k hk
    rfl

/-- Exact full energy from a compact real-input DFT squared-magnitude readout. -/
theorem readout_parseval (x : Fin N → ℝ) :
    readoutEnergy N (fun k => binEnergy (dftBin (fun i => (x i : ℂ)) (storedBin k))) =
      (N : ℝ) * ∑ i, x i ^ 2 := by
  rw [← oneSidedEnergy_eq_readout (fun j => binEnergy (dftBin (fun i => (x i : ℂ)) j))]
  exact oneSided_parseval x

/-- Divide weighted spectral energy by the sample count for total sample energy. -/
theorem readout_sample_energy (x : Fin N → ℝ) :
    readoutEnergy N (fun k => binEnergy (dftBin (fun i => (x i : ℂ)) (storedBin k))) /
      (N : ℝ) = ∑ i, x i ^ 2 := by
  rw [readout_parseval, mul_div_cancel_left₀ _ (NeZero.ne (N : ℝ))]

/-- The one-sided bin count for N=4 equals the count for N=5. -/
theorem same_stored_count : (oneSidedBins 4).card = 3 ∧ (oneSidedBins 5).card = 3 := by
  decide

/-- Unit impulse has every unnormalized complex spectral bin equal to one. -/
theorem impulse_dft (k : Fin N) :
    dftBin (fun i => if i.val = 0 then (1 : ℂ) else 0) k = 1 := by
  let j : Fin N := ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩
  rw [dftBin, sum_eq_single j]
  · simp [j, WaveLib.Frequency.phasor]
  · intro i hi hij
    have h : i.val ≠ 0 := by
      intro hz
      apply hij
      apply Fin.ext
      exact hz
    simp [h]
  · simp

/-- DC is counted exactly once for the size-one spectrum. -/
theorem oneSided_one (X : Fin 1 → ℝ) : oneSidedEnergy X = X 0 := by
  simp [oneSidedEnergy, oneSidedBins, oneSidedWeight]

/-- Size four has two once-weighted singleton bins and one doubled bin. -/
theorem oneSided_four (X : Fin 4 → ℝ) : oneSidedEnergy X =
    X 0 + 2 * X 1 + X 2 := by
  simp [oneSidedEnergy, oneSidedBins, oneSidedWeight, sum_filter, Fin.sum_univ_succ]
  ring

/-- Size five retains DC and two doubled bins, with no Nyquist singleton. -/
theorem oneSided_five (X : Fin 5 → ℝ) : oneSidedEnergy X =
    X 0 + 2 * X 1 + 2 * X 2 := by
  simp [oneSidedEnergy, oneSidedBins, oneSidedWeight, sum_filter, Fin.sum_univ_succ]
  ring

/-- Identical stored impulse magnitudes and counts yield different total DFT
energies at sample counts four and five. -/
theorem impulse_count_ambiguity :
    oneSidedEnergy (fun k : Fin 4 =>
      binEnergy (dftBin (fun i => if i.val = 0 then (1 : ℂ) else 0) k)) = 4 ∧
    oneSidedEnergy (fun k : Fin 5 =>
      binEnergy (dftBin (fun i => if i.val = 0 then (1 : ℂ) else 0) k)) = 5 := by
  simp only [impulse_dft, binEnergy, norm_one, one_pow]
  rw [oneSided_four, oneSided_five]
  norm_num

/-- At fixed size four, equal raw half-spectrum sums do not determine full
energy: a magnitude-two DC coefficient and a magnitude-two interior one
both have raw squared sum four but weighted totals four and eight. -/
theorem raw_half_sum_ambiguity :
    (∑ k ∈ oneSidedBins 4, (![4,0,0,0] : Fin 4 → ℝ) k) = 4 ∧
    (∑ k ∈ oneSidedBins 4, (![0,4,0,4] : Fin 4 → ℝ) k) = 4 ∧
    oneSidedEnergy (![4,0,0,0] : Fin 4 → ℝ) = 4 ∧
    oneSidedEnergy (![0,4,0,4] : Fin 4 → ℝ) = 8 := by
  rw [oneSided_four, oneSided_four]
  norm_num [oneSidedBins, sum_filter, Fin.sum_univ_succ]

end WaveLib.Spectrum
