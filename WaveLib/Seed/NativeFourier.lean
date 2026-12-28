/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: 0BSD
Authors: Sven Hardy Benson
-/
module

public import WaveLib.Seed.Spectrum
public import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.VecNotation

/-!
# Native Fourier interoperability

Identify the existing finite-index signal definitions with Mathlib's bundled
`ZMod.dft`. Inversion is inherited from the native linear equivalence, not
proved by a second discrete Fourier library. No floating-point DSP claims.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Finset

namespace WaveLib.Spectrum

variable {N : ℕ} [NeZero N]

private theorem finEquiv_cast (i : Fin N) :
    ZMod.finEquiv N i = (i.val : ZMod N) := by
  apply ZMod.val_injective N
  rw [ZMod.val_natCast_of_lt i.isLt]
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

private theorem char_pos (i k : Fin N) :
    ZMod.stdAddChar (ZMod.finEquiv N i * ZMod.finEquiv N k) =
      WaveLib.Frequency.phasor (2 * Real.pi * (k.val : ℝ) / (N : ℝ)) i.val := by
  rw [finEquiv_cast, finEquiv_cast]
  have h : (i.val : ZMod N) * (k.val : ZMod N) =
      ((i.val : ℤ) * (k.val : ℤ) : ℤ) := by push_cast; rfl
  rw [h, ZMod.stdAddChar_coe, WaveLib.Frequency.phasor]
  congr 1
  push_cast
  ring

private theorem char_neg (i k : Fin N) :
    ZMod.stdAddChar (-(ZMod.finEquiv N i * ZMod.finEquiv N k)) =
      WaveLib.Frequency.phasor (-(2 * Real.pi * (k.val : ℝ) / (N : ℝ))) i.val := by
  rw [finEquiv_cast, finEquiv_cast]
  have h : -((i.val : ZMod N) * (k.val : ZMod N)) =
      (-((i.val : ℤ) * (k.val : ℤ)) : ℤ) := by push_cast; rfl
  rw [h, ZMod.stdAddChar_coe, WaveLib.Frequency.phasor]
  congr 1
  push_cast
  ring

/-- Existing unnormalized finite signal transform is exactly Mathlib's DFT. -/
theorem dftBin_eq_native (x : Fin N → ℂ) (k : Fin N) :
    dftBin x k =
      ZMod.dft (fun j => x ((ZMod.finEquiv N).symm j)) (ZMod.finEquiv N k) := by
  rw [dftBin, ZMod.dft_apply]
  refine Fintype.sum_equiv (ZMod.finEquiv N).toEquiv _ _ ?_
  intro i
  change _ = ZMod.stdAddChar (-(ZMod.finEquiv N i * ZMod.finEquiv N k)) •
    x ((ZMod.finEquiv N).symm (ZMod.finEquiv N i))
  rw [RingEquiv.symm_apply_apply, char_neg, smul_eq_mul, mul_comm]

/-- Existing inverse convention is exactly the inverse native equivalence. -/
theorem idftBin_eq_native (X : Fin N → ℂ) (i : Fin N) :
    idftBin X i =
      ZMod.dft.symm (fun j => X ((ZMod.finEquiv N).symm j)) (ZMod.finEquiv N i) := by
  rw [idftBin, ZMod.invDFT_apply, smul_eq_mul, div_eq_mul_inv, mul_comm _ ((N : ℂ)⁻¹)]
  congr 1
  refine Fintype.sum_equiv (ZMod.finEquiv N).toEquiv _ _ ?_
  intro k
  change _ = ZMod.stdAddChar (ZMod.finEquiv N k * ZMod.finEquiv N i) •
    X ((ZMod.finEquiv N).symm (ZMod.finEquiv N k))
  rw [RingEquiv.symm_apply_apply, mul_comm _ (ZMod.finEquiv N i), char_pos, smul_eq_mul,
    mul_comm]

/-- Recover every complex finite signal exactly, with inverse factor 1/N. -/
theorem idftBin_dftBin (x : Fin N → ℂ) (i : Fin N) :
    idftBin (dftBin x) i = x i := by
  rw [idftBin_eq_native]
  have h : (fun k => dftBin x ((ZMod.finEquiv N).symm k)) =
      ZMod.dft (fun j => x ((ZMod.finEquiv N).symm j)) := by
    funext k
    rw [dftBin_eq_native, RingEquiv.apply_symm_apply]
  rw [h, LinearEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]

/-- Recover every finite spectrum exactly, not merely spectra in a subset. -/
theorem dftBin_idftBin (X : Fin N → ℂ) (k : Fin N) :
    dftBin (idftBin X) k = X k := by
  rw [dftBin_eq_native]
  have h : (fun i => idftBin X ((ZMod.finEquiv N).symm i)) =
      ZMod.dft.symm (fun j => X ((ZMod.finEquiv N).symm j)) := by
    funext i
    rw [idftBin_eq_native, RingEquiv.apply_symm_apply]
  rw [h, LinearEquiv.apply_symm_apply, RingEquiv.symm_apply_apply]

/-- Distinct finite sample arrays cannot have the same complete spectrum. -/
theorem dftBin_injective : Function.Injective (dftBin : (Fin N → ℂ) → Fin N → ℂ) := by
  intro x y h
  funext i
  rw [← idftBin_dftBin x i, h, idftBin_dftBin]

/-- With the wrong (forward) sign in the inverse, the result is a reversed signal. -/
theorem normalized_dftBin_dftBin (x : Fin N → ℂ) (k : Fin N) :
    (N : ℂ)⁻¹ * dftBin (dftBin x) k =
      x ((ZMod.finEquiv N).symm (-ZMod.finEquiv N k)) := by
  rw [dftBin_eq_native]
  have h : (fun j => dftBin x ((ZMod.finEquiv N).symm j)) =
      ZMod.dft (fun j => x ((ZMod.finEquiv N).symm j)) := by
    funext j
    rw [dftBin_eq_native, RingEquiv.apply_symm_apply]
  rw [h, ZMod.dft_dft]
  simp only [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (NeZero.ne (N : ℂ)), one_mul]

private theorem conjugate_char (t : ZMod N) :
    (starRingEnd ℂ) (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj]

private theorem dft_conjugate (x : ZMod N → ℂ) :
    (fun k => (starRingEnd ℂ) (ZMod.dft x k)) =
      fun k => ZMod.dft (fun j => (starRingEnd ℂ) (x j)) (-k) := by
  funext k
  simp only [ZMod.dft_apply, smul_eq_mul, map_sum, map_mul, conjugate_char, mul_neg, neg_neg]

private theorem dft_bilinear (x y : ZMod N → ℂ) :
    (∑ k, ZMod.dft x k * y k) = ∑ j, x j * ZMod.dft y j := by
  simp only [ZMod.dft_apply, smul_eq_mul, sum_mul, mul_sum]
  rw [sum_comm]
  congr 1 with j
  congr 1 with k
  rw [mul_comm j k]
  ring

private theorem native_parseval (x : ZMod N → ℂ) :
    (∑ k, ‖ZMod.dft x k‖ ^ 2) = (N : ℝ) * ∑ j, ‖x j‖ ^ 2 := by
  have h := dft_bilinear x (fun k => (starRingEnd ℂ) (ZMod.dft x k))
  rw [dft_conjugate, ZMod.dft_comp_neg, ZMod.dft_dft] at h
  simp only [neg_neg, smul_eq_mul] at h
  have h' : (∑ k, ZMod.dft x k * (starRingEnd ℂ) (ZMod.dft x k)) =
      (N : ℂ) * ∑ j, x j * (starRingEnd ℂ) (x j) := by
    rw [mul_sum]
    calc
      _ = ∑ j, x j * ((N : ℂ) * (starRingEnd ℂ) (x j)) := by
        simpa only [dft_conjugate] using h
      _ = _ := by
        congr 1 with j
        ring
  apply Complex.ofReal_injective
  push_cast
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h'
  push_cast at h'
  exact h'

/-- Parseval with the exact normalization of the existing spectral-bin convention. -/
theorem dftBin_energy (x : Fin N → ℂ) :
    (∑ k, binEnergy (dftBin x k)) = (N : ℝ) * ∑ j, binEnergy (x j) := by
  let e := ZMod.finEquiv N
  have hl : (∑ k, binEnergy (dftBin x k)) =
      ∑ k : ZMod N, ‖ZMod.dft (fun j => x (e.symm j)) k‖ ^ 2 := by
    refine Fintype.sum_equiv e.toEquiv _ _ ?_
    intro k
    simp only [binEnergy, dftBin_eq_native]
    rfl
  have hr : (∑ j, binEnergy (x j)) = ∑ j : ZMod N, ‖x (e.symm j)‖ ^ 2 := by
    refine Fintype.sum_equiv e.toEquiv _ _ ?_
    intro j
    simp [binEnergy, e]
  rw [hl, hr, native_parseval]

/-- The round-trip identity consumes the original definitions at size one. -/
theorem roundtrip_one (x : Fin 1 → ℂ) (i : Fin 1) :
    idftBin (dftBin x) i = x i := idftBin_dftBin x i

/-- At size two. -/
theorem roundtrip_two (x : Fin 2 → ℂ) (i : Fin 2) :
    idftBin (dftBin x) i = x i := idftBin_dftBin x i

/-- At size three, the wrong sign is distinguishable. -/
theorem roundtrip_three (x : Fin 3 → ℂ) (i : Fin 3) :
    idftBin (dftBin x) i = x i := idftBin_dftBin x i

/-- The forward sign cannot replace the inverse sign at size three. -/
theorem wrong_sign_counterexample :
    (3 : ℂ)⁻¹ * dftBin (dftBin (fun j : Fin 3 => (j.val : ℂ))) (1 : Fin 3) ≠ 1 := by
  have h := normalized_dftBin_dftBin (N := 3) (fun j : Fin 3 => (j.val : ℂ))
    (1 : Fin 3)
  change (3 : ℂ)⁻¹ * dftBin (dftBin (fun j : Fin 3 => (j.val : ℂ))) (1 : Fin 3) =
    (2 : ℂ) at h
  rw [h]
  norm_num

/-- Unnormalized spectral energy cannot equal sample energy for all signals. -/
theorem missing_normalization_counterexample :
    (∑ k : Fin 2, binEnergy (dftBin (fun _ : Fin 2 => (1 : ℂ)) k)) ≠
      ∑ _j : Fin 2, binEnergy (1 : ℂ) := by
  have h := dftBin_energy (N := 2) (fun _ : Fin 2 => (1 : ℂ))
  rw [h]
  norm_num [binEnergy, Fin.sum_univ_two]

example : idftBin (dftBin (![2] : Fin 1 → ℂ)) 0 = 2 := by
  rw [idftBin_dftBin]
  rfl

example : idftBin (dftBin (![2, -1] : Fin 2 → ℂ)) 1 = -1 := by
  rw [idftBin_dftBin]
  rfl

example : idftBin (dftBin (![2, -1, 3] : Fin 3 → ℂ)) 2 = 3 := by
  rw [idftBin_dftBin]
  rfl

end WaveLib.Spectrum
