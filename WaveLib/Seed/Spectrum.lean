/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: 0BSD
Authors: Sven Hardy Benson
-/
module

public import WaveLib.Seed.Frequency
public import WaveLib.Seed.Metrics

/-!
# Windows & spectral representation

Exact mathematical signal models. Amplitude variables are real unless the
declaration specifies complex samples, integer codes, or a proposition.
Physical domains are documented; totalized field division does not certify
out-of-domain inputs. These definitions are not hardware guarantees.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace WaveLib.Spectrum

/-- Dimensionless rectangular window on the finite observation. -/
def rectWindow {N : ℕ} (_i : Fin N) : ℝ :=
  1

/-- Symmetric Hann weight on N≥2 samples; smaller cases use totalized division. -/
def hannWindow {N : ℕ} (i : Fin N) : ℝ :=
  (1 - Real.cos (2 * Real.pi * (i.val : ℝ) / ((N : ℝ) - 1))) / 2

/-- Symmetric Hamming weight on N≥2 samples. -/
def hammingWindow {N : ℕ} (i : Fin N) : ℝ :=
  54 / 100 - (46 / 100) * Real.cos (2 * Real.pi * (i.val : ℝ) / ((N : ℝ) - 1))

/-- Pointwise multiplication by dimensionless window. -/
def applyWindow {N : ℕ} (w x : Fin N → ℝ) (i : Fin N) : ℝ :=
  w i * x i

/-- Average window amplitude gain; N>0 for physical interpretation. -/
def coherentGain {N : ℕ} (w : Fin N → ℝ) : ℝ :=
  (∑ i, w i) / (N : ℝ)

/-- Mean squared window weight, dimensionless. -/
def windowEnergyGain {N : ℕ} (w : Fin N → ℝ) : ℝ :=
  (∑ i, w i ^ 2) / (N : ℝ)

/-- Unnormalized discrete Fourier transform coefficient of a complex finite signal. -/
def dftBin {N : ℕ} (x : Fin N → ℂ) (k : Fin N) : ℂ :=
  ∑ i, x i * WaveLib.Frequency.phasor (-(2 * Real.pi * (k.val : ℝ) / (N : ℝ))) i.val

/-- Inverse DFT normalization; index implies nonempty N. -/
def idftBin {N : ℕ} (X : Fin N → ℂ) (i : Fin N) : ℂ :=
  (∑ k, X k * WaveLib.Frequency.phasor (2 * Real.pi * (k.val : ℝ) / (N : ℝ)) i.val) / (N : ℂ)

/-- Squared modulus of a single complex spectral coefficient. -/
def binEnergy (z : ℂ) : ℝ :=
  ‖z‖ ^ 2

/-- Power-weighted nonnegative bin-index centroid in Hz; meaningful for nonzero spectrum and nonnegative spacing. -/
def spectralCentroid {N : ℕ} (spacingHz : ℝ) (X : Fin N → ℂ) : ℝ :=
  (∑ k, spacingHz * (k.val : ℝ) * binEnergy (X k)) / (∑ k, binEnergy (X k))

end WaveLib.Spectrum
