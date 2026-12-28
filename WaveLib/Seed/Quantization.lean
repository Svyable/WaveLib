/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: 0BSD
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Quantization & finite precision

Exact mathematical signal models. Amplitude variables are real unless the
declaration specifies complex samples, integer codes, or a proposition.
Physical domains are documented; totalized field division does not certify
out-of-domain inputs. These definitions are not hardware guarantees.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace WaveLib.Quantization

/-- Nearest-level integer index for positive amplitude step, ties toward positive infinity. -/
def quantizerIndex (step x : ℝ) : ℤ :=
  ⌊x / step + 1 / 2⌋

/-- Exact nearest uniform amplitude level for positive quantizer step. -/
def quantizedValue (step x : ℝ) : ℝ :=
  (quantizerIndex step x : ℝ) * step

/-- Signed uniform quantization error in amplitude units. -/
def quantizationError (step x : ℝ) : ℝ :=
  quantizedValue step x - x

/-- Symmetric hard clipping to ±limit when limit≥0. -/
def saturatingClip (limit x : ℝ) : ℝ :=
  max (-limit) (min limit x)

/-- Uniform quantization after clipping; quantizer may exceed clip limit if limit not grid aligned. -/
def clippedQuantizer (step limit x : ℝ) : ℝ :=
  quantizedValue step (saturatingClip limit x)

/-- Number of ideal unsigned codes available at given bit depth. -/
def uniformLevels (bits : ℕ) : ℕ :=
  2 ^ bits

/-- Spacing for equally spaced levels including both endpoints; bits>0, range≥0. -/
def unsignedStep (rangeAmplitude : ℝ) (bits : ℕ) : ℝ :=
  rangeAmplitude / ((uniformLevels bits : ℝ) - 1)

/-- Absolute amplitude discarded by clipping. -/
def saturationLoss (limit x : ℝ) : ℝ :=
  |x - saturatingClip limit x|

/-- Worst-case squared-amplitude budget for N rounded samples; not stochastic quantization noise law. -/
def quantizerNoiseEnergyBound (step : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) * (step / 2)^2

/-- Exact signed fixed-point code conversion; no overflow modeled. -/
def mantissaGrid (fractionBits : ℕ) (code : ℤ) : ℝ :=
  (code : ℝ) / (2 : ℝ)^fractionBits

end WaveLib.Quantization
