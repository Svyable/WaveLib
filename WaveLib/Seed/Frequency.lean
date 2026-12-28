/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: 0BSD
Authors: Sven Hardy Benson
-/
module

public import WaveLib.Seed.FIR
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Frequency & phase

Exact mathematical signal models. Amplitude variables are real unless the
declaration specifies complex samples, integer codes, or a proposition.
Physical domains are documented; totalized field division does not certify
out-of-domain inputs. These definitions are not hardware guarantees.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace WaveLib.Frequency

/-- Angular frequency in radians/sample. -/
def angularFrequency (cyclesPerSample : ℝ) : ℝ :=
  2 * Real.pi * cyclesPerSample

/-- Nyquist minimum ideal sample rate for a band edge in Hz; not itself a reconstruction guarantee. -/
def nyquistRate (bandwidthHz : ℝ) : ℝ :=
  2 * bandwidthHz

/-- Analog frequency units (Hz) corresponding to normalized digital frequency at given sample rate. -/
def frequencyHz (sampleRate cyclesPerSample : ℝ) : ℝ :=
  sampleRate * cyclesPerSample

/-- Unwrapped phase in radians at natural sample n. -/
def phaseAdvance (cyclesPerSample phase : ℝ) (n : ℕ) : ℝ :=
  phase + angularFrequency cyclesPerSample * (n : ℝ)

/-- Complex unit-circle sample at angular frequency rad/sample. -/
def phasor (ω : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (Complex.I * (ω : ℂ) * (n : ℂ))

/-- Complex FIR frequency response at angular frequency ω. -/
def firResponse {K : ℕ} (h : Fin K → ℝ) (ω : ℝ) : ℂ :=
  ∑ k, (h k : ℂ) * phasor (-ω) k.val

/-- Frequency-domain denominator of scalar feedback filter. -/
def onePoleDenominator (a ω : ℝ) : ℂ :=
  1 - (a : ℂ) * phasor (-ω) 1

/-- Ideal normalized scalar feedback response; zero denominator uses totalized division, intended |a|<1. -/
def iirResponse (a ω : ℝ) : ℂ :=
  1 / onePoleDenominator a ω

/-- Absolute unwrapped phase mismatch in radians, not a circular metric. -/
def phaseOffsetDistance (p q : ℝ) : ℝ :=
  |p - q|

/-- Decibel level for positive dimensionless power ratio; nonpositive inputs outside physical domain. -/
def powerRatioDb (ratio : ℝ) : ℝ :=
  10 * (Real.log ratio / Real.log 10)

end WaveLib.Frequency
