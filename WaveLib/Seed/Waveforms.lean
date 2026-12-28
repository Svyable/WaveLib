/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: 0BSD
Authors: Sven Hardy Benson
-/
module

public import WaveLib.Seed.Sampling
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Original mathematical waveforms

Exact mathematical signal models. Amplitude variables are real unless the
declaration specifies complex samples, integer codes, or a proposition.
Physical domains are documented; totalized field division does not certify
out-of-domain inputs. These definitions are not hardware guarantees.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace WaveLib.Waveforms

/-- Dimensionless Kronecker impulse at sample index; abstract mathematical signal. -/
def unitImpulse (index n : ℕ) : ℝ :=
  if n = index then 1 else 0

/-- Dimensionless delayed unit step. -/
def unitStep (start n : ℕ) : ℝ :=
  if start ≤ n then 1 else 0

/-- Half-open rectangular pulse of width samples. -/
def rectPulse (start width n : ℕ) : ℝ :=
  if start ≤ n ∧ n < start + width then 1 else 0

/-- Affine ramp in amplitude units; slope per sample. -/
def sampleRamp (slope offset : ℝ) (n : ℕ) : ℝ :=
  offset + slope * (n : ℝ)

/-- Original two-sample alternating test sequence. -/
def alternatingSignal (amplitude : ℝ) (n : ℕ) : ℝ :=
  if n % 2 = 0 then amplitude else -amplitude

/-- Single analytic sinusoid; frequency in cycles/sample and phase in radians; not a song. -/
def sineSample (amplitude cyclesPerSample phase : ℝ) (n : ℕ) : ℝ :=
  amplitude * Real.sin (2 * Real.pi * cyclesPerSample * (n : ℝ) + phase)

/-- Single analytic cosine; exact real mathematical test signal. -/
def cosineSample (amplitude cyclesPerSample phase : ℝ) (n : ℕ) : ℝ :=
  amplitude * Real.cos (2 * Real.pi * cyclesPerSample * (n : ℝ) + phase)

/-- Geometric decay envelope for |ratio|≤1; amplitude in sample units. -/
def exponentialDecay (amplitude ratio : ℝ) (n : ℕ) : ℝ :=
  amplitude * ratio ^ n

/-- Index in repeated sample cycle; intended period>0. -/
def periodicIndex (period n : ℕ) : ℕ :=
  n % period

/-- Dimensionless symmetric tent pulse, intended positive half-width. -/
def trianglePulse (center halfWidth : ℕ) (n : ℕ) : ℝ :=
  max 0 (1 - |(n : ℝ) - (center : ℝ)| / (halfWidth : ℝ))

end WaveLib.Waveforms
