/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: 0BSD
Authors: Sven Hardy Benson
-/
module

public import WaveLib.Seed.Sampling

/-!
# Channel, noise & link bounds

Exact mathematical signal models. Amplitude variables are real unless the
declaration specifies complex samples, integer codes, or a proposition.
Physical domains are documented; totalized field division does not certify
out-of-domain inputs. These definitions are not hardware guarantees.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace WaveLib.Channels

/-- Scalar additive-noise channel, gain dimensionless; signal/noise share amplitude units. -/
def additiveChannel (gain : ℝ) (x noise : ℕ → ℝ) (n : ℕ) : ℝ :=
  gain * x n + noise n

/-- Inferred noise sample of a linear additive channel. -/
def channelResidual (gain : ℝ) (x y : ℕ → ℝ) (n : ℕ) : ℝ :=
  y n - gain * x n

/-- Worst-case additive-channel output amplitude budget. -/
def noiseBudget (gain inputBound noiseBound : ℝ) : ℝ :=
  |gain| * inputBound + noiseBound

/-- Dimensionless signal-to-noise power ratio; requires noisePower>0 for physical interpretation. -/
def signalPowerRatio (signalPower noisePower : ℝ) : ℝ :=
  signalPower / noisePower

/-- Received-level margin in decibels; all quantities on compatible dB reference. -/
def linkMarginDb (transmitDb gainDb lossDb sensitivityDb : ℝ) : ℝ :=
  transmitDb + gainDb - lossDb - sensitivityDb

/-- Finite echo paths with arbitrary natural delays and real gains. -/
def multipathChannel {K : ℕ} (gains : Fin K → ℝ) (lags : Fin K → ℕ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i, gains i * WaveLib.Sampling.delay (lags i) x n

/-- Absolute product of scalar cascade gains. -/
def worstGainProduct {K : ℕ} (gains : Fin K → ℝ) : ℝ :=
  ∏ i, |gains i|

/-- Ideal flat noise power-density times bandwidth; units power/Hz × Hz. -/
def whiteNoiseTarget (density bandwidth : ℝ) : ℝ :=
  density * bandwidth

/-- Dimensionless relative amplitude error, meaningful for nonzero reference. -/
def relativeAmplitudeError (actual reference : ℝ) : ℝ :=
  |actual - reference| / |reference|

/-- Scalar threshold success predicate; not empirical probability. -/
def channelReliability (required actual : ℝ) : Prop :=
  actual ≥ required

end WaveLib.Channels
