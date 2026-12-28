/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: 0BSD
Authors: Sven Hardy Benson
-/
module

public import WaveLib.Seed.Sampling
public import WaveLib.Seed.Metrics

/-!
# FIR & causal convolution

Exact mathematical signal models. Amplitude variables are real unless the
declaration specifies complex samples, integer codes, or a proposition.
Physical domains are documented; totalized field division does not certify
out-of-domain inputs. These definitions are not hardware guarantees.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace WaveLib.FIR

/-- Causal FIR output as weighted sum of delayed inputs; taps dimensionless if output and input units coincide. -/
def tapOutput {K : ℕ} (h : Fin K → ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i, h i * WaveLib.Sampling.delay i.val x n

/-- DC gain is the sum of FIR taps. -/
def tapDCGain {K : ℕ} (h : Fin K → ℝ) : ℝ :=
  ∑ i, h i

/-- Absolute FIR tap budget, dimensionless gain bound. -/
def tapBudget {K : ℕ} (h : Fin K → ℝ) : ℝ :=
  ∑ i, |h i|

/-- Exact causal finite-prefix convolution of two real sequences. -/
def prefixConvolution (h x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), h k * x (n - k)

/-- Trailing moving average with zero-padding; width zero follows field division convention. -/
def movingAverage (width : ℕ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range width, WaveLib.Sampling.delay k x n) / (width : ℝ)

/-- Trailing running sum with zero-padding. -/
def movingSum (width : ℕ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range width, WaveLib.Sampling.delay k x n

/-- Comb difference filter with causal zero-padding. -/
def twoTapDifference (lag : ℕ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  x n - WaveLib.Sampling.delay lag x n

/-- Direct plus one delayed signal path; gains dimensionless. -/
def echoMix (direct echo : ℝ) (lag : ℕ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  direct * x n + echo * WaveLib.Sampling.delay lag x n

/-- Convex mixing of two equal-unit sequences when weight∈[0,1]. -/
def linearCrossfade (weight : ℝ) (x y : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 - weight) * x n + weight * y n

/-- Nonnegative-lag autocorrelation of finite FIR taps. -/
def firAutocorrelation {K : ℕ} (h : Fin K → ℝ) (lag : ℕ) : ℝ :=
  ∑ i, h i * WaveLib.Sampling.zeroExtend h (i.val + lag)

end WaveLib.FIR
