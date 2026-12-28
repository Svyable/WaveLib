/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: 0BSD
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Fintype.BigOperators

/-!
# Sampling & finite signals

Exact mathematical signal models. Amplitude variables are real unless the
declaration specifies complex samples, integer codes, or a proposition.
Physical domains are documented; totalized field division does not certify
out-of-domain inputs. These definitions are not hardware guarantees.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace WaveLib.Sampling

/-- Time in seconds of sample n on a uniform clock with period in seconds. -/
def sampleTime (period : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * period

/-- Floor sample index for a time t in seconds and rate in samples/second; signed times allowed. -/
def secondsToIndex (rate t : ℝ) : ℤ :=
  ⌊rate * t⌋

/-- Zero-padded causal delay by d samples; x has real amplitude units. -/
def delay (d : ℕ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  if d ≤ n then x (n - d) else 0

/-- Subsequence indexed by factor and phase; meaningful clock decimation assumes factor>0. -/
def decimate (factor phase : ℕ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  x (factor * n + phase)

/-- Upsampling by zero insertion; intended factor>0, division uses Lean's total convention. -/
def zeroStuff (factor : ℕ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  if factor ∣ n then x (n / factor) else 0

/-- A finite N-sample observation, preserving amplitude units. -/
def finiteSample {N : ℕ} (x : ℕ → ℝ) (i : Fin N) : ℝ :=
  x i.val

/-- Zero-extension beyond a finite observation. -/
def zeroExtend {N : ℕ} (x : Fin N → ℝ) (n : ℕ) : ℝ :=
  if h : n < N then x ⟨n, h⟩ else 0

/-- Forward amplitude increment per sample (not divided by sample period). -/
def difference (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  x (n + 1) - x n

/-- Prefix sum of amplitudes before N; multiply by a period for rectangular integration. -/
def cumulative (x : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, x i

/-- Linear interpolation in the interval after n for dimensionless α ∈ [0,1]. -/
def linearHold (x : ℕ → ℝ) (n : ℕ) (α : ℝ) : ℝ :=
  (1 - α) * x n + α * x (n + 1)

end WaveLib.Sampling
