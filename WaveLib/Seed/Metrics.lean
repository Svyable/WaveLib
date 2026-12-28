/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: 0BSD
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Norms, energy & error

Exact mathematical signal models. Amplitude variables are real unless the
declaration specifies complex samples, integer codes, or a proposition.
Physical domains are documented; totalized field division does not certify
out-of-domain inputs. These definitions are not hardware guarantees.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace WaveLib.Metrics

/-- Finite sum of absolute amplitudes. -/
def sampleL1 {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  ∑ i, |x i|

/-- Discrete squared-amplitude sum; physical energy needs time and impedance scaling. -/
def sampleEnergy {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  ∑ i, x i ^ 2

/-- Average squared amplitude for N>0; empty signal convention zero. -/
def meanSquare {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  sampleEnergy x / (N : ℝ)

/-- Root-mean-square amplitude; empty signal zero. -/
def rmsAmplitude {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  Real.sqrt (meanSquare x)

/-- An integer-ceiling upper bound on peak amplitude, conservative rather than exact; empty signal zero. -/
def ceilingPeak {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (((Finset.univ : Finset (Fin N)).sup (fun i => ⌈|x i|⌉₊) : ℕ) : ℝ)

/-- Arithmetic mean amplitude; N=0 convention zero. -/
def signedMean {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (∑ i, x i) / (N : ℝ)

/-- Sum of squares of deviations from mean amplitude. -/
def centeredEnergy {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  ∑ i, (x i - signedMean x) ^ 2

/-- Mean squared amplitude difference. -/
def meanSquaredError {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  meanSquare (fun i => x i - y i)

/-- Pointwise finite peak envelope; signed bound allowed (nonnegative needed if nonempty). -/
def peakWithin {N : ℕ} (x : Fin N → ℝ) (bound : ℝ) : Prop :=
  ∀ i, |x i| ≤ bound

/-- Unnormalized real inner product of sample vectors. -/
def crossInner {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  ∑ i, x i * y i

end WaveLib.Metrics
