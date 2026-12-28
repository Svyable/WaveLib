/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: 0BSD
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# IIR & recurrence

Exact mathematical signal models. Amplitude variables are real unless the
declaration specifies complex samples, integer codes, or a proposition.
Physical domains are documented; totalized field division does not certify
out-of-domain inputs. These definitions are not hardware guarantees.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace WaveLib.Recurrence

/-- Real scalar first-order recurrence, with input x n advancing the state. -/
def realOnePole (a : ℝ) (x : ℕ → ℝ) (initial : ℝ) : ℕ → ℝ :=
  fun n => Nat.rec initial (fun k y => a * y + x k) n

/-- Steady gain for constant input, meaningful for a≠1 and convergent when |a|<1. -/
def onePoleDCGain (a : ℝ) : ℝ :=
  1 / (1 - a)

/-- Homogeneous perturbation propagation after n recurrence steps. -/
def onePoleTail (a : ℝ) (n : ℕ) : ℝ :=
  a ^ n

/-- BIBO envelope for |a|<1 and bound≥0. -/
def onePoleEnvelope (a bound : ℝ) : ℝ :=
  bound / (1 - |a|)

/-- Two-component linear state update with scalar additive input into first component. -/
def twoStateStep (a b c d : ℝ) (state : ℝ × ℝ) (input : ℝ) : ℝ × ℝ :=
  (a * state.1 + b * state.2 + input, c * state.1 + d * state.2)

/-- Paired state of second-order recurrence: current and preceding outputs. -/
def secondOrder (a b : ℝ) (x : ℕ → ℝ) (initial : ℝ × ℝ) (n : ℕ) : ℝ × ℝ :=
  Nat.rec initial (fun k state => twoStateStep a b 1 0 state (x k)) n

/-- Equation residual of candidate sequence in amplitude units. -/
def feedbackResidual (a : ℝ) (x y : ℕ → ℝ) (n : ℕ) : ℝ :=
  y (n + 1) - a * y n - x n

/-- Remaining normalized full-scale headroom given peak bound. -/
def clippingMargin (bound gain : ℝ) : ℝ :=
  1 - |gain| * bound

/-- Absolute per-sample amplitude change. -/
def slewBound (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  |x (n + 1) - x n|

/-- Squared-amplitude energy reduction of a homogeneous recurrence step. -/
def recurrenceEnergyLeak (a y : ℝ) : ℝ :=
  y ^ 2 - (a * y) ^ 2

end WaveLib.Recurrence
