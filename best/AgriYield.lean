/-
Copyright (c) 2026 Sven Hardy Benson.
SPDX-License-Identifier: 0BSD
See LIBLICENSE.md for the project covenant.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic

/-!
# Yield response and output

Simplified crop yield-response primitives. Biological calibration, interactions, causal identification and empirical validation are outside the definition layer.

The definitions are deliberately explicit about quantities and supplied parameters.
A division by zero is totalized by Lean; economically meaningful ratio results need
positive denominators. No empirical calibration or clinical recommendation is asserted.
-/

@[expose] public section

namespace AgriLib.Yield

open scoped BigOperators


/-- Leontief-style output cap determined by potential and two separately supplied supported
    yields. -/
noncomputable def limitingFactorYield (potential waterSupported nutrientSupported : ℝ) : ℝ :=
  min potential (min waterSupported nutrientSupported)

/-- Illustrative Michaelis–Menten-style response to nonnegative fertilizer and positive
    half-saturation; not an empirical law. -/
noncomputable def saturatingFertilizerYield (potential fertilizer halfSaturation : ℝ) : ℝ :=
  potential * fertilizer / (halfSaturation + fertilizer)

/-- Output gain caused by a supplied change in yield-per-area over a fixed harvested area. -/
noncomputable def incrementalYieldGain (before after harvestedArea : ℝ) : ℝ :=
  (after - before) * harvestedArea

/-- Economic harvested mass fraction of above-ground biomass, denominator positive. -/
noncomputable def harvestIndex (economicYield aboveGroundBiomass : ℝ) : ℝ :=
  economicYield / aboveGroundBiomass

/-- Marketable mass from area, gross yield per area, grading fraction and post-harvest loss. -/
noncomputable def marketableOutput (grossYield area gradeFraction lossFraction : ℝ) : ℝ :=
  grossYield * area * gradeFraction * (1 - lossFraction)

/-- Nonnegative difference between supplied attainable and actual yield levels. -/
noncomputable def yieldGap (attainable actual : ℝ) : ℝ :=
  max 0 (attainable - actual)

/-- Yield per area determined by plant density, conditional survival and mass per surviving
    plant. -/
noncomputable def standYield (plantDensity survival individualYield : ℝ) : ℝ :=
  plantDensity * survival * individualYield

/-- Average incremental yield response per positive added input unit, not an infinitesimal
    derivative. -/
noncomputable def yieldResponseRatio (deltaYield deltaInput : ℝ) : ℝ :=
  deltaYield / deltaInput

/-- Marketable output per positive labor hour. -/
noncomputable def laborProductivity (marketableMass laborHours : ℝ) : ℝ :=
  marketableMass / laborHours

/-- Area-weighted average yield across crop rotation parcels with positive total area; units must
    be comparable. -/
noncomputable def rotationAverageYield {C : Type*} [Fintype C] (area cropYield : C → ℝ) : ℝ :=
  (∑ c, area c * cropYield c) / (∑ c, area c)

end AgriLib.Yield
