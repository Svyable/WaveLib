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
# Farm production and scarce inputs

Finite activities and resource requirements; amounts may represent labor, water, energy, land or other resources when measured consistently. Not a substitute for general LP machinery.

The definitions are deliberately explicit about quantities and supplied parameters.
A division by zero is totalized by Lean; economically meaningful ratio results need
positive denominators. No empirical calibration or clinical recommendation is asserted.
-/

@[expose] public section

namespace AgriLib.Production

open scoped BigOperators


/-- Total resource consumption under a finite linear production-activity model. -/
noncomputable def inputRequirement {R C : Type*} [Fintype C] (intensity : R → C → ℝ) (activity :
    C → ℝ) (resource : R) : ℝ :=
  ∑ c, intensity resource c * activity c

/-- Resource capacity left after all production activities. -/
noncomputable def remainingResource {R C : Type*} [Fintype C] (intensity : R → C → ℝ) (activity :
    C → ℝ) (capacity : R → ℝ) (resource : R) : ℝ :=
  capacity resource - inputRequirement intensity activity resource

/-- Feasibility of nonnegative activities under all resource capacity constraints. -/
noncomputable def productionFeasible {R C : Type*} [Fintype C] (intensity : R → C → ℝ) (activity
    : C → ℝ) (capacity : R → ℝ) : Prop :=
  (∀ c, 0 ≤ activity c) ∧ ∀ r, 0 ≤ remainingResource intensity activity capacity r

/-- Production cost with a shared fixed expense and linear variable activity costs. -/
noncomputable def fixedVariableCost {C : Type*} [Fintype C] (fixed : ℝ) (unitCost activity : C →
    ℝ) : ℝ :=
  fixed + ∑ c, unitCost c * activity c

/-- Average total cost per positive physical output. -/
noncomputable def averageProductionCost (fixed variableExpense output : ℝ) : ℝ :=
  (fixed + variableExpense) / output

/-- Finite-change average cost of an output increment; increment must be positive. -/
noncomputable def discreteMarginalCost (cost : ℝ → ℝ) (output increment : ℝ) : ℝ :=
  (cost (output + increment) - cost output) / increment

/-- Total labor hours required by finite task frequencies and duration coefficients. -/
noncomputable def laborRequirement {J : Type*} [Fintype J] (jobs hoursPerJob : J → ℝ) : ℝ :=
  ∑ j, jobs j * hoursPerJob j

/-- Fraction of a positive production capacity used by actual throughput. -/
noncomputable def capacityUtilization (actual maximumCapacity : ℝ) : ℝ :=
  actual / maximumCapacity

/-- Usable processed output from raw input, conversion fraction and recovery fraction. -/
noncomputable def processingOutput (rawInput conversionYield recovery : ℝ) : ℝ :=
  rawInput * conversionYield * recovery

/-- Economic surplus after charging all specified resource usages at supplied prices. -/
noncomputable def netResourceValue {R : Type*} [Fintype R] (grossValue : ℝ) (unitPrice consumed :
    R → ℝ) : ℝ :=
  grossValue - ∑ r, unitPrice r * consumed r

end AgriLib.Production
