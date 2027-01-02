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
# Water and irrigation

Water volumes, lengths, energy and tariffs. These are physical/accounting primitives; pump constants, efficiency and field losses are externally calibrated.

The definitions are deliberately explicit about quantities and supplied parameters.
A division by zero is totalized by Lean; economically meaningful ratio results need
positive denominators. No empirical calibration or clinical recommendation is asserted.
-/

@[expose] public section

namespace AgriLib.WaterIrrigation

open scoped BigOperators


/-- Crop water demand not met by effective rainfall. -/
noncomputable def netIrrigationDemand (cropDemand effectiveRain : ℝ) : ℝ :=
  max 0 (cropDemand - effectiveRain)

/-- Diversion volume needed to deliver net demand at positive conveyance/application efficiency.
    -/
noncomputable def grossIrrigationDemand (netDemand efficiency : ℝ) : ℝ :=
  netDemand / efficiency

/-- Reservoir volume accounting for all specified inflows and withdrawals. -/
noncomputable def waterBalance (opening inflow rain release evaporation seepage : ℝ) : ℝ :=
  opening + inflow + rain - release - evaporation - seepage

/-- Idealized pump input energy in joules if SI parameters are used; efficiency must be positive.
    -/
noncomputable def pumpEnergy (density gravity volume head efficiency : ℝ) : ℝ :=
  density * gravity * volume * head / efficiency

/-- Electricity bill including explicit conversion from joules to billing units and fixed
    charges. -/
noncomputable def pumpingCost (energyJ joulesPerBillingUnit energyTariff fixedCost : ℝ) : ℝ :=
  fixedCost + energyJ / joulesPerBillingUnit * energyTariff

/-- Harvest output per unit of consumed water; waterUsed is positive in meaningful comparisons.
    -/
noncomputable def waterUseProductivity (harvest waterUsed : ℝ) : ℝ :=
  harvest / waterUsed

/-- A normalized absolute delivery-error measure relative to target volumes (not a standardized
    field index). -/
noncomputable def uniformityCoefficient {P : Type*} [Fintype P] (actual target : P → ℝ) : ℝ :=
  1 - (∑ p, |actual p - target p|) / (∑ p, target p)

/-- Maximum nonnegative planned release leaving a reserve when reserve survival is possible. -/
noncomputable def safeReservoirRelease (opening inflow reserve loss : ℝ) : ℝ :=
  max 0 (opening + inflow - reserve - loss)

/-- Two-tier volumetric water tariff with fixed charge and capped lower-price quantity. -/
noncomputable def tieredWaterBill (quantity baseLimit lowRate highRate fixedFee : ℝ) : ℝ :=
  fixedFee + lowRate * min quantity baseLimit + highRate * max 0 (quantity - baseLimit)

/-- Total unmet irrigation need across farms without allowing oversupply to offset other farms'
    shortage. -/
noncomputable def allocationDeficit {F : Type*} [Fintype F] (needs allocated : F → ℝ) : ℝ :=
  ∑ f, max 0 (needs f - allocated f)

end AgriLib.WaterIrrigation
