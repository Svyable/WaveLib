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
# Soil and crop establishment

Soil physical measures, nutrient accounting and establishment. Masses, volumes, depths, areas and nutrient fractions must be expressed in coherent units.

The definitions are deliberately explicit about quantities and supplied parameters.
A division by zero is totalized by Lean; economically meaningful ratio results need
positive denominators. No empirical calibration or clinical recommendation is asserted.
-/

@[expose] public section

namespace AgriLib.SoilCrops

open scoped BigOperators


/-- Dry soil mass divided by sampled core volume (kg/m³ if SI units are used). -/
noncomputable def bulkDensity (dryMass coreVolume : ℝ) : ℝ :=
  dryMass / coreVolume

/-- Pore volume fraction inferred from bulk and particle densities; the model requires positive
    particle density and compatible units. -/
noncomputable def porosity (soilDensity particleDensity : ℝ) : ℝ :=
  1 - soilDensity / particleDensity

/-- Available root-zone water depth, from root depth and volumetric moisture fractions. -/
noncomputable def rootWaterCapacity (depth fieldCapacity wilting : ℝ) : ℝ :=
  depth * max 0 (fieldCapacity - wilting)

/-- Soil organic matter mass for a uniform layer; area×depth×density gives dry mass. -/
noncomputable def organicMatterStock (area depth density fraction : ℝ) : ℝ :=
  area * depth * density * fraction

/-- Total harvested nutrient mass summed over a finite set of distinct nutrient accounting
    categories. -/
noncomputable def nutrientRemoval {N : Type*} [Fintype N] (harvest : ℝ) (content : N → ℝ) : ℝ :=
  ∑ j, harvest * content j

/-- Net nutrient mass in a modeled soil compartment after imports and exports. -/
noncomputable def nutrientBalance (initial added mineralized removed leached : ℝ) : ℝ :=
  initial + added + mineralized - removed - leached

/-- Seed count required to obtain a target stand given positive establishment probability;
    targetStand is plants per area. -/
noncomputable def seedRequirement (area targetStand germination : ℝ) : ℝ :=
  area * targetStand / germination

/-- Expected established plants under multiplicative germination and conditional seedling
    survival fractions. -/
noncomputable def emergedPlants (seedCount germination survival : ℝ) : ℝ :=
  seedCount * germination * survival

/-- Finite growing-degree-day sum with a base-temperature floor; temperatures must share units.
    -/
noncomputable def growingDegreeDays {D : Type*} [Fintype D] (meanTemp : D → ℝ) (baseTemp : ℝ) : ℝ
    :=
  ∑ d, max 0 (meanTemp d - baseTemp)

/-- Unallocated area after simultaneous crop uses; negative slack means oversubscription. -/
noncomputable def landUseSlack {C : Type*} [Fintype C] (availableArea : ℝ) (plantedArea : C → ℝ)
    : ℝ :=
  availableArea - ∑ c, plantedArea c

end AgriLib.SoilCrops
