-- SPDX-License-Identifier: 0BSD
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic
public import Mathlib.Data.Finset.Basic

/-!
# Transmission

Lossless and simplified finite network abstractions. No physical AC grid or device safety assessment.
These are definitions, not claims of verified engineering performance. Follow-up theorems are
tracked in the community task catalog.
-/

@[expose] public section

namespace EnergyLib.Foundations.Transmission

open scoped BigOperators
noncomputable section

/-- Symmetric signed real-power transfer bound (kW). -/
def edgeFeasible (flow capacity : ℝ) : Prop :=
  -capacity ≤ flow ∧ flow ≤ capacity

/-- Net outgoing transfer at node (kW). -/
def netInjection (n : ℕ) (flow : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, (flow i j - flow j i)

/-- Lossless nodal balance (kW). -/
def nodeBalance (generation demand netExport : ℝ) : Prop :=
  generation - demand = netExport

/-- Net exported power across directed boundary of region (kW). -/
def cutExport (n : ℕ) (region : Finset (Fin n)) (flow : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i ∈ region, ∑ j ∈ Finset.univ \ region, (flow i j - flow j i)

/-- Directed outgoing regional cut capacity (kW). -/
def cutCapacity (n : ℕ) (region : Finset (Fin n)) (capacity : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i ∈ region, ∑ j ∈ Finset.univ \ region, capacity i j

/-- Linearized lossless active-power proxy in consistent units; not AC power flow. -/
def dcLineFlow (susceptance phaseFrom phaseTo : ℝ) : ℝ :=
  susceptance * (phaseFrom - phaseTo)

/-- Received kW after fractional transport loss. -/
def deliveredTransfer (sent efficiency : ℝ) : ℝ :=
  sent * efficiency

/-- Expanded directed transfer capacity (kW). -/
def corridorExpansion (base added : ℝ) : ℝ :=
  base + added

/-- Per-hour energy congestion rent in currency/h (kW times price/kWh). -/
def congestionRent (flow priceFrom priceTo : ℝ) : ℝ :=
  flow * (priceTo - priceFrom)

/-- Linear transfer toll per hour (currency/h), tariffs nonnegative. -/
def transportCost (n : ℕ) (flow tariff : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, |flow i j| * tariff i j

end
end EnergyLib.Foundations.Transmission
