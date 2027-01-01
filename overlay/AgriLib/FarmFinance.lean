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
# Farm cash flow and finance

Cash amounts use a common currency, rates per period, and time indices are natural-number periods. No claim of lending eligibility, legal terms or real-world price predictions.

The definitions are deliberately explicit about quantities and supplied parameters.
A division by zero is totalized by Lean; economically meaningful ratio results need
positive denominators. No empirical calibration or clinical recommendation is asserted.
-/

@[expose] public section

namespace AgriLib.FarmFinance

open scoped BigOperators


/-- Gross receipts from finite delivered crop quantities and unit sale prices. -/
noncomputable def cropRevenue {C : Type*} [Fintype C] (sold price : C → ℝ) : ℝ :=
  ∑ c, price c * sold c

/-- Operating contribution before fixed expense, accounting for variable unit cost. -/
noncomputable def contributionMargin {C : Type*} [Fintype C] (sold salePrice unitCost : C → ℝ) :
    ℝ :=
  ∑ c, (salePrice c - unitCost c) * sold c

/-- Operating surplus after variable and fixed expenses. -/
noncomputable def farmOperatingSurplus (revenue variableCost fixedCost : ℝ) : ℝ :=
  revenue - variableCost - fixedCost

/-- End-of-period liquid cash with receipts and three expense categories. -/
noncomputable def periodCashAfter (opening receipts operatingExpense capitalExpense debtService :
    ℝ) : ℝ :=
  opening + receipts - operatingExpense - capitalExpense - debtService

/-- Single-period total principal and simple interest at supplied rate. -/
noncomputable def simpleLoanRepayment (principal rate : ℝ) : ℝ :=
  principal * (1 + rate)

/-- Outstanding debt under compounding and no intervening repayments. -/
noncomputable def capitalizedDebt (principal rate : ℝ) (periods : ℕ) : ℝ :=
  principal * (1 + rate)^periods

/-- Cash balance after a finite prefix of operating net flows. -/
noncomputable def cashBalancePrefix (opening : ℝ) (netCash : ℕ → ℝ) (periods : ℕ) : ℝ :=
  opening + ∑ t ∈ Finset.range periods, netCash t

/-- Maximum nonnegative liquidity injection covering every prefix of a finite cash-flow schedule.
    -/
noncomputable def peakBridgeNeed (opening : ℝ) (netCash : ℕ → ℝ) (horizon : ℕ) : ℝ :=
  (Finset.range (horizon + 1)).sup' (by exact ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ
    horizon)⟩) (fun t => max 0 (-cashBalancePrefix opening netCash t))

/-- Finite-horizon present value of net operating profits by period. -/
noncomputable def discountedFarmProfit (netProfit : ℕ → ℝ) (discount : ℝ) (horizon : ℕ) : ℝ :=
  ∑ t ∈ Finset.range horizon, discount ^ t * netProfit t

/-- Cash remaining after scheduled debt service; negative means a shortfall. -/
noncomputable def debtCoverageMargin (operatingCash scheduledDebt : ℝ) : ℝ :=
  operatingCash - scheduledDebt

end AgriLib.FarmFinance
