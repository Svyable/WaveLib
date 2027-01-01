import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.Basic
namespace KT
def pass (w u : ℕ) (l : List ℕ) : List ℕ := List.zipWith (fun x y ↦ w * x + u * y) l l.tail
def evalBlock (w u m : ℕ) (f : ℕ → ℕ) : ℕ :=
  ((pass w u)^[m] ((List.range (m + 1)).map f)).headD 0
def feasible (s d o m : ℕ) : Bool := decide (o * d ≤ s ∧ s ≤ (o + m) * d)
def worstTwo (f : ℕ → ℕ → ℕ) (n₁ n₂ s₁ s₂ d V D : ℕ) : Bool :=
  (List.range (n₂ + 1)).all fun o₂ ↦ (List.range (n₂ - o₂ + 1)).all fun m₂ ↦
    !feasible s₂ d o₂ m₂ ||
      ([(List.range (n₁ + 1)).map fun k ↦
        evalBlock ((o₂ + m₂) * d - s₂) (s₂ - o₂ * d) m₂ fun j ↦ f k (o₂ + j)].all fun L ↦
      (List.range (n₁ + 1)).all fun o₁ ↦ (List.range (n₁ - o₁ + 1)).all fun m₁ ↦
        !feasible s₁ d o₁ m₁ ||
          decide (evalBlock ((o₁ + m₁) * d - s₁) (s₁ - o₁ * d) m₁ (fun j ↦ L.getD (o₁ + j) 0) * D
            ≤ V * ((m₁ * d) ^ m₁ * (m₂ * d) ^ m₂)))
def rej (r₁ r k₁ k₂ : ℕ) : ℕ := if r₁ < k₁ ∧ r < k₁ + k₂ then 1 else 0
set_option maxRecDepth 100000
#eval worstTwo (rej 1 5) 10 19 10 19 10 1 20
#eval worstTwo (rej 3 12) 13 30 13 30 5 1 20
theorem a : evalBlock 9 1 10 (fun j ↦ rej 1 5 j 4) ≤ 10 ^ 10 := by decide +kernel
set_option maxHeartbeats 0 in
theorem b : worstTwo (rej 1 5) 10 19 10 19 10 1 20 = true := by decide +kernel
end KT
