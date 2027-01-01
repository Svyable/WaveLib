-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.Sampling.PeriodMinimax
public import EnergyLib.Storage.DailyRefill
import Mathlib.Tactic.Linarith

/-!
# Inferring the feasibility of perpetual storage from a noisy prefix

The supply model and its exact two-day test come from EnergyLib.
Demand and available refill share an unknown period. Only the noisy net
increments are observed. The decision concerns existence at some finite
capacity. Sizing a particular store still requires the drawdown.
-/

@[expose] public noncomputable section
namespace WaveLib.Period
open EnergyLib.Storage Finset

private theorem periodic_sum {x : ℕ → ℝ} {p : ℕ} (h : ∀ i, x (i+p) = x i) (j : ℕ) :
    (∑ i ∈ range p, x (j+i)) = cumEnergy x p := by
  induction j with
  | zero => simp [cumEnergy]
  | succ j ih =>
    have hw := sum_range_succ (fun i => x (j+i)) p
    rw [sum_range_succ', ih, h j, Nat.add_zero] at hw
    simpa only [Nat.succ_add, Nat.add_succ] using add_right_cancel hw

/-- A nonnegative lower estimate certifies feasibility at some capacity.
A strictly negative upper estimate rules it out at every finite capacity. -/
theorem classify_storage {k N day : ℕ} {ε reserve : ℝ} {demand refill z : ℕ → ℝ}
    (hp : day ∈ periods k) (hN : 2*k+2 ≤ N)
    (hd : ∀ i, demand (i+day) = demand i) (hr : ∀ i, refill (i+day) = refill i)
    (hd0 : ∀ i, 0 ≤ demand i) (hr0 : ∀ i, 0 ≤ refill i)
    (hz : ∀ i, i < N → |z i - surplus demand refill i| ≤ ε) :
    let estimate := finiteRecover k (fun i : Fin N => z i.val)
    let feasible := ∃ capacity initial added state, ∀ n,
      Supplies n reserve capacity initial demand refill added state
    (ε ≤ estimate → feasible) ∧ (estimate + ε < 0 → ¬ feasible) := by
  dsimp only
  let net := surplus demand refill
  have hday : 0 < day := (mem_Icc.mp hp).1
  have hpos : (0 : ℝ) < day := by exact_mod_cast hday
  have hper : ∀ i, net (i+day) = net i := by
    intro i
    simp only [net, surplus, hd, hr]
  let a := cumEnergy net day / day
  have ha : (day : ℝ) * a = cumEnergy net day := by
    unfold a
    rw [mul_comm, div_mul_cancel₀ _ hpos.ne']
  have hfit : Fits z N day a ε := by
    refine ⟨net, hz, fun j _ => ?_⟩
    rw [periodic_sum hper, ha]
  have err := abs_le.mp (finiteRecover_guarantees ε hN z day a hp hfit)
  constructor
  · intro h
    have hnonneg : 0 ≤ a := by linarith [err.2]
    refine ⟨reserve + maxDrawdown net (2 * day),
      (supplies_forever_iff hday hd hr hd0 hr0).mpr ⟨?_, le_rfl⟩⟩
    exact (mul_nonneg hpos.le hnonneg).trans ha.le
  · rintro h ⟨cap, hcap⟩
    have hbal := ((supplies_forever_iff hday hd hr hd0 hr0).mp hcap).1
    have hneg : a < 0 := by linarith [err.1]
    have hn := mul_neg_of_pos_of_neg hpos hneg
    rw [ha] at hn
    exact hn.not_ge hbal

end WaveLib.Period
