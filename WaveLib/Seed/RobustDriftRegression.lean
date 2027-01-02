-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.Seed.RobustDrift
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open WaveLib.Metrics.Drift WaveLib.Metrics.Drift.Panel

namespace RobustDriftTests

noncomputable section

-- Three equally spaced samples with the middle one unit below the chord.
private def dip (e : ℝ) (he : 0 ≤ e) : Channel 3 where
  t i := (i.val : ℝ) / 2
  x i := if i.val = 1 then -1 else 0
  l := 0
  m := 1
  r := 2
  ε := e
  noise := he
  left := by norm_num
  right := by norm_num
  interior := by norm_num
  positive := by norm_num [gap]
  peak := by intro i; fin_cases i <;> norm_num [gap]

private def bank (i : Fin 4) : Channel 3 :=
  if i.val < 2 then dip 1 zero_le_one
  else if i.val = 2 then dip 2 (by norm_num)
  else dip 100 (by norm_num)

-- The four individual radii are 2, 2, 4 and 200. At one replacement,
-- the third reading matters and the fourth does not change the optimum.
example (R : ℝ) :
    (∃ d, Handles bank (masks 4 1) R d) ↔ 4 ≤ R := by
  rw [robust_iff]
  constructor
  · intro h
    by_contra! hR
    have hs : qualified bank R ⊆ ({0, 1} : Finset (Fin 4)) := by
      intro i hi
      have hh : radius (bank i) ≤ R := (Finset.mem_filter.mp hi).2
      fin_cases i
      · simp
      · simp
      · norm_num [radius, bank, dip, gap] at hh
        linarith
      · norm_num [radius, bank, dip, gap] at hh
        linarith
    have hc := Finset.card_le_card hs
    rw [show ({0, 1} : Finset (Fin 4)).card = 2 by decide] at hc
    omega
  · intro hR
    have hs : ({0, 1, 2} : Finset (Fin 4)) ⊆ qualified bank R := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;>
        norm_num [qualified, radius, bank, dip, gap] <;> linarith
    exact lt_of_lt_of_le (by decide) (Finset.card_le_card hs)

-- Removing the strict majority condition destroys every finite guarantee,
-- even for two noiseless traces.
example (R : ℝ) :
    ¬ ∃ d, Handles (fun _ : Fin 2 => dip 0 le_rfl) (masks 2 1) R d := by
  rw [identical_iff]
  norm_num

example :
    ∃ d, Handles (fun _ : Fin 3 => dip 0 le_rfl) (masks 3 1) 0 d := by
  rw [identical_iff]
  norm_num [radius, dip, gap]

end

end RobustDriftTests

#print axioms WaveLib.Metrics.Drift.Panel.Channel
#print axioms WaveLib.Metrics.Drift.Panel.radius
#print axioms WaveLib.Metrics.Drift.Panel.qualified_iff
#print axioms WaveLib.Metrics.Drift.Panel.qualified
#print axioms WaveLib.Metrics.Drift.Panel.Handles
#print axioms WaveLib.Metrics.Drift.Panel.Survives
#print axioms WaveLib.Metrics.Drift.Panel.high
#print axioms WaveLib.Metrics.Drift.Panel.trim
#print axioms WaveLib.Metrics.Drift.Panel.trim_handles
#print axioms WaveLib.Metrics.Drift.Panel.common_trace
#print axioms WaveLib.Metrics.Drift.Panel.necessary
#print axioms WaveLib.Metrics.Drift.Panel.handles_iff
#print axioms WaveLib.Metrics.Drift.Panel.masks
#print axioms WaveLib.Metrics.Drift.Panel.survives_masks_iff
#print axioms WaveLib.Metrics.Drift.Panel.robust_iff
#print axioms WaveLib.Metrics.Drift.Panel.identical_iff
