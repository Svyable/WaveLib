-- SPDX-License-Identifier: 0BSD
module

import WaveLib.Seed.CosetProbes
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open WaveLib.Experiment WaveLib.Experiment.CosetProbes

private abbrev G := ZMod 2 × ZMod 2
private def H : AddSubgroup G where
  carrier := {v | v.2 = 0}
  zero_mem' := rfl
  add_mem' := by
    intro a b ha hb
    change a.2 = 0 at ha
    change b.2 = 0 at hb
    change a.2 + b.2 = 0
    rw [ha, hb, add_zero]
  neg_mem' := by
    intro a ha
    change a.2 = 0 at ha
    change -a.2 = 0
    rw [ha, neg_zero]

private def label : G → ZMod 2 := Prod.snd
private def u : G := (1, 0)
private def A : G → ZMod 2 := Prod.snd

private theorem two (x : G) : x + x = 0 := by
  rcases x with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> decide

private theorem labels : LabelsCosets H label := by
  rintro ⟨a, b⟩ ⟨c, d⟩
  change b = d ↔ b + d = 0
  have hb : b + b = 0 := congrArg Prod.snd (two (0, b))
  constructor
  · intro he
    subst d
    exact hb
  · intro he
    exact add_left_cancel (hb.trans he.symm)

private theorem unchanged (v : G) : A (v + u) ≠ A v → v ∈ H := by
  intro h
  exfalso
  apply h
  change v.2 + 0 = v.2
  exact add_zero _

-- One point cannot pierce both cosets; the full color matrix cannot rescue it.
example : ¬ RefinesOn (FiberConstant label)
    (fun f => (colors A u f, observe (fun mask g => mask g) ({(0, 0)} : Finset G) f)) id := by
  intro he
  have hh := (coset_refines_iff A u H label two labels unchanged _).mp he
  obtain ⟨y, hy, hmem⟩ := hh (0, 1)
  have hy' : y = (0, 0) := Finset.mem_singleton.mp hy
  subst y
  change (0 : ZMod 2) + 1 = 0 at hmem
  exact (by decide : ¬ (0 : ZMod 2) + 1 = 0) hmem

-- One calibrated point on each block suffices, and two is optimal.
example : HitsFibers label ({(0, 0), (0, 1)} : Finset G) := by
  rintro ⟨a, b⟩
  refine ⟨(0, b), ?_, rfl⟩
  fin_cases b
  · exact Finset.mem_insert.mpr (Or.inl rfl)
  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))

example (s : Finset G) (hs : HitsFibers label s) : 2 ≤ s.card := by
  have hsurj : Function.Surjective label := fun q => ⟨(0, q), rfl⟩
  have h := probe_count_lower label hsurj s hs
  simpa using h

example : ∃ s : Finset G, HitsFibers label s ∧ s.card = 2 := by
  have hsurj : Function.Surjective label := fun q => ⟨(0, q), rfl⟩
  simpa using probe_count_attained label hsurj

#print axioms WaveLib.Experiment.CosetProbes.FiberConstant
#print axioms WaveLib.Experiment.CosetProbes.HitsFibers
#print axioms WaveLib.Experiment.CosetProbes.fiber_refines_iff
#print axioms WaveLib.Experiment.CosetProbes.fiber_decoder_iff
#print axioms WaveLib.Experiment.CosetProbes.probe_count_lower
#print axioms WaveLib.Experiment.CosetProbes.probe_count_attained
#print axioms WaveLib.Experiment.CosetProbes.move
#print axioms WaveLib.Experiment.CosetProbes.colors
#print axioms WaveLib.Experiment.CosetProbes.LabelsCosets
#print axioms WaveLib.Experiment.CosetProbes.colors_invariant
#print axioms WaveLib.Experiment.CosetProbes.coset_refines_iff
#print axioms WaveLib.Experiment.CosetProbes.move_involutive
