-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Foundations.Transmission
public import WaveLib.Recovery.WeightedSum

/-!
# How many meters a line flow can use

Meters on lines and at buses each read within a known error, and the flow on some line, or any
other linear quantity, is wanted. In the linearized lossless proxy `dcLineFlow` every such quantity
is a linear function of the bus angles that does not change when all angles shift together.

* `exists_few_meters`: with `n` buses, some weighted sum of at most `n - 1` meters plus a constant
  has the same guarantee as the best use of all meters, by whatever procedure. This holds for every
  convex set of states, such as the states that respect all line limits. The meters may have
  different error bounds.
* `exists_few_line_and_bus_meters`: the same for meters on lines and at buses.
* `no_bound_without_meter`: `n - 1` is the best possible number. On a chain of lines with a meter on
  each, a procedure that ignores one meter has no finite error for the transfer angle between the
  ends, however good the other meters are.

So if the error bounds can be trusted, more meters than that never improve the guarantee for one
quantity, beyond the choice of which to use. They do help against a meter that is badly wrong and
against random errors, which partly cancel; neither is part of this statement. That a weighted sum
is as good as any procedure is `WaveLib.Recovery`, a classical theorem. Nothing here is a statement
about AC power flow or a particular grid.
-/

@[expose] public section

open Finset Module WaveLib.Recovery EnergyLib.Foundations.Transmission

namespace EnergyLib.FlowMeters

noncomputable section

variable {V ι : Type*}

/-- The flow from `u` to `v` on a line of susceptance `b`, as a function of all bus angles. -/
def lineFlow (b : ℝ) (u v : V) : (V → ℝ) →ₗ[ℝ] ℝ :=
  b • ((LinearMap.proj u : (V → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj v)

@[simp] theorem lineFlow_apply (b : ℝ) (u v : V) (θ : V → ℝ) :
    lineFlow b u v θ = dcLineFlow b (θ u) (θ v) := rfl

/-- The power that bus `u` sends into all its lines. -/
def busInjection [Fintype V] (b : V → V → ℝ) (u : V) : (V → ℝ) →ₗ[ℝ] ℝ :=
  ∑ v, lineFlow (b u v) u v

/-- A flow does not change when all angles shift together. -/
theorem lineFlow_const (b : ℝ) (u v : V) (c : ℝ) : lineFlow b u v (fun _ => c) = 0 := by
  rw [lineFlow_apply, dcLineFlow, sub_self, mul_zero]

theorem busInjection_const [Fintype V] (b : V → V → ℝ) (u : V) (c : ℝ) :
    busInjection b u (fun _ => c) = 0 := by
  rw [busInjection, LinearMap.sum_apply]
  exact sum_eq_zero fun v _ => lineFlow_const _ _ _ _

/-- Independent functions of the angles that ignore a common shift are fewer than the buses. -/
theorem card_lt_of_linearIndependent [Fintype V] [Nonempty V] [Fintype ι]
    {m : ι → (V → ℝ) →ₗ[ℝ] ℝ} (hm : ∀ i, m i (fun _ => 1) = 0) (h : LinearIndependent ℝ m) :
    Fintype.card ι < Fintype.card V := by
  let W : Submodule ℝ (V → ℝ) := Submodule.span ℝ {fun _ => 1}
  have hW : finrank ℝ W = 1 := finrank_span_singleton fun h0 =>
    one_ne_zero (congrFun h0 (Classical.arbitrary V))
  have hmem : ∀ i, m i ∈ W.dualAnnihilator := by
    intro i
    rw [Submodule.mem_dualAnnihilator]
    intro θ hθ
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hθ
    rw [map_smul, hm i, smul_zero]
  have hli : LinearIndependent ℝ fun i => (⟨m i, hmem i⟩ : W.dualAnnihilator) :=
    LinearIndependent.of_comp W.dualAnnihilator.subtype h
  have h1 := hli.fintype_card_le_finrank
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [hW, finrank_fintype_fun_eq_card] at h2
  lia

/-- **Fewer meters than buses carry the whole guarantee.** If some way of using all meters gives
`ℓ` within `C` for every state in the convex set `K`, then a weighted sum of fewer meters than there
are buses, plus a constant, does too. -/
theorem exists_few_meters [Fintype V] [Nonempty V] [Fintype ι] {m : ι → (V → ℝ) →ₗ[ℝ] ℝ}
    (hm : ∀ i, m i (fun _ => 1) = 0) {ε : ι → ℝ} (hε : ∀ i, 0 ≤ ε i) {K : Set (V → ℝ)}
    (hK : Convex ℝ K) {ℓ : (V → ℝ) →ₗ[ℝ] ℝ} {C : ℝ} {D : (ι → ℝ) → ℝ}
    (hD : RecoversWithin K (LinearMap.pi m) (box ε) ℓ C D) :
    ∃ (w : ι → ℝ) (c : ℝ), #{i | w i ≠ 0} < Fintype.card V ∧
      RecoversWithin K (LinearMap.pi m) (box ε) ℓ C fun y => ∑ i, w i * y i + c := by
  classical
  obtain ⟨w, c, hli, hw⟩ := exists_few_readings m hε hK hD
  refine ⟨w, c, ?_, hw⟩
  have h := card_lt_of_linearIndependent (fun i : {i // w i ≠ 0} => hm i) hli
  rwa [Fintype.card_subtype] at h

/-- For a grid with susceptances `b`, meters on the lines of `L` and injection meters at the buses
of `M`. -/
theorem exists_few_line_and_bus_meters [Fintype V] [Nonempty V] (b : V → V → ℝ)
    (L : Finset (V × V)) (M : Finset V) {ε : L ⊕ M → ℝ} (hε : ∀ i, 0 ≤ ε i) {K : Set (V → ℝ)}
    (hK : Convex ℝ K) {ℓ : (V → ℝ) →ₗ[ℝ] ℝ} {C : ℝ} {D : (L ⊕ M → ℝ) → ℝ}
    (hD : RecoversWithin K (LinearMap.pi (Sum.elim
      (fun e : L => lineFlow (b e.1.1 e.1.2) e.1.1 e.1.2) fun u : M => busInjection b u.1))
      (box ε) ℓ C D) :
    ∃ (w : L ⊕ M → ℝ) (c : ℝ), #{i | w i ≠ 0} < Fintype.card V ∧
      RecoversWithin K (LinearMap.pi (Sum.elim
        (fun e : L => lineFlow (b e.1.1 e.1.2) e.1.1 e.1.2) fun u : M => busInjection b u.1))
        (box ε) ℓ C fun y => ∑ i, w i * y i + c := by
  refine exists_few_meters ?_ hε hK hD
  rintro (e | u)
  · exact lineFlow_const _ _ _ _
  · exact busInjection_const _ _ _

/-- **One fewer is not enough.** A chain of `n` lines joins `n + 1` buses, and every line has a
meter. A procedure that ignores the meter of line `j` has no finite error for the flow that a line
between the two ends would carry. -/
theorem no_bound_without_meter {n : ℕ} (b : Fin n → ℝ) {β : ℝ} (hβ : β ≠ 0) (j : Fin n)
    {ε : Fin n → ℝ} (hε : ∀ i, 0 ≤ ε i) (C : ℝ) {D : (Fin n → ℝ) → ℝ}
    (hD : ∀ y y' : Fin n → ℝ, (∀ i, i ≠ j → y i = y' i) → D y = D y') :
    ¬ RecoversWithin Set.univ
      (LinearMap.pi fun i : Fin n => lineFlow (b i) i.castSucc i.succ) (box ε)
      (lineFlow β (0 : Fin (n + 1)) (Fin.last n)) C D := by
  intro h
  have he : (0 : Fin n → ℝ) ∈ box ε := fun i => by
    rw [Pi.zero_apply, abs_zero]
    exact hε i
  -- all buses beyond line `j` shift together
  let θ : Fin (n + 1) → ℝ := fun k => if k ≤ j.castSucc then 0 else -((2 * |C| + 1) / β)
  have h1 := h 0 (Set.mem_univ _) 0 he
  have h2 := h θ (Set.mem_univ _) 0 he
  have h0 : θ 0 = 0 := ite_eq_left (Fin.zero_le _)
  have hn : θ (Fin.last n) = -((2 * |C| + 1) / β) :=
    ite_eq_right (not_le.mpr (Fin.castSucc_lt_last j))
  rw [hD _ ((LinearMap.pi fun i : Fin n => lineFlow (b i) i.castSucc i.succ) 0 + 0) fun i hi => by
    have hs : θ i.castSucc = θ i.succ := by
      have hiff : i.castSucc ≤ j.castSucc ↔ i.succ ≤ j.castSucc := by
        rw [Fin.castSucc_le_castSucc_iff, Fin.succ_le_castSucc_iff]
        exact ⟨fun h => lt_of_le_of_ne h hi, le_of_lt⟩
      simp only [θ, hiff]
    simp only [Pi.add_apply, LinearMap.pi_apply, lineFlow_apply, dcLineFlow, hs, sub_self, mul_zero,
      Pi.zero_apply]] at h2
  have hl : lineFlow β (0 : Fin (n + 1)) (Fin.last n) θ = 2 * |C| + 1 := by
    rw [lineFlow_apply, dcLineFlow, h0, hn, zero_sub, neg_neg, mul_div_cancel₀ _ hβ]
  rw [hl] at h2
  rw [map_zero (lineFlow β (0 : Fin (n + 1)) (Fin.last n))] at h1
  have h3 := le_abs_self C
  linarith only [(abs_le.mp h1).2, (abs_le.mp h2).1, h3]

end

end EnergyLib.FlowMeters
