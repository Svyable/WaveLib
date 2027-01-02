-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.WaterIrrigation
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import WaveLib.Sampling.FaultyLinks

/-!
# How high the water must be lifted, when a survey has blunders

A pump has to lift water from a source `v` to a field `u`. The lift is the height difference
`x u - x v`. A survey measures height differences between pairs of stations. A good sight is off by
at most `ε`, but up to `k` sights are blunders, such as a misread staff, and nobody knows which.

* `no_lift_from_loop`: one closed loop through all stations is not enough to repair a single
  blunder, however many stations it has. The loop does not close, and that is all it says.
* `exists_lift_of_three_routes`: three routes that share no sight are enough for one blunder. The
  error is at most that of carrying the level along the longest of them without any blunder.
* `isLeast_energyError`: if every pair among `n ≥ 2 * k + 2` stations is sighted, the pumping energy
  is known within the energy of lifting the water by `2 * ε`, and no method does better.
* `exists_approval_iff`: a rule that never approves a pump for a lift above its limit, and approves
  it whenever the lift stays below the limit by a margin, exists if and only if the lift can be
  found within half that margin.
* `exists_approval_of_all_pairs_iff`: with all pairs sighted that margin is `4 * ε`.

The theorems on networks with bad links are `WaveLib.Sampling.FaultyLinks`. The pumping energy is
AgriLib's `pumpEnergy`, without pipe friction or drawdown.
-/

@[expose] public section

open SimpleGraph WaveLib.Sampling AgriLib.WaterIrrigation

namespace AgriLib.SurveyedLift

noncomputable section

variable {V : Type*} {G : SimpleGraph V} {η : Sym2 V → ℝ} {ρ g Q e ε C L δ : ℝ} {k : ℕ} {u v : V}

/-- A rule `A` for a pump that can lift by at most `L`: it never approves the pump when the true
lift is higher, and it approves whenever the lift is at least `δ` below the limit, for every survey
with at most `k` blunders. -/
def Approves (G : SimpleGraph V) (η : Sym2 V → ℝ) (k : ℕ) (u v : V) (L δ : ℝ)
    (A : (V → V → ℝ) → Prop) : Prop :=
  ∀ (F : Set (Sym2 V)) x y, F.encard ≤ k → ReadsOutside G η F x y →
    (A y → x u - x v ≤ L) ∧ (x u - x v ≤ L - δ → A y)

/-- Raising one station changes the readings in a known way. -/
theorem ReadsOutside.add {F : Set (Sym2 V)} {x : V → ℝ} {y : V → V → ℝ}
    (h : ReadsOutside G η F x y) (s : V → ℝ) :
    ReadsOutside G η F (fun a => x a + s a) fun a b => y a b + (s a - s b) :=
  ⟨fun a b => by
    change y a b + (s a - s b) = -(y b a + (s b - s a))
    rw [h.1 a b]
    ring, fun a b hab => by
    change |y a b + (s a - s b) - (x a + s a - (x b + s b))| ≤ η s(a, b)
    rw [show y a b + (s a - s b) - (x a + s a - (x b + s b)) = y a b - (x a - x b) by ring]
    exact h.2 a b hab⟩

/-- **The margin of a safe approval.** A rule with margin `δ` exists if and only if the lift can be
found within `δ / 2`, whatever the limit of the pump is. -/
theorem exists_approval_iff (huv : u ≠ v) (L : ℝ) :
    (∃ A, Approves G η k u v L δ A) ↔ ∃ D, RecoversBlind G η k u v D (δ / 2) := by
  classical
  refine ⟨fun ⟨A, hA⟩ => ?_, fun ⟨D, hD⟩ => ⟨fun y => D y ≤ L - δ / 2, fun F x y hF hy => ?_⟩⟩
  · have key := (exists_decoder_iff
      (fun (x : V → ℝ) (y : V → V → ℝ) => ∃ F : Set (Sym2 V), F.encard ≤ k ∧ ReadsOutside G η F x y)
      (fun x => x u - x v) (δ / 2)).mpr fun x x' y ⟨F, hF, hy⟩ ⟨F', hF', hy'⟩ => by
        -- Raise the field until the lower of the two lifts just has to be approved.
        let s : V → ℝ := fun a => if a = u then L - δ - (x' u - x' v) else 0
        have hu : s u = L - δ - (x' u - x' v) := ite_eq_left rfl
        have hv : s v = 0 := ite_eq_right huv.symm
        have h₁ := (hA F' _ _ hF' (ReadsOutside.add hy' s)).2 (by simp only [hu, hv]; linarith)
        have h₂ := (hA F _ _ hF (ReadsOutside.add hy s)).1 h₁
        simp only [hu, hv] at h₂
        linarith
    obtain ⟨D, hD⟩ := key
    exact ⟨D, fun F x y hF hy => hD x y ⟨F, hF, hy⟩⟩
  · have h := abs_le.mp (hD F x y hF hy)
    exact ⟨fun hA => by linarith, fun hx => by linarith⟩

/-- **A loop cannot repair a blunder.** If the sights form one closed loop, of any length, no method
has a bound on the error of the lift when one sight may be a blunder. -/
theorem no_lift_from_loop {n : ℕ} {u v : Fin (n + 3)} (huv : u ≠ v) (hε : 0 ≤ ε) :
    ¬∃ C D, RecoversBlind (cycleGraph (n + 3)) (fun _ => ε) 1 u v D C := by
  rintro ⟨C, hC⟩
  -- Both sights at `u` may be wrong: one in each of two surveys with the same record.
  have hF : ({s(u, u + 1), s(u, u - 1)} : Set (Sym2 (Fin (n + 3)))).encard ≤ (2 * 1 : ℕ) :=
    (Set.encard_insert_le _ _).trans (by rw [Set.encard_singleton]; norm_num)
  obtain ⟨⟨w⟩, -⟩ := (exists_recoversBlind_iff fun _ => hε).mp hC _ hF
  cases w with
  | nil => exact huv rfl
  | @cons _ b _ hab p =>
    rw [deleteEdges_adj, cycleGraph_adj] at hab
    refine hab.2 ?_
    obtain h | h := hab.1
    · exact Or.inr (by rw [Set.mem_singleton_iff, ← h]; simp)
    · exact Or.inl (by rw [← h]; simp)

/-- **Three separate routes are enough.** If levels are carried from the source to the field along
three routes that share no sight, of at most `n` sights each, the lift is known within `n * ε`
although any one sight may be a blunder. -/
theorem exists_lift_of_three_routes (hε : 0 ≤ ε) (n : ℕ) (p : Fin 3 → G.Walk u v)
    (hp : Pairwise fun i j => (p i).edges.Disjoint (p j).edges) (hn : ∀ i, (p i).length ≤ n) :
    ∃ D, RecoversBlind G (fun _ => ε) 1 u v D (n * ε) := by
  refine exists_recoversBlind_of_routes (k := 1) (fun _ => hε) p hp fun i => ?_
  rw [List.map_const', List.sum_replicate, nsmul_eq_mul, Walk.length_edges]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn i) hε

/-- **The pumping energy.** With every pair among at least `2 * k + 2` stations sighted and at most
`k ≥ 1` blunders, the energy for lifting the volume `Q` is known within the energy of lifting it by
`2 * ε`, and no method does better. -/
theorem isLeast_energyError [Fintype V] (huv : u ≠ v) (hk : 1 ≤ k)
    (hn : 2 * k + 2 ≤ Fintype.card V) (hε : 0 ≤ ε) (hc : 0 < ρ * g * Q / e) :
    IsLeast {E | ∃ D : (V → V → ℝ) → ℝ, ∀ (F : Set (Sym2 V)) x y, F.encard ≤ k →
      ReadsOutside (⊤ : SimpleGraph V) (fun _ => ε) F x y →
        |D y - pumpEnergy ρ g Q (x u - x v) e| ≤ E} (pumpEnergy ρ g Q (2 * ε) e) := by
  have hpump : ∀ h, pumpEnergy ρ g Q h e = ρ * g * Q / e * h := fun h => by
    rw [pumpEnergy]
    ring
  simp only [hpump]
  refine ⟨?_, fun E ⟨D, hD⟩ => ?_⟩
  · obtain ⟨D, hD⟩ := (exists_recoversBlind_top_iff huv hk hε).mpr ⟨hn, le_refl (2 * ε)⟩
    refine ⟨fun y => ρ * g * Q / e * D y, fun F x y hF hy => ?_⟩
    rw [← mul_sub, abs_mul, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left (hD F x y hF hy) hc.le
  · have h : RecoversBlind (⊤ : SimpleGraph V) (fun _ => ε) k u v
        (fun y => D y / (ρ * g * Q / e)) (E / (ρ * g * Q / e)) := fun F x y hF hy => by
      rw [le_div_iff₀ hc, ← abs_of_pos hc, ← abs_mul, abs_of_pos hc, sub_mul,
        div_mul_cancel₀ _ hc.ne', mul_comm (x u - x v)]
      exact hD F x y hF hy
    have := ((exists_recoversBlind_top_iff huv hk hε).mp ⟨_, h⟩).2
    rwa [le_div_iff₀ hc, mul_comm] at this

/-- **All pairs sighted.** At least one and at most `k` blunders leave room for a safe approval with
margin `δ` if and only if there are `2 * k + 2` stations and the margin is at least `4 * ε`. -/
theorem exists_approval_of_all_pairs_iff [Fintype V] (huv : u ≠ v) (hk : 1 ≤ k) (hε : 0 ≤ ε)
    (L : ℝ) : (∃ A, Approves (⊤ : SimpleGraph V) (fun _ => ε) k u v L δ A) ↔
      2 * k + 2 ≤ Fintype.card V ∧ 4 * ε ≤ δ := by
  rw [exists_approval_iff huv, exists_recoversBlind_top_iff huv hk hε]
  exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩

/-- Four stations and six sights within 50 mm, one of which may be a blunder: a pump is approved
safely with a margin of 200 mm, and with no smaller one. -/
theorem four_stations {u v : Fin 4} (huv : u ≠ v) (L : ℝ) :
    IsLeast {δ | ∃ A, Approves (⊤ : SimpleGraph (Fin 4)) (fun _ => 50) 1 u v L δ A} 200 := by
  refine ⟨(exists_approval_of_all_pairs_iff huv le_rfl (by norm_num) L).mpr ⟨by simp, by norm_num⟩,
    fun δ hδ => ?_⟩
  linarith [((exists_approval_of_all_pairs_iff huv le_rfl (by norm_num) L).mp hδ).2]

end

end AgriLib.SurveyedLift
