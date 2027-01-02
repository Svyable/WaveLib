/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: 0BSD
Authors: Sven Hardy Benson
-/
module

public import WaveLib.Recovery.BadReadings
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Interval.Set.Infinite

/-! # How many sensors a slowly varying quantity needs when some of them may be wrong

A quantity `f` varies over a space `X` by at most `L` per unit of distance, such as a temperature
along a cable or over the day. Sensor `i` stands at `s i` and reads `f (s i)` within `ε i`. Up to
`k` sensors may show anything, and nothing says which ones. The whole of `f` is wanted within `C`.

* `exists_mapsWithin_iff`: this is possible if and only if every point has more than `2 * k` sensors
  `i` with `ε i + L * dist x (s i) ≤ C`. So the best error at a point is the `(2 * k + 1)`-st
  smallest of these bounds.
* `isLeast_sensors_line`: on a line of length `T` the fewest sensors are `2 * k + 1` times the
  number that is enough when none is wrong, `⌈L * T / (2 * (C - ε))⌉₊`. Putting `2 * k + 1` of them
  at each of these places is as good as any layout.
* `isLeast_sensors_ring`: on a closed loop of length `T` the factor goes inside the rounding, and
  `⌈(2 * k + 1) * L * T / (2 * (C - ε))⌉₊` evenly spaced sensors are enough. That can be fewer.
* `no_sensors_line`: no finite number of sensors on a line gives the accuracy `ε` of a single one.

Each sensor bounds the value at a point by an interval. Combining intervals of which some are wrong
is due to K. Marzullo, *Tolerating failures of continuous-valued sensors*, ACM Trans. Comput. Syst.
8 (1990). Without wrong sensors the best layouts for functions with a bounded rate are coverings:
see A. G. Sukharev, *Minimax models in the theory of numerical methods* (1992). Sensors that fail at
random along a line are in P. Frasca, F. Garin, B. Gerencsér and J. M. Hendrickx, *Optimal
one-dimensional coverage by unreliable sensors* (arXiv 1404.7711). -/

@[expose] public section

namespace WaveLib.Recovery

open Finset WaveLib.Sampling
open scoped NNReal ENNReal

variable {X ι : Type*} [PseudoMetricSpace X] {s : ι → X} {L : ℝ≥0} {ε : ι → ℝ} {k : ℕ} {C : ℝ}

/-- From the readings `y`, the map `D y` is within `C` of `f` everywhere, for every `f` that changes
by at most `L` per unit of distance, although up to `k` sensors may show anything. -/
def MapsWithin (s : ι → X) (L : ℝ≥0) (ε : ι → ℝ) (k : ℕ) (C : ℝ) (D : (ι → ℝ) → X → ℝ) : Prop :=
  ∀ f : X → ℝ, LipschitzWith L f → ∀ (S : Finset ι) (y : ι → ℝ), #S ≤ k →
    (∀ i ∉ S, |y i - f (s i)| ≤ ε i) → ∀ x, |D y x - f x| ≤ C

/-! ### The best error at a point -/

/-- Finitely many numbers above `C` are all at least some `c` above `C`. -/
theorem exists_gt_forall_le (N : Finset ι) {g : ι → ℝ} (h : ∀ i ∈ N, C < g i) :
    ∃ c, C < c ∧ ∀ i ∈ N, c ≤ g i := by
  classical
  induction N using Finset.induction_on with
  | empty => exact ⟨C + 1, by linarith, fun i hi => absurd hi (notMem_empty i)⟩
  | insert a N _ ih =>
    obtain ⟨c, hc, hcN⟩ := ih fun i hi => h i (mem_insert_of_mem hi)
    refine ⟨min c (g a), lt_min hc (h a (mem_insert_self a N)), fun i hi => ?_⟩
    rcases mem_insert.mp hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hcN i hi)

/-- A tent of height `c` at `x` that falls by `L` per unit of distance down to zero. -/
theorem lipschitzWith_tent (L : ℝ≥0) (x : X) (c : ℝ) :
    LipschitzWith L fun z => max (c - L * dist x z) 0 := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [Real.dist_eq]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have h : c - L * dist x a - (c - L * dist x b) = L * (dist x b - dist x a) := by ring
  rw [h, abs_mul, abs_of_nonneg L.coe_nonneg]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ?_) L.coe_nonneg
  have h1 := dist_triangle x a b
  have h2 := dist_triangle x b a
  rw [dist_comm b a] at h2
  constructor <;> linarith

/-- **Every point needs more than `2 * k` sensors near it**, where near means that the bound of the
sensor and the possible change on the way to it add up to at most `C`. This is also enough. -/
theorem exists_mapsWithin_iff [Fintype ι] (hε : ∀ i, 0 ≤ ε i) :
    (∃ D, MapsWithin s L ε k C D) ↔ ∀ x, 2 * k + 1 ≤ #{i | ε i + L * dist x (s i) ≤ C} := by
  classical
  have hR : (∃ D, MapsWithin s L ε k C D) ↔ ∀ x, ∃ D : (ι → ℝ) → ℝ, ∀ (f : X → ℝ) y,
      (LipschitzWith L f ∧ ∃ S : Finset ι, #S ≤ k ∧ ∀ i ∉ S, |y i - f (s i)| ≤ ε i) →
        |D y - f x| ≤ C := by
    constructor
    · rintro ⟨D, h⟩ x
      exact ⟨fun y => D y x, fun f y ⟨hf, S, hS, hy⟩ => h f hf S y hS hy x⟩
    · intro h
      choose D hD using h
      exact ⟨fun y x => D x y, fun f hf S y hS hy x => hD x f y ⟨hf, S, hS, hy⟩⟩
  rw [hR]
  refine forall_congr' fun x => ?_
  rw [exists_decoder_iff _ fun f : X → ℝ => f x]
  constructor
  · intro h
    by_contra! hlt
    obtain ⟨A, B, hA, hB, hAB⟩ := exists_union_eq_of_card_le
      (S := ({i | ε i + L * dist x (s i) ≤ C} : Finset ι)) (k := k) (by omega)
    obtain ⟨c, hc, hcN⟩ := exists_gt_forall_le
      (({i | ε i + L * dist x (s i) ≤ C} : Finset ι)ᶜ) (g := fun i => ε i + L * dist x (s i))
      (C := C) fun i hi => by simpa using hi
    let f : X → ℝ := fun z => max (c - L * dist x z) 0
    have hf : LipschitzWith L f := lipschitzWith_tent L x c
    have hfar : ∀ i, i ∉ A → i ∉ B → |f (s i)| ≤ ε i := by
      intro i hiA hiB
      have hi := hcN i (by rw [mem_compl, ← hAB, mem_union, not_or]; exact ⟨hiA, hiB⟩)
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith) (hε i)
    -- the sensors in `A` are wrong about `f` and those in `B` are wrong about `-f`
    let y : ι → ℝ := fun i => if i ∈ A then -f (s i) else if i ∈ B then f (s i) else 0
    have key := h f (fun z => -f z) y ⟨hf, A, hA, fun i hi => ?_⟩ ⟨hf.neg, B, hB, fun i hi => ?_⟩
    · have hx : c ≤ f x := by
        have : c - L * dist x x ≤ f x := le_max_left _ _
        rwa [dist_self, mul_zero, sub_zero] at this
      linarith
    · by_cases hiB : i ∈ B
      · have hy : y i = f (s i) := by simp only [y, hi, hiB, ite_true, ite_false]
        rw [hy, sub_self, abs_zero]
        exact hε i
      · have hy : y i = 0 := by simp only [y, hi, hiB, ite_false]
        rw [hy, zero_sub, abs_neg]
        exact hfar i hi hiB
    · by_cases hiA : i ∈ A
      · have hy : y i = -f (s i) := by simp only [y, hiA, ite_true]
        rw [hy, sub_self, abs_zero]
        exact hε i
      · have hy : y i = 0 := by simp only [y, hi, hiA, ite_false]
        rw [hy, zero_sub, neg_neg]
        exact hfar i hiA hi
  · rintro h f g y ⟨hf, A, hA, hy⟩ ⟨hg, B, hB, hy'⟩
    obtain ⟨i, hi, hiAB⟩ : ∃ i ∈ ({i | ε i + L * dist x (s i) ≤ C} : Finset ι), i ∉ A ∪ B := by
      by_contra! hsub
      have h1 := card_le_card hsub
      have h2 := card_union_le A B
      omega
    rw [mem_union, not_or] at hiAB
    have h0 : ε i + L * dist x (s i) ≤ C := by simpa using hi
    have h1 := hf.dist_le_mul x (s i)
    have h2 := hg.dist_le_mul x (s i)
    rw [Real.dist_eq] at h1 h2
    have h1 := abs_le.mp h1
    have h2 := abs_le.mp h2
    have h3 := abs_le.mp (hy i hiAB.1)
    have h4 := abs_le.mp (hy' i hiAB.2)
    linarith [h1.2, h2.1, h3.1, h4.2]

/-! ### Covering a line and a closed loop several times -/

/-- **On a line, covering every point `m` times takes `m` times as many places.** -/
theorem isLeast_cover_line {T r : ℝ} (hT : 0 < T) (hr : 0 < r) (m : ℕ) :
    IsLeast {n | ∃ s : Fin n → Set.Icc (0 : ℝ) T, ∀ x, m ≤ #{i | dist x (s i) ≤ r}}
      (⌈T / (2 * r)⌉₊ * m) := by
  set N := ⌈T / (2 * r)⌉₊ with hN
  have hN0 : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
  constructor
  · have hw : T / N ≤ 2 * r := by
      rw [div_le_iff₀ hN0', mul_comm, ← div_le_iff₀ (by positivity)]
      exact Nat.le_ceil _
    have hw0 : 0 < T / N := by positivity
    have hmem : ∀ j : Fin N, ((j : ℝ) + 1 / 2) * (T / N) ∈ Set.Icc (0 : ℝ) T := by
      intro j
      have hj : (j : ℝ) + 1 ≤ N := by exact_mod_cast j.isLt
      refine ⟨by positivity, ?_⟩
      calc ((j : ℝ) + 1 / 2) * (T / N) ≤ N * (T / N) :=
            mul_le_mul_of_nonneg_right (by linarith) hw0.le
        _ = T := by field_simp
    refine ⟨fun i => ⟨_, hmem (finProdFinEquiv.symm i).1⟩, fun x => ?_⟩
    obtain ⟨j, hj1, hj2⟩ : ∃ j : Fin N, (j : ℝ) * (T / N) ≤ x ∧ (x : ℝ) ≤ (j + 1) * (T / N) := by
      have hq0 : 0 ≤ (x : ℝ) / (T / N) := div_nonneg x.2.1 hw0.le
      rcases lt_or_ge ((x : ℝ) / (T / N)) N with hlt | hge
      · refine ⟨⟨⌊(x : ℝ) / (T / N)⌋₊, (Nat.floor_lt hq0).mpr hlt⟩, ?_, ?_⟩
        · rw [← le_div_iff₀ hw0]
          exact Nat.floor_le hq0
        · rw [← div_le_iff₀ hw0]
          exact (Nat.lt_floor_add_one _).le
      · have hx : (x : ℝ) = N * (T / N) := by
          refine le_antisymm (x.2.2.trans (by field_simp; rfl)) ?_
          rwa [← le_div_iff₀ hw0]
        have hcast : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub hN0, Nat.cast_one]
        refine ⟨⟨N - 1, by omega⟩, ?_, ?_⟩
        · rw [hx]
          refine mul_le_mul_of_nonneg_right ?_ hw0.le
          change ((N - 1 : ℕ) : ℝ) ≤ N
          linarith
        · rw [hx]
          refine mul_le_mul_of_nonneg_right ?_ hw0.le
          change (N : ℝ) ≤ ((N - 1 : ℕ) : ℝ) + 1
          linarith
    have hcard := card_le_card_of_injOn (s := (univ : Finset (Fin m)))
      (t := {i : Fin (N * m) |
        dist x (⟨_, hmem (finProdFinEquiv.symm i).1⟩ : Set.Icc (0 : ℝ) T) ≤ r})
      (fun t => finProdFinEquiv (j, t)) (fun t _ => by
        rw [coe_filter, Set.mem_ofPred_eq]
        refine ⟨mem_univ _, ?_⟩
        rw [Equiv.symm_apply_apply, Subtype.dist_eq, Real.dist_eq, abs_le]
        constructor <;> nlinarith)
      (fun a _ b _ h => by simpa using h)
    rwa [card_univ, Fintype.card_fin] at hcard
  · rintro n ⟨s, hs⟩
    have hlt : ((N : ℝ) - 1) * (2 * r) < T := by
      have h := Nat.ceil_lt_add_one (show 0 ≤ T / (2 * r) by positivity)
      rw [← lt_div_iff₀ (by positivity)]
      rw [← hN] at h
      linarith
    have hmem : ∀ j : Fin N, (j : ℝ) * (T / (N - 1)) ∈ Set.Icc (0 : ℝ) T := by
      intro j
      have hj : (j : ℝ) + 1 ≤ N := by exact_mod_cast j.isLt
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      refine ⟨mul_nonneg hj0 (div_nonneg hT.le (by linarith)), ?_⟩
      rcases eq_or_lt_of_le (show (0 : ℝ) ≤ N - 1 by linarith) with h0 | h0
      · rw [← h0, div_zero, mul_zero]
        exact hT.le
      · calc (j : ℝ) * (T / (N - 1)) ≤ (N - 1) * (T / (N - 1)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = T := by field_simp
    have hdisj : ((univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint fun j =>
        ({i | dist (⟨_, hmem j⟩ : Set.Icc (0 : ℝ) T) (s i) ≤ r} : Finset (Fin n)) := by
      intro j _ j' _ hne
      refine disjoint_left.mpr fun i hi hi' => ?_
      have h1 : dist (⟨_, hmem j⟩ : Set.Icc (0 : ℝ) T) (s i) ≤ r := by simpa using hi
      have h2 : dist (⟨_, hmem j'⟩ : Set.Icc (0 : ℝ) T) (s i) ≤ r := by simpa using hi'
      have h3 := (dist_triangle_right (⟨_, hmem j⟩ : Set.Icc (0 : ℝ) T) ⟨_, hmem j'⟩ (s i)).trans
        (add_le_add h1 h2)
      rw [Subtype.dist_eq, Real.dist_eq, ← sub_mul, abs_mul] at h3
      have hj : (j : ℝ) + 1 ≤ N := by exact_mod_cast j.isLt
      have hj' : (j' : ℝ) + 1 ≤ N := by exact_mod_cast j'.isLt
      have hgap : (1 : ℝ) ≤ |(j : ℝ) - j'| := by
        have hz : ((j : ℕ) : ℤ) - (j' : ℕ) ≠ 0 := by
          intro h
          exact hne (Fin.ext (by omega))
        exact_mod_cast Int.one_le_abs hz
      have hpos : (0 : ℝ) < N - 1 := by
        rcases lt_or_gt_of_ne fun h : (j : ℕ) = j' => hne (Fin.ext h) with h | h
        · have h' : ((j : ℕ) : ℝ) + 1 ≤ (j' : ℕ) := by exact_mod_cast h
          have := Nat.cast_nonneg (α := ℝ) (j : ℕ)
          linarith
        · have h' : ((j' : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
          have := Nat.cast_nonneg (α := ℝ) (j' : ℕ)
          linarith
      have hw : 2 * r < T / (N - 1) := by
        rw [lt_div_iff₀ hpos]
        linarith
      rw [abs_of_pos (by linarith : 0 < T / ((N : ℝ) - 1))] at h3
      nlinarith
    calc N * m = ∑ _j : Fin N, m := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ j : Fin N, #{i | dist (⟨_, hmem j⟩ : Set.Icc (0 : ℝ) T) (s i) ≤ r} :=
          sum_le_sum fun j _ => hs _
      _ = #(univ.biUnion fun j : Fin N =>
            ({i | dist (⟨_, hmem j⟩ : Set.Icc (0 : ℝ) T) (s i) ≤ r} : Finset (Fin n))) :=
          (card_biUnion hdisj).symm
      _ ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)

/-- **On a closed loop, evenly spaced places cover every point `m` times with the fewest places**,
and only the total length counts. -/
theorem isLeast_cover_ring {T r : ℝ} [hT : Fact (0 < T)] (hr : 0 < r) (hrT : 2 * r ≤ T) (m : ℕ) :
    IsLeast {n | ∃ s : Fin n → AddCircle T, ∀ x, m ≤ #{i | dist x (s i) ≤ r}}
      ⌈m * T / (2 * r)⌉₊ := by
  have hT0 := hT.out
  constructor
  · set n := ⌈m * T / (2 * r)⌉₊ with hn
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨fun _ => 0, fun _ => Nat.zero_le _⟩
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hn0 : 0 < n := Nat.ceil_pos.mpr (by positivity)
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hle : m * T ≤ n * (2 * r) := by
      rw [← div_le_iff₀ (by positivity)]
      exact Nat.le_ceil _
    have hmn : m ≤ n := by
      have h : (m : ℝ) * T ≤ n * T := hle.trans (mul_le_mul_of_nonneg_left hrT hn0'.le)
      exact_mod_cast le_of_mul_le_mul_right h hT0
    have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast hn0.ne'
    have hw0 : 0 < T / n := by positivity
    have hmw : m * (T / n) ≤ 2 * r := by
      rw [← mul_div_assoc, div_le_iff₀ hn0']
      linarith
    refine ⟨fun j => ((j * (T / n) : ℝ) : AddCircle T), fun x => ?_⟩
    induction x using QuotientAddGroup.induction_on with
    | H x =>
      set a : ℤ := ⌈(x - r) / (T / n)⌉ with ha
      have ha1 : x - r ≤ a * (T / n) := by
        rw [← div_le_iff₀ hw0]
        exact Int.le_ceil _
      have ha2 : (a : ℝ) * (T / n) < x - r + T / n := by
        have h := Int.ceil_lt_add_one ((x - r) / (T / n))
        rw [← ha] at h
        have h' := mul_lt_mul_of_pos_right h hw0
        rwa [add_mul, div_mul_cancel₀ _ hw0.ne', one_mul] at h'
      have hres : ∀ t : ℤ, 0 ≤ t % n ∧ t % n < n := fun t =>
        ⟨Int.emod_nonneg _ hnz, Int.emod_lt_of_pos _ (by exact_mod_cast hn0)⟩
      let b : Fin m → Fin n := fun t => ⟨((a + (t : ℕ)) % n).toNat, by
        have := hres (a + (t : ℕ))
        omega⟩
      have hb : ∀ t, (((b t : ℕ) : ℝ)) = (((a + (t : ℕ)) % n : ℤ) : ℝ) := by
        intro t
        have h : (((b t : ℕ) : ℤ)) = (a + (t : ℕ)) % n := Int.toNat_of_nonneg (hres _).1
        exact_mod_cast congrArg (Int.cast : ℤ → ℝ) h
      have hcard := card_le_card_of_injOn (s := (univ : Finset (Fin m)))
        (t := {i : Fin n | dist (x : AddCircle T) ((i * (T / n) : ℝ) : AddCircle T) ≤ r})
        b (fun t _ => by
          rw [coe_filter, Set.mem_ofPred_eq]
          refine ⟨mem_univ _, ?_⟩
          have hsame : (((b t : ℕ) * (T / n) : ℝ) : AddCircle T)
              = (((a + (t : ℕ)) * (T / n) : ℝ) : AddCircle T) := by
            rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
            refine ⟨-((a + (t : ℕ)) / n), ?_⟩
            have h := congrArg (Int.cast : ℤ → ℝ) (Int.emod_add_mul_ediv (a + (t : ℕ)) n)
            push_cast at h
            rw [zsmul_eq_mul, hb t, ← h]
            push_cast
            field_simp
            ring
          rw [hsame, dist_eq_norm, ← AddCircle.coe_sub]
          refine (QuotientAddGroup.norm_mk_le_norm).trans ?_
          have ht : ((t : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast t.isLt
          have ht0 : (0 : ℝ) ≤ (t : ℕ) := Nat.cast_nonneg _
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> nlinarith)
        (fun t _ t' _ h => by
          have h1 : ((a + (t : ℕ)) % n : ℤ) = (a + (t' : ℕ)) % n := by
            have := congrArg (fun i : Fin n => (i : ℕ)) h
            have h2 := hres (a + (t : ℕ))
            have h3 := hres (a + (t' : ℕ))
            change ((a + (t : ℕ)) % n : ℤ).toNat = ((a + (t' : ℕ)) % n : ℤ).toNat at this
            omega
          have h2 := Int.ModEq.dvd h1
          have h3 := Int.eq_zero_of_abs_lt_dvd h2 (by rw [abs_lt]; constructor <;> omega)
          exact Fin.ext (by omega))
      rwa [card_univ, Fintype.card_fin] at hcard
  · rintro n ⟨s, hs⟩
    have h1 : (m : ℝ≥0∞) * ENNReal.ofReal T ≤ n * ENNReal.ofReal (2 * r) := by
      calc (m : ℝ≥0∞) * ENNReal.ofReal T = ∫⁻ _ : AddCircle T, (m : ℝ≥0∞) := by
            rw [MeasureTheory.lintegral_const, AddCircle.measure_univ]
        _ ≤ ∫⁻ x : AddCircle T, ∑ i : Fin n, (Metric.closedBall (s i) r).indicator 1 x := by
            refine MeasureTheory.lintegral_mono fun x => ?_
            have h : ∑ i : Fin n, (Metric.closedBall (s i) r).indicator (1 : AddCircle T → ℝ≥0∞) x
                = #{i | dist x (s i) ≤ r} := by
              classical
              rw [← sum_boole]
              refine sum_congr rfl fun i _ => ?_
              by_cases hi : dist x (s i) ≤ r <;> simp [Set.indicator_apply, hi]
            rw [h]
            exact_mod_cast hs x
        _ = ∑ i : Fin n, MeasureTheory.volume (Metric.closedBall (s i) r) := by
            rw [MeasureTheory.lintegral_finsetSum _ fun i _ =>
              measurable_one.indicator Metric.isClosed_closedBall.measurableSet]
            exact sum_congr rfl fun i _ =>
              MeasureTheory.lintegral_indicator_one Metric.isClosed_closedBall.measurableSet
        _ = n * ENNReal.ofReal (2 * r) := by
            simp only [AddCircle.volume_closedBall, min_eq_right hrT, sum_const, card_univ,
              Fintype.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    exact Nat.ceil_le.mpr ((div_le_iff₀ (by positivity)).mpr h1)

/-! ### The fewest sensors -/

variable {e T : ℝ}

theorem near_iff (hL : 0 < L) (d : ℝ) : e + L * d ≤ C ↔ d ≤ (C - e) / L := by
  rw [le_div_iff₀ (NNReal.coe_pos.mpr hL)]
  constructor <;> intro h <;> linarith

theorem reach_eq (hL : 0 < L) (hC : e < C) (t : ℝ) :
    t / (2 * ((C - e) / L)) = L * t / (2 * (C - e)) := by
  have h1 : (L : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hL).ne'
  have h2 : C - e ≠ 0 := (sub_pos.mpr hC).ne'
  field_simp

/-- **The fewest sensors on a line.** With up to `k` wrong sensors it takes exactly `2 * k + 1`
times as many as with none. -/
theorem isLeast_sensors_line (hT : 0 < T) (hL : 0 < L) (he : 0 ≤ e) (hC : e < C) (k : ℕ) :
    IsLeast {n | ∃ s : Fin n → Set.Icc (0 : ℝ) T, ∃ D, MapsWithin s L (fun _ => e) k C D}
      (⌈L * T / (2 * (C - e))⌉₊ * (2 * k + 1)) := by
  have h := isLeast_cover_line hT (div_pos (sub_pos.mpr hC) (NNReal.coe_pos.mpr hL)) (2 * k + 1)
  rw [reach_eq hL hC] at h
  simpa only [exists_mapsWithin_iff fun _ => he, near_iff hL] using h

/-- **The fewest sensors on a closed loop.** Evenly spaced sensors share the work, and the factor
`2 * k + 1` stands inside the rounding. -/
theorem isLeast_sensors_ring [Fact (0 < T)] (hL : 0 < L) (he : 0 ≤ e) (hC : e < C)
    (hCT : 2 * (C - e) ≤ L * T) (k : ℕ) :
    IsLeast {n | ∃ s : Fin n → AddCircle T, ∃ D, MapsWithin s L (fun _ => e) k C D}
      ⌈(2 * k + 1) * (L * T / (2 * (C - e)))⌉₊ := by
  have hL' := NNReal.coe_pos.mpr hL
  have h := isLeast_cover_ring (T := T) (div_pos (sub_pos.mpr hC) hL')
    (by rw [← mul_div_assoc, div_le_iff₀ hL']; linarith) (2 * k + 1)
  rw [mul_div_assoc, reach_eq hL hC] at h
  push_cast at h
  simpa only [exists_mapsWithin_iff fun _ => he, near_iff hL] using h

/-- **The accuracy of a single sensor is out of reach**: no finite number of sensors on a line gives
every value within `e`, even when none is wrong. -/
theorem no_sensors_line (hT : 0 < T) (hL : 0 < L) (he : 0 ≤ e) {n : ℕ}
    (s : Fin n → Set.Icc (0 : ℝ) T) : ¬ ∃ D, MapsWithin s L (fun _ => e) k e D := by
  rw [exists_mapsWithin_iff fun _ => he]
  intro h
  have hsurj : Function.Surjective s := by
    intro x
    obtain ⟨i, hi⟩ := card_pos.mp ((Nat.succ_pos _).trans_le (h x))
    have hi : e + L * dist x (s i) ≤ e := by simpa using hi
    have h0 : dist x (s i) ≤ 0 := by
      by_contra! hd
      have := mul_pos (NNReal.coe_pos.mpr hL) hd
      linarith
    exact ⟨i, (dist_le_zero.mp h0).symm⟩
  have : Finite (Set.Icc (0 : ℝ) T) := Finite.of_surjective s hsurj
  exact Set.Icc_infinite hT (Set.toFinite _)

end WaveLib.Recovery
