-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.Seed.EnergyBounds

/-!
# Exact sparse measurements and noisy ambiguity

A real linear sensor observes an unknown vector with at most s nonzero samples.
The decoder may be nonlinear. Exactly min N (2s) scalar readings suffice, using
the first power moments at the sample indices. The construction is algebraic.
It gives no conditioning guarantee for a numerical Vandermonde system.

For any sensor with a restricted lower energy bound, the diameter of the
consistent sparse signals has an equivalent certificate with a sharp factor four.
-/

@[expose] public section
noncomputable section
namespace WaveLib.SparseRecovery
open Metrics

variable {N M s t : ℕ}

def Sparse (s : ℕ) (x : Fin N → ℝ) : Prop :=
  ∃ u : Finset (Fin N), u.card ≤ s ∧ ∀ i, i ∉ u → x i = 0

def Recovers (A : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ)) (s : ℕ) : Prop :=
  ∃ D : (Fin M → ℝ) → (Fin N → ℝ), ∀ x, Sparse s x → D (A x) = x

theorem Sparse.sub {x y : Fin N → ℝ} (hx : Sparse s x) (hy : Sparse t y) :
    Sparse (s + t) (x - y) := by
  obtain ⟨u, hu, hxu⟩ := hx
  obtain ⟨v, hv, hyv⟩ := hy
  refine ⟨u ∪ v, (Finset.card_union_le _ _).trans (Nat.add_le_add hu hv), ?_⟩
  intro i hi
  rw [Pi.sub_apply, hxu i (fun h => hi (Finset.mem_union_left _ h)),
    hyv i (fun h => hi (Finset.mem_union_right _ h)), sub_zero]

/-- The difference set is exact, even when the two sparsity budgets differ. -/
theorem sparse_difference_iff (z : Fin N → ℝ) (s t : ℕ) :
    Sparse (s + t) z ↔ ∃ x y, Sparse s x ∧ Sparse t y ∧ x - y = z := by
  constructor
  · rintro ⟨u, hu, hz⟩
    obtain ⟨v, hv, hc⟩ := Finset.exists_subset_card_eq (min_le_right s u.card)
    let x : Fin N → ℝ := fun i => if i ∈ v then z i else 0
    refine ⟨x, x - z, ⟨v, hc.le.trans (min_le_left _ _), ?_⟩, ⟨u \ v, ?_, ?_⟩, ?_⟩
    · intro i hi
      simp [x, hi]
    · rw [Finset.card_sdiff_of_subset hv, hc]
      omega
    · intro i hi
      by_cases h : i ∈ v
      · simp [x, h]
      have hn : i ∉ u := fun hm => hi (Finset.mem_sdiff.mpr ⟨hm, h⟩)
      simp [x, h, hz i hn]
    · exact sub_sub_cancel x z
  · rintro ⟨x, y, hx, hy, rfl⟩
    exact hx.sub hy

theorem recovers_iff_injective (A : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ)) (s : ℕ) :
    Recovers A s ↔ ∀ x y, Sparse s x → Sparse s y → A x = A y → x = y := by
  constructor
  · rintro ⟨D, hD⟩ x y hx hy he
    exact (hD x hx).symm.trans ((congrArg D he).trans (hD y hy))
  · intro h
    have total : ∀ u, ∃ x, ∀ z, Sparse s z → A z = u → x = z := by
      intro u
      by_cases hu : ∃ z, Sparse s z ∧ A z = u
      · obtain ⟨x, hx, he⟩ := hu
        exact ⟨x, fun z hz hau => h x z hx hz (he.trans hau.symm)⟩
      · exact ⟨0, fun z hz he => (hu ⟨z, hz, he⟩).elim⟩
    exact ⟨fun u => Classical.choose (total u),
      fun x hx => Classical.choose_spec (total (A x)) x hx rfl⟩

/-- A nonzero null vector supported on at most 2s coordinates is the full obstruction. -/
theorem recovers_iff_kernel (A : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ)) (s : ℕ) :
    Recovers A s ↔ ∀ z, Sparse (2 * s) z → A z = 0 → z = 0 := by
  rw [recovers_iff_injective, two_mul]
  constructor
  · intro h z hz he
    obtain ⟨x, y, hx, hy, rfl⟩ := (sparse_difference_iff z s s).mp hz
    rw [map_sub, sub_eq_zero] at he
    exact sub_eq_zero.mpr (h x y hx hy he)
  · intro h x y hx hy he
    exact sub_eq_zero.mp (h (x - y) (hx.sub hy) (by rw [map_sub, he, sub_self]))

theorem collision_iff (A : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ)) (s : ℕ) :
    (∃ x y, Sparse s x ∧ Sparse s y ∧ A x = A y ∧ x ≠ y) ↔
      ∃ z, Sparse (2 * s) z ∧ A z = 0 ∧ z ≠ 0 := by
  rw [two_mul]
  constructor
  · rintro ⟨x, y, hx, hy, he, hn⟩
    exact ⟨x - y, hx.sub hy, by rw [map_sub, he, sub_self], sub_ne_zero.mpr hn⟩
  · rintro ⟨z, hz, he, hn⟩
    obtain ⟨x, y, hx, hy, rfl⟩ := (sparse_difference_iff z s s).mp hz
    rw [map_sub, sub_eq_zero] at he
    exact ⟨x, y, hx, hy, he, sub_ne_zero.mp hn⟩

/-- Extend amplitudes on a prescribed support by zero. -/
def embed (u : Finset (Fin N)) : (↥u → ℝ) →ₗ[ℝ] (Fin N → ℝ) where
  toFun x i := if h : i ∈ u then x ⟨i, h⟩ else 0
  map_add' x y := by
    funext i
    by_cases h : i ∈ u <;> simp [h]
  map_smul' c x := by
    funext i
    by_cases h : i ∈ u <;> simp [h]

theorem embed_injective (u : Finset (Fin N)) : Function.Injective (embed u) := by
  intro x y h
  funext i
  have hi := congrFun h i.val
  change (if h : i.val ∈ u then x ⟨i.val, h⟩ else 0) =
    (if h : i.val ∈ u then y ⟨i.val, h⟩ else 0) at hi
  rw [dite_eq_left i.property, dite_eq_left i.property] at hi
  exact hi

/-- Each support of size at most 2s forces an injective linear restriction. -/
theorem support_bound {A : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ)} (h : Recovers A s)
    (u : Finset (Fin N)) (hu : u.card ≤ 2 * s) : u.card ≤ M := by
  have inj : Function.Injective (A.comp (embed u)) := by
    intro x y he
    change A (embed u x) = A (embed u y) at he
    apply embed_injective u
    apply sub_eq_zero.mp
    apply (recovers_iff_kernel A s).mp h
    · refine ⟨u, hu, fun i hi => ?_⟩
      simp [embed, hi]
    · rw [map_sub, he, sub_self]
  have hd := LinearMap.finrank_le_finrank_of_injective inj
  simpa only [Module.finrank_pi, Fintype.card_fin, Fintype.card_coe] using hd

theorem measurement_lower_bound {A : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ)} (h : Recovers A s) :
    min N (2 * s) ≤ M := by
  have hn : min N (2 * s) ≤ (Finset.univ : Finset (Fin N)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact min_le_left _ _
  obtain ⟨u, _, hu⟩ := Finset.exists_subset_card_eq hn
  exact hu.ge.trans (support_bound h u (hu.le.trans (min_le_right _ _)))

/-- The k-th reading weights sample i by i^k, starting with the DC sum. -/
def moments (N M : ℕ) : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ) where
  toFun x k := ∑ i, x i * (i.val : ℝ) ^ k.val
  map_add' x y := by
    funext k
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    funext k
    change (∑ i : Fin N, c * x i * (i.val : ℝ) ^ k.val) =
      c * ∑ i : Fin N, x i * (i.val : ℝ) ^ k.val
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

/-- Multiply the trace by (j - i) to eliminate one support point at a time.
Each elimination uses exactly one additional moment. -/
theorem moments_vanish (u : Finset (Fin N)) (x : Fin N → ℝ)
    (hs : ∀ i, i ∉ u → x i = 0)
    (hm : ∀ k : ℕ, k < u.card → (∑ j, x j * (j.val : ℝ) ^ k) = 0) :
    x = 0 := by
  induction u using Finset.induction_on generalizing x with
  | empty =>
    funext i
    exact hs i (Finset.notMem_empty i)
  | @insert i u hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hm
    let y : Fin N → ℝ := fun j => x j * ((j.val : ℝ) - i.val)
    have hy : y = 0 := by
      apply ih y
      · intro j hj
        by_cases he : j = i
        · subst j
          simp [y]
        · have hji : j ∉ insert i u := by simp [he, hj]
          simp [y, hs j hji]
      · intro k hk
        calc
          _ = (∑ j, x j * (j.val : ℝ) ^ (k + 1)) -
              (i.val : ℝ) * (∑ j, x j * (j.val : ℝ) ^ k) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro j _
            unfold y
            rw [pow_succ]
            ring
          _ = 0 := by rw [hm (k + 1) (by omega), hm k (by omega), mul_zero, sub_zero]
    have other : ∀ j, j ≠ i → x j = 0 := by
      intro j hji
      have hn : (j.val : ℝ) ≠ i.val := fun e => hji (Fin.ext (Nat.cast_injective e))
      have he : x j * ((j.val : ℝ) - i.val) = 0 := congrFun hy j
      exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hn)
    have hsum : (∑ j, x j) = 0 := by simpa using hm 0 (by omega)
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hj => other j hj)] at hsum
    funext j
    by_cases hj : j = i
    · subst j
      exact hsum
    · exact other j hj

/-- A concrete sensor attains the dimension obstruction, including s = 0
and the dense regime where the count saturates at N. -/
theorem moments_recover_iff (N M s : ℕ) :
    Recovers (moments N M) s ↔ min N (2 * s) ≤ M := by
  refine ⟨measurement_lower_bound, ?_⟩
  intro h
  apply (recovers_iff_kernel _ _).mpr
  rintro x ⟨u, hu, hx⟩ he
  have hn : u.card ≤ N := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ u
  have hm := (le_min hn hu).trans h
  apply moments_vanish u x hx
  intro k hk
  exact congrFun he ⟨k, hk.trans_le hm⟩

theorem measurement_count_iff (N M s : ℕ) :
    (∃ A : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ), Recovers A s) ↔ min N (2 * s) ≤ M := by
  constructor
  · rintro ⟨A, h⟩
    exact measurement_lower_bound h
  · intro h
    exact ⟨moments N M, (moments_recover_iff N M s).mpr h⟩

/-- Restricted inverse energy gain. -/
def Stable (A : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ)) (s : ℕ) (K : ℝ) : Prop :=
  ∀ z, Sparse (2 * s) z → sampleEnergy z ≤ K * sampleEnergy (A z)

theorem stable_iff_pairs (A : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ)) (s : ℕ) (K : ℝ) :
    Stable A s K ↔ ∀ x y, Sparse s x → Sparse s y →
      sampleEnergy (x - y) ≤ K * sampleEnergy (A x - A y) := by
  unfold Stable
  rw [two_mul]
  constructor
  · intro h x y hx hy
    rw [← map_sub]
    exact h _ (hx.sub hy)
  · intro h z hz
    obtain ⟨x, y, hx, hy, rfl⟩ := (sparse_difference_iff z s s).mp hz
    rw [map_sub]
    exact h x y hx hy

theorem Stable.recovers {A : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ)} {K : ℝ}
    (h : Stable A s K) : Recovers A s := by
  apply (recovers_iff_kernel _ _).mpr
  intro z hz he
  have ht := h z hz
  rw [he, show sampleEnergy (0 : Fin M → ℝ) = 0 from
    (sampleEnergy_eq_zero_iff _).mpr fun _ => rfl, mul_zero] at ht
  exact funext ((sampleEnergy_eq_zero_iff _).mp (ht.antisymm (sampleEnergy_nonneg _)))

theorem difference_energy (x y u : Fin M → ℝ) :
    sampleEnergy (x - y) ≤ 2 * (sampleEnergy (x - u) + sampleEnergy (y - u)) := by
  unfold sampleEnergy
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simp only [Pi.sub_apply]
  nlinarith [sq_nonneg (x i + y i - 2 * u i)]

/-- Every pair of feasible reconstructions of the same noisy observation
is close exactly when the restricted inverse energy gain is controlled.
The midpoint observation witnesses the converse with no slack. -/
theorem stable_iff_noisy_diameter (A : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ)) (s : ℕ)
    (K : ℝ) (hK : 0 ≤ K) :
    Stable A s K ↔ ∀ x y, Sparse s x → Sparse s y → ∀ (u : Fin M → ℝ) (ε : ℝ),
      sampleEnergy (A x - u) ≤ ε → sampleEnergy (A y - u) ≤ ε →
      sampleEnergy (x - y) ≤ 4 * K * ε := by
  rw [stable_iff_pairs]
  constructor
  · intro h x y hx hy u ε hxε hyε
    have hb : sampleEnergy (A x - A y) ≤ 4 * ε := by
      linarith only [difference_energy (A x) (A y) u, hxε, hyε]
    exact (h x y hx hy).trans ((mul_le_mul_of_nonneg_left hb hK).trans_eq (by ring))
  · intro h x y hx hy
    let u : Fin M → ℝ := fun i => (A x i + A y i) / 2
    have hx' : sampleEnergy (A x - u) = sampleEnergy (A x - A y) / 4 := by
      unfold sampleEnergy
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.sub_apply, u]
      ring
    have hy' : sampleEnergy (A y - u) = sampleEnergy (A x - A y) / 4 := by
      unfold sampleEnergy
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.sub_apply, u]
      ring
    exact (h x y hx hy u _ hx'.le hy'.le).trans_eq (by ring)

theorem two_of_three :
    Recovers (moments 3 2) 1 ∧ ¬ ∃ A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ), Recovers A 1 := by
  rw [moments_recover_iff, measurement_count_iff]
  decide

theorem empty_and_dense :
    Recovers (moments 7 0) 0 ∧ Recovers (moments 3 3) 2 ∧ ¬ Recovers (moments 3 2) 2 := by
  simp only [moments_recover_iff]
  decide

/-- Unit identity sensor, opposite unit signals, common zero observation. -/
theorem diameter_attained :
    sampleEnergy (fun _ : Fin 1 => (1 : ℝ)) = 1 ∧
      sampleEnergy (fun _ : Fin 1 => (-1 : ℝ)) = 1 ∧
      sampleEnergy ((fun _ : Fin 1 => (1 : ℝ)) - (fun _ => -1)) = 4 := by
  norm_num [sampleEnergy]

end WaveLib.SparseRecovery
