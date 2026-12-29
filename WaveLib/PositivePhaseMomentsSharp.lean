-- SPDX-License-Identifier: 0BSD
module
public import WaveLib.PositivePhaseMoments
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section
open scoped BigOperators ComplexConjugate
namespace WaveLib.PositivePhaseMoments

private theorem geom_vanish {ζ : ℂ} {k j : ℕ}
    (hζ : IsPrimitiveRoot ζ k) (hj : 0 < j) (hjk : j < k) :
    (∑ i ∈ Finset.range k, (ζ ^ j) ^ i) = 0 := by
  have h := geom_sum_mul (ζ ^ j) k
  have hp : (ζ ^ j) ^ k = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  rw [hp, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right
    (sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt hj.ne' hjk))

/-- Uniformly weighted regular polygon rotated by a nonzero unit phase. -/
def polygon (k : ℕ) (ζ ρ : ℂ) : Finset ℂ :=
  (Finset.range k).image (fun i => ζ ^ i * ρ)

private theorem polygon_moment {k : ℕ} {ζ ρ : ℂ}
    (hζ : IsPrimitiveRoot ζ k) (hρ : ρ ≠ 0) (j : ℕ) :
    moment (polygon k ζ ρ) (fun _ => 1) j =
      (∑ i ∈ Finset.range k, (ζ ^ j) ^ i) * ρ ^ j := by
  classical
  unfold moment polygon
  rw [Finset.sum_image (hζ.injOn_pow_mul hρ), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Complex.ofReal_one, one_mul, mul_pow, ← pow_mul]
  rw [Nat.mul_comm i j]

/-- Fewer than k+1 samples do not identify positive k-atom measures in general.
Two regular k-gons, rotated by a primitive 2k-th root, have identical moments
0..k-1 but differ at k. All masses are 1 (or normalize both by 1/k). -/
theorem sharp_sample_count (k : ℕ) (hk : 0 < k) :
    ∃ t u : Finset ℂ, t.card = k ∧ u.card = k ∧
      (∀ z ∈ t, Complex.normSq z = 1) ∧
      (∀ z ∈ u, Complex.normSq z = 1) ∧
      (∀ j < k, moment t (fun _ => 1) j = moment u (fun _ => 1) j) ∧
      moment t (fun _ => 1) k ≠ moment u (fun _ => 1) k := by
  classical
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (k : ℂ))
  let ρ := Complex.exp (2 * Real.pi * Complex.I / ((2*k : ℕ) : ℂ))
  have hζ : IsPrimitiveRoot ζ k := Complex.isPrimitiveRoot_exp k hk.ne'
  have hρ : IsPrimitiveRoot ρ (2*k) := Complex.isPrimitiveRoot_exp _ (by omega)
  have hρne : ρ ≠ 0 := Complex.exp_ne_zero _
  have hζunit : Complex.normSq ζ = 1 := by
    rw [Complex.normSq_eq_norm_sq, hζ.norm'_eq_one hk.ne', one_pow]
  have hρunit : Complex.normSq ρ = 1 := by
    rw [Complex.normSq_eq_norm_sq, hρ.norm'_eq_one (by omega), one_pow]
  have hρk : ρ ^ k ≠ 1 :=
    hρ.pow_ne_one_of_pos_of_lt hk.ne' (by omega)
  refine ⟨polygon k ζ 1, polygon k ζ ρ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold polygon
    rw [Finset.card_image_of_injOn (hζ.injOn_pow_mul one_ne_zero), Finset.card_range]
  · unfold polygon
    rw [Finset.card_image_of_injOn (hζ.injOn_pow_mul hρne), Finset.card_range]
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    simp [map_mul, map_pow, hζunit]
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    simp [map_mul, map_pow, hζunit, hρunit]
  · intro j hj
    rw [polygon_moment hζ one_ne_zero, polygon_moment hζ hρne]
    by_cases hzero : j = 0
    · subst j
      simp
    · rw [geom_vanish hζ (Nat.pos_of_ne_zero hzero) hj, zero_mul, zero_mul]
  · rw [polygon_moment hζ one_ne_zero, polygon_moment hζ hρne]
    simp only [hζ.pow_eq_one, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    intro he
    have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    exact hρk (mul_left_cancel₀ hkC (by simpa using he.symm))

/-- Even the common damping radius can be ambiguous with only samples
0..k−1: the unit mass k-gon has zero moments of orders 1,…,k−1. The two
radii can be any distinct positive radii, not just two rotations. -/
theorem sharp_radius_ambiguity (k : ℕ) (hk : 0 < k) (r R : ℝ) :
    ∃ t : Finset ℂ, t.card = k ∧
      (∀ z ∈ t, Complex.normSq z = 1) ∧
      (∀ j < k, (r : ℂ)^j * moment t (fun _ => 1) j =
        (R : ℂ)^j * moment t (fun _ => 1) j) := by
  classical
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (k : ℂ))
  have hζ : IsPrimitiveRoot ζ k := Complex.isPrimitiveRoot_exp k hk.ne'
  have hζunit : Complex.normSq ζ = 1 := by
    rw [Complex.normSq_eq_norm_sq, hζ.norm'_eq_one hk.ne', one_pow]
  refine ⟨polygon k ζ 1, ?_, ?_, ?_⟩
  · unfold polygon
    rw [Finset.card_image_of_injOn (hζ.injOn_pow_mul one_ne_zero), Finset.card_range]
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    simp [map_mul, map_pow, hζunit]
  · intro j hj
    rw [polygon_moment hζ one_ne_zero]
    by_cases hz : j = 0
    · subst j
      simp
    · rw [geom_vanish hζ (Nat.pos_of_ne_zero hz) hj, zero_mul, mul_zero, mul_zero]

end WaveLib.PositivePhaseMoments
