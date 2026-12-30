-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.Seed.NativeFourier

/-!
# Power, support and centroids on the native Fourier grid

Frequencies here are ordinary bin indices scaled by the spacing. No folding,
signed-frequency convention or real-signal symmetry is assumed. A support
bound only constrains active bins. Endpoint equalities remain valid even
when several indices have the same frequency (zero spacing).
-/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace WaveLib.Frequency

/-- W055. A sample of an ideal phasor has unit magnitude. -/
theorem phasor_norm (ω : ℝ) (n : ℕ) : ‖phasor ω n‖ = 1 := by
  rw [phasor, Complex.norm_exp]
  simp [Complex.mul_re]

theorem phasor_add (ω : ℝ) (a b : ℕ) :
    phasor ω (a + b) = phasor ω a * phasor ω b := by
  unfold phasor
  rw [Nat.cast_add, mul_add, Complex.exp_add]

theorem phasor_axes (ω : ℝ) (n : ℕ) : phasor 0 n = 1 ∧ phasor ω 0 = 1 := by
  simp [phasor]

end WaveLib.Frequency

namespace WaveLib.Spectrum

variable {N : ℕ}

/-- W067. Complex superposition for the unnormalized forward transform. -/
theorem dftBin_linear (a b : ℂ) (x y : Fin N → ℂ) (k : Fin N) :
    dftBin (fun i => a * x i + b * y i) k = a * dftBin x k + b * dftBin y k := by
  simp only [dftBin, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

theorem dftBin_sub (x y : Fin N → ℂ) (k : Fin N) :
    dftBin (fun i => x i - y i) k = dftBin x k - dftBin y k := by
  simp only [dftBin, sub_mul, Finset.sum_sub_distrib]

theorem dftBin_one (x : Fin 1 → ℂ) : dftBin x 0 = x 0 := by
  simp [dftBin, Frequency.phasor]

theorem dftBin_two_dc (x : Fin 2 → ℂ) : dftBin x 0 = x 0 + x 1 := by
  simp [dftBin, Fin.sum_univ_two, Frequency.phasor]

theorem dftBin_two_nyquist (x : Fin 2 → ℂ) : dftBin x 1 = x 0 - x 1 := by
  have hp : Frequency.phasor (-(2 * Real.pi * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ))) 1 = -1 := by
    unfold Frequency.phasor
    rw [← Complex.exp_neg_pi_mul_I]
    congr 1
    push_cast
    ring
  rw [dftBin, Fin.sum_univ_two]
  change x 0 * Frequency.phasor (-(2 * Real.pi * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ))) 0 +
    x 1 * Frequency.phasor (-(2 * Real.pi * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ))) 1 = _
  rw [hp, (Frequency.phasor_axes _ 0).2]
  rw [mul_one, mul_neg_one, sub_eq_add_neg]

/-- W069. Pointwise complex gains scale power by their squared modulus. -/
theorem binEnergy_mul (z w : ℂ) : binEnergy (z * w) = binEnergy z * binEnergy w := by
  simp only [binEnergy, norm_mul, mul_pow]

theorem binEnergy_nonneg (z : ℂ) : 0 ≤ binEnergy z := sq_nonneg _

theorem binEnergy_eq_zero_iff (z : ℂ) : binEnergy z = 0 ↔ z = 0 := by
  simp [binEnergy]

theorem binEnergy_complex_example : binEnergy ((1 + Complex.I) * 2) = 8 := by
  rw [binEnergy_mul]
  norm_num [binEnergy, Complex.sq_norm, Complex.normSq_apply]

theorem totalEnergy_pos_iff (X : Fin N → ℂ) :
    0 < ∑ k, binEnergy (X k) ↔ ∃ k, X k ≠ 0 := by
  rw [Finset.sum_pos_iff_of_nonneg (fun k _ => binEnergy_nonneg (X k))]
  have h : ∀ z : ℂ, 0 < binEnergy z ↔ z ≠ 0 := fun z => by
    rw [(binEnergy_nonneg z).lt_iff_ne', Ne, binEnergy_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, h]

variable {d lo hi : ℝ} {X : Fin N → ℂ}

/-- W070 refined to any enclosing frequency interval for the active bins. -/
theorem spectralCentroid_band (hE : 0 < ∑ k, binEnergy (X k))
    (band : ∀ k, X k ≠ 0 → d * (k.val : ℝ) ∈ Set.Icc lo hi) :
    spectralCentroid d X ∈ Set.Icc lo hi := by
  unfold spectralCentroid
  constructor
  · rw [le_div_iff₀ hE, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    by_cases h : X k = 0
    · simp [h, binEnergy]
    exact mul_le_mul_of_nonneg_right (band k h).1 (binEnergy_nonneg _)
  · rw [div_le_iff₀ hE, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    by_cases h : X k = 0
    · simp [h, binEnergy]
    exact mul_le_mul_of_nonneg_right (band k h).2 (binEnergy_nonneg _)

/-- The centroid hits a lower support bound exactly when all power sits there. -/
theorem spectralCentroid_eq_lower_iff (hE : 0 < ∑ k, binEnergy (X k))
    (hlo : ∀ k, X k ≠ 0 → lo ≤ d * (k.val : ℝ)) :
    spectralCentroid d X = lo ↔ ∀ k, X k ≠ 0 → d * (k.val : ℝ) = lo := by
  rw [spectralCentroid, div_eq_iff hE.ne', Finset.mul_sum, eq_comm]
  have h : ∀ k ∈ Finset.univ, lo * binEnergy (X k) ≤ d * (k.val : ℝ) * binEnergy (X k) := by
    intro k _
    by_cases hk : X k = 0
    · simp [hk, binEnergy]
    exact mul_le_mul_of_nonneg_right (hlo k hk) (binEnergy_nonneg _)
  rw [Finset.sum_eq_sum_iff_of_le h]
  constructor
  · intro e k hk
    exact mul_right_cancel₀ (mt (binEnergy_eq_zero_iff _).mp hk) (e k (Finset.mem_univ _)).symm
  intro e k _
  by_cases hk : X k = 0
  · simp [hk, binEnergy]
  rw [e k hk]

/-- The analogous sharp upper support certificate. -/
theorem spectralCentroid_eq_upper_iff (hE : 0 < ∑ k, binEnergy (X k))
    (hhi : ∀ k, X k ≠ 0 → d * (k.val : ℝ) ≤ hi) :
    spectralCentroid d X = hi ↔ ∀ k, X k ≠ 0 → d * (k.val : ℝ) = hi := by
  rw [spectralCentroid, div_eq_iff hE.ne', Finset.mul_sum]
  have h : ∀ k ∈ Finset.univ, d * (k.val : ℝ) * binEnergy (X k) ≤ hi * binEnergy (X k) := by
    intro k _
    by_cases hk : X k = 0
    · simp [hk, binEnergy]
    exact mul_le_mul_of_nonneg_right (hhi k hk) (binEnergy_nonneg _)
  rw [Finset.sum_eq_sum_iff_of_le h]
  constructor
  · intro e k hk
    exact mul_right_cancel₀ (mt (binEnergy_eq_zero_iff _).mp hk) (e k (Finset.mem_univ _))
  intro e k _
  by_cases hk : X k = 0
  · simp [hk, binEnergy]
  rw [e k hk]

/-- W070. Positive total energy already implies the grid is nonempty. -/
theorem spectralCentroid_bounds (hd : 0 ≤ d) (hE : 0 < ∑ k, binEnergy (X k)) :
    spectralCentroid d X ∈ Set.Icc 0 (((N : ℝ) - 1) * d) := by
  apply spectralCentroid_band hE
  intro k _
  refine ⟨mul_nonneg hd (Nat.cast_nonneg _), ?_⟩
  rw [mul_comm d]
  apply mul_le_mul_of_nonneg_right _ hd
  rw [le_sub_iff_add_le]
  exact_mod_cast (show k.val + 1 ≤ N from k.isLt)

theorem spectralCentroid_single (d : ℝ) (j : Fin N) (hj : X j ≠ 0)
    (hsingle : ∀ k, X k ≠ 0 → k = j) :
    spectralCentroid d X = d * (j.val : ℝ) := by
  have hE := (totalEnergy_pos_iff X).mpr ⟨j, hj⟩
  have h : ∀ k, X k ≠ 0 → d * (k.val : ℝ) = d * (j.val : ℝ) :=
    fun k hk => by rw [hsingle k hk]
  exact (spectralCentroid_eq_upper_iff hE (fun k hk => (h k hk).le)).mpr h

theorem spectralCentroid_two_equal (d : ℝ) :
    spectralCentroid d (fun _ : Fin 2 => 1) = d / 2 := by
  norm_num [spectralCentroid, Fin.sum_univ_two, binEnergy]

/-- Totalized division returns a value on these arrays, but neither meets W070. -/
theorem silent_and_empty (Y : Fin 0 → ℂ) :
    (¬ 0 < ∑ _k : Fin N, binEnergy 0) ∧ (¬ 0 < ∑ k, binEnergy (Y k)) := by
  simp [binEnergy]

end WaveLib.Spectrum
