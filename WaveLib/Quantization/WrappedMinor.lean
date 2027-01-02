-- SPDX-License-Identifier: 0BSD
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Fixed-point products that wrap around: a nonzero minor is never small

A matrix computed in fixed point carries two errors that are small in different senses. Rounding
to `b` fractional bits is small as a real number. Wrapping around modulo `2 ^ q` changes entries
by multiples of `2 ^ q`, which is small only in the 2-adic sense. Write the computed matrix as
`M = Z + G`, where `Z` has entries in `2⁻ᵇ ℤ` and rank at most `R` (for example, a product through
an inner dimension `R`), and `G` has entries in `2 ^ q ℤ`.

* `two_pow_le_abs_det`: if `det M ≠ 0` then `2 ^ (q (s - R)) ≤ 2 ^ (b R) |det M|` for `s × s`
  matrices. Expand the determinant row by row into a `Z` part and a `G` part. A term with more
  than `R` rows from `Z` vanishes, and every other term is an integer multiple of
  `2 ^ (q (s - R) - b R)`. So 2-adic smallness of the wrap-around becomes real largeness of the
  minor.
* `two_pow_le_abs_det_attained`: `2⁻ᵇ` on `R` diagonal places and `2 ^ q` on the other `s - R`
  attains the bound, so it cannot be improved for any `b`, `q`, `R`, `s`.
* `rank_eq_card_of_add_eq_one` and `mul_sub_le_of_add_eq_one`: with no real error, the bound is
  far from the truth. If `Z + G = 1` with `q ≥ 1`, then `Z = 1 - G` is an integer matrix with
  odd determinant, so `Z` has full rank `s`, while the minor bound gives only `q (s - R) ≤ b R`.

The minor bound is the finite, exact step inside the two-error rank bound of OpenAI's arithmetic
tensor geometry preprint (section "A rank bound with two errors"), which then adds a real error
`E` and Hadamard's inequality. That combination, and the claims built on it, are not assumed
here.
-/

@[expose] public section

open Matrix Finset Module

namespace WaveLib.WrappedMinor

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Rows taken from `Z` on a set `T` can be independent only if `T` has at most `rank Z`
elements. -/
theorem card_le_rank_of_linearIndependent (Z G : Matrix n n ℝ) (T : Finset n)
    (h : LinearIndependent ℝ (Matrix.row (T.piecewise Z G : Matrix n n ℝ))) : T.card ≤ Z.rank := by
  have h' : LinearIndependent ℝ (fun i : T => Z i) := by
    have := h.comp ((↑) : T → n) Subtype.val_injective
    convert this using 1
    funext i
    exact (Finset.piecewise_eq_of_mem _ _ _ i.2).symm
  have hcard := linearIndependent_iff_card_eq_finrank_span.mp h'
  rw [Fintype.card_coe] at hcard
  rw [hcard, Z.rank_eq_finrank_span_row]
  refine Submodule.finrank_mono (Submodule.span_mono ?_)
  rintro _ ⟨i, rfl⟩
  exact ⟨i, rfl⟩

/-- **Wrapped fixed-point products have large nonzero minors.** If `Z = 2⁻ᵇ A` has rank at most
`R` and `G = 2 ^ q B` with `A`, `B` integer matrices, then a nonzero `det (Z + G)` satisfies
`2 ^ (q (s - R)) ≤ 2 ^ (b R) |det (Z + G)|`. -/
theorem two_pow_le_abs_det (A B : Matrix n n ℤ) (b q R : ℕ)
    (hR : (A.map (Int.cast : ℤ → ℝ)).rank ≤ R)
    (h : det ((2 ^ b : ℝ)⁻¹ • A.map (Int.cast : ℤ → ℝ) + (2 ^ q : ℝ) • B.map Int.cast) ≠ 0) :
    (2 : ℝ) ^ (q * (Fintype.card n - R)) ≤ 2 ^ (b * R) *
      |det ((2 ^ b : ℝ)⁻¹ • A.map (Int.cast : ℤ → ℝ) + (2 ^ q : ℝ) • B.map Int.cast)| := by
  set A' := A.map (Int.cast : ℤ → ℝ) with hA'
  set B' := B.map (Int.cast : ℤ → ℝ) with hB'
  set c : ℝ := (2 ^ b : ℝ)⁻¹ with hc
  set d : ℝ := (2 ^ q : ℝ) with hd
  have hterm : ∀ T : Finset n, ∃ N : ℤ, (2 : ℝ) ^ (b * R) *
      det (T.piecewise (c • A') (d • B') : Matrix n n ℝ) =
        2 ^ (q * (Fintype.card n - R)) * N := by
    intro T
    have hrow : (T.piecewise (c • A') (d • B') : Matrix n n ℝ) =
        fun i => T.piecewise (fun _ => c) (fun _ => d) i • T.piecewise A' B' i := by
      funext i j
      by_cases hi : i ∈ T <;> simp [Finset.piecewise, hi]
    have hdet : det (T.piecewise (c • A') (d • B') : Matrix n n ℝ) =
        (∏ i, T.piecewise (fun _ => c) (fun _ => d) i) *
          det (T.piecewise A' B' : Matrix n n ℝ) := by
      rw [hrow]
      exact detRowAlternating.map_smul_univ _ _
    have hprod : ∏ i, T.piecewise (fun _ => c) (fun _ => d) i =
        c ^ T.card * d ^ (Fintype.card n - T.card) := by
      rw [Finset.prod_piecewise, Finset.univ_inter, Finset.prod_const, Finset.prod_const,
        Finset.card_univ_sdiff]
    by_cases hT : T.card ≤ R
    · have hint : det (T.piecewise A' B' : Matrix n n ℝ) =
          Int.castRingHom ℝ (Matrix.det (T.piecewise A B : Matrix n n ℤ)) := by
        have hmap : (T.piecewise A' B' : Matrix n n ℝ) =
            (Int.castRingHom ℝ).mapMatrix (T.piecewise A B : Matrix n n ℤ) := by
          funext i j
          by_cases hi : i ∈ T <;>
            simp [Finset.piecewise, hi, hA', hB', RingHom.mapMatrix_apply, Matrix.map_apply]
        exact (congrArg Matrix.det hmap).trans (RingHom.map_det _ _).symm
      refine ⟨2 ^ (b * (R - T.card) + q * ((Fintype.card n - T.card) -
        (Fintype.card n - R))) * Matrix.det (T.piecewise A B : Matrix n n ℤ), ?_⟩
      rw [hdet, hprod, hint, eq_intCast]
      push_cast
      have hk : T.card ≤ Fintype.card n := Finset.card_le_univ T
      obtain ⟨r, hr⟩ : ∃ r, R = T.card + r := ⟨R - T.card, by omega⟩
      obtain ⟨t, ht⟩ : ∃ t, Fintype.card n - T.card = (Fintype.card n - R) + t :=
        ⟨(Fintype.card n - T.card) - (Fintype.card n - R), by omega⟩
      rw [ht, show R - T.card = r by omega, Nat.add_sub_cancel_left,
        show b * R = b * T.card + b * r by rw [hr, mul_add], hc, hd]
      simp only [pow_add, pow_mul, inv_pow]
      field_simp
    · have h0 : det (T.piecewise A' B' : Matrix n n ℝ) = 0 := by
        by_contra hne
        exact hT ((card_le_rank_of_linearIndependent A' B' T
          (linearIndependent_rows_of_det_ne_zero hne)).trans hR)
      exact ⟨0, by rw [hdet, h0]; simp⟩
  have hsum : det (c • A' + d • B') =
      ∑ T : Finset n, det (T.piecewise (c • A') (d • B') : Matrix n n ℝ) :=
    detRowAlternating.map_add_univ _ _
  obtain ⟨N, hN⟩ : ∃ N : ℤ, (2 : ℝ) ^ (b * R) * det (c • A' + d • B') =
      2 ^ (q * (Fintype.card n - R)) * N := by
    rw [hsum, Finset.mul_sum]
    exact Finset.sum_induction _
      (fun x : ℝ => ∃ N : ℤ, x = (2 : ℝ) ^ (q * (Fintype.card n - R)) * (N : ℝ))
      (fun x y ⟨N, hN⟩ ⟨M, hM⟩ => ⟨N + M, by rw [hN, hM]; push_cast; ring⟩)
      ⟨0, by simp⟩ (fun T _ => hterm T)
  have hN0 : N ≠ 0 := by
    rintro rfl
    apply h
    have h0 : (2 : ℝ) ^ (b * R) * det (c • A' + d • B') = 0 := by rw [hN]; simp
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ two_ne_zero)
  have h1 : (1 : ℝ) ≤ |(N : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hN0
  calc (2 : ℝ) ^ (q * (Fintype.card n - R)) = 2 ^ (q * (Fintype.card n - R)) * 1 :=
        (mul_one _).symm
    _ ≤ 2 ^ (q * (Fintype.card n - R)) * |(N : ℝ)| :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = |2 ^ (b * R) * det (c • A' + d • B')| := by
        rw [hN, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (q * (Fintype.card n - R)))]
    _ = 2 ^ (b * R) * |det (c • A' + d • B')| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (b * R))]

/-- The sites where the diagonal example puts `1`. -/
theorem card_left (R k : ℕ) :
    Fintype.card {i : Fin R ⊕ Fin k // Sum.elim (fun _ : Fin R => (1 : ℝ)) (fun _ : Fin k => 0) i ≠ 0} = R := by
  rw [Fintype.card_congr (β := Fin R)
    { toFun := fun x => match x with
        | ⟨Sum.inl a, _⟩ => a
        | ⟨Sum.inr _, h⟩ => absurd rfl h
      invFun := fun a => ⟨Sum.inl a, one_ne_zero⟩
      left_inv := by
        rintro ⟨_ | _, h⟩
        · rfl
        · exact absurd rfl h
      right_inv := fun _ => rfl }, Fintype.card_fin]

/-- **The bound is attained.** `2⁻ᵇ` on `R` diagonal places and `2 ^ q` on `k` others: rank `R`,
and `2 ^ (q k) = 2 ^ (b R) |det|`. -/
theorem two_pow_le_abs_det_attained (b q R k : ℕ) :
    ∃ A B : Matrix (Fin R ⊕ Fin k) (Fin R ⊕ Fin k) ℤ, (A.map (Int.cast : ℤ → ℝ)).rank = R ∧
      (2 : ℝ) ^ (q * (Fintype.card (Fin R ⊕ Fin k) - R)) = 2 ^ (b * R) *
        |det ((2 ^ b : ℝ)⁻¹ • A.map (Int.cast : ℤ → ℝ) + (2 ^ q : ℝ) • B.map Int.cast)| := by
  refine ⟨diagonal (Sum.elim (fun _ : Fin R => (1 : ℤ)) (fun _ : Fin k => 0)),
    diagonal (Sum.elim (fun _ : Fin R => (0 : ℤ)) (fun _ : Fin k => 1)), ?_, ?_⟩
  · have : (diagonal (Sum.elim (fun _ : Fin R => (1 : ℤ)) (fun _ : Fin k => 0))).map (Int.cast : ℤ → ℝ) =
        diagonal (Sum.elim (fun _ : Fin R => (1 : ℝ)) (fun _ : Fin k => 0)) := by
      ext i j
      by_cases h : i = j
      · subst h
        rcases i with a | a <;> simp
      · simp [Matrix.diagonal_apply_ne _ h]
    rw [this, rank_diagonal, card_left]
  · have hM : (2 ^ b : ℝ)⁻¹ •
          (diagonal (Sum.elim (fun _ : Fin R => (1 : ℤ)) (fun _ : Fin k => 0))).map (Int.cast : ℤ → ℝ) +
        (2 ^ q : ℝ) • (diagonal (Sum.elim (fun _ : Fin R => (0 : ℤ)) (fun _ : Fin k => 1))).map Int.cast =
        diagonal (Sum.elim (fun _ : Fin R => ((2 : ℝ) ^ b)⁻¹) (fun _ : Fin k => (2 : ℝ) ^ q)) := by
      ext i j
      by_cases h : i = j
      · subst h
        rcases i with a | a <;> simp
      · simp [Matrix.diagonal_apply_ne _ h]
    rw [hM, det_diagonal, Fintype.prod_sum_type, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin, Nat.add_sub_cancel_left]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [abs_of_pos (by positivity)]
    simp only [pow_mul, inv_pow]
    field_simp

/-- **With no real error the rank is full.** If `2⁻ᵇ A + 2 ^ q B = 1` with `q ≥ 1`, then
`2⁻ᵇ A = 1 - 2 ^ q B` has odd determinant, so it has full rank. -/
theorem rank_eq_card_of_add_eq_one (A B : Matrix n n ℤ) (b q : ℕ) (hq : 1 ≤ q)
    (h : (2 ^ b : ℝ)⁻¹ • A.map (Int.cast : ℤ → ℝ) + (2 ^ q : ℝ) • B.map Int.cast = 1) :
    ((2 ^ b : ℝ)⁻¹ • A.map (Int.cast : ℤ → ℝ)).rank = Fintype.card n := by
  set M : Matrix n n ℤ := 1 - (2 ^ q : ℤ) • B with hM
  have hZ : (2 ^ b : ℝ)⁻¹ • A.map (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix M := by
    rw [eq_sub_of_add_eq h]
    ext i j
    simp only [hM, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split_ifs <;> simp
  have hD : M.det ≠ 0 := by
    intro h0
    have h1 := (Int.castRingHom (ZMod 2)).map_det M
    have h2z : (2 : ZMod 2) = 0 := by decide
    have h2 : (Int.castRingHom (ZMod 2)).mapMatrix M = 1 := by
      obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
      ext i j
      simp only [hM, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      split_ifs <;> simp [pow_succ, h2z]
    rw [h0, h2, det_one, map_zero] at h1
    exact absurd h1 (by decide)
  rw [hZ]
  refine rank_of_isUnit _ ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ?_))
  rw [← RingHom.map_det]
  exact (Int.cast_ne_zero).mpr hD

/-- What the minor bound alone gives in the same situation: only `q (s - R) ≤ b R`, that is
`R ≥ q s / (q + b)`, below the true rank `s` whenever `b ≥ 1`. -/
theorem mul_sub_le_of_add_eq_one (A B : Matrix n n ℤ) (b q R : ℕ)
    (hR : (A.map (Int.cast : ℤ → ℝ)).rank ≤ R)
    (h : (2 ^ b : ℝ)⁻¹ • A.map (Int.cast : ℤ → ℝ) + (2 ^ q : ℝ) • B.map Int.cast = 1) :
    q * (Fintype.card n - R) ≤ b * R := by
  have := two_pow_le_abs_det A B b q R hR (by rw [h, det_one]; exact one_ne_zero)
  rw [h, det_one, abs_one, mul_one] at this
  exact (pow_le_pow_iff_right₀ one_lt_two).mp this

/-- **Exact lifting with no real error.** If `Y` has odd determinant and `2⁻ᵇ A + 2 ^ q B = Y`
with `q ≥ 1`, then `2⁻ᵇ A` is nonsingular: reduction mod 2 sees `Y` through the integer
matrix `2⁻ᵇ A = Y - 2 ^ q B`. -/
theorem det_ne_zero_of_add_eq (Y A B : Matrix n n ℤ) (b q : ℕ) (hq : 1 ≤ q)
    (hY : ((Int.castRingHom (ZMod 2)).mapMatrix Y).det ≠ 0)
    (h : (2 ^ b : ℝ)⁻¹ • A.map (Int.cast : ℤ → ℝ) + (2 ^ q : ℝ) • B.map Int.cast =
      Y.map Int.cast) :
    det ((2 ^ b : ℝ)⁻¹ • A.map (Int.cast : ℤ → ℝ)) ≠ 0 := by
  set M : Matrix n n ℤ := Y - (2 ^ q : ℤ) • B with hM
  have hZ : (2 ^ b : ℝ)⁻¹ • A.map (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix M := by
    rw [eq_sub_of_add_eq h]
    ext i j
    simp only [hM, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have h2z : (2 : ZMod 2) = 0 := by decide
  have h2 : (Int.castRingHom (ZMod 2)).mapMatrix M = (Int.castRingHom (ZMod 2)).mapMatrix Y := by
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    ext i j
    simp only [hM, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    push_cast
    simp [pow_succ, h2z]
  have hD : M.det ≠ 0 := by
    intro h0
    apply hY
    rw [← h2, ← RingHom.map_det, h0, map_zero]
  rw [hZ, ← RingHom.map_det]
  exact (Int.cast_ne_zero).mpr hD

/-- **No single-site drop.** On one site the only singular `Z` is `0`, and then the real error
must carry the odd integer `1 - 2 ^ q B`, so it is at least `1`. -/
theorem one_le_abs_error (B : ℤ) (q : ℕ) (hq : 1 ≤ q) (E : ℝ)
    (h : (2 ^ q : ℝ) * B + E = 1) : 1 ≤ |E| := by
  have hE : E = ((1 - 2 ^ q * B : ℤ) : ℝ) := by push_cast; linarith
  have hne : (1 - 2 ^ q * B : ℤ) ≠ 0 := by
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    intro h0
    have h1 : (2 : ℤ) ∣ 1 := ⟨2 ^ r * B, by rw [pow_succ] at h0; linarith⟩
    norm_num at h1
  rw [hE, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hne

/-- **Naive lifting fails from two sites.** For every `j`, a real error of size `2⁻⁽ʲ⁺¹⁾` lets a
singular `Z = 2⁻⁽ʲ⁺¹⁾ A` stand in for the identity modulo `2`: `1 = Z + 2 B + E`. With `n = 2 ^ j`,
`Z = !![1, 2n; 2n + 2⁻⁽ʲ⁺¹⁾, 4n² + 1]`. -/
theorem exists_det_eq_zero_of_small_error (j : ℕ) :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℤ) (E : Matrix (Fin 2) (Fin 2) ℝ),
      (2 ^ (j + 1) : ℝ)⁻¹ • A.map (Int.cast : ℤ → ℝ) + (2 : ℝ) • B.map Int.cast + E = 1 ∧
      (∀ i k, |E i k| ≤ (2 ^ (j + 1) : ℝ)⁻¹) ∧
      det ((2 ^ (j + 1) : ℝ)⁻¹ • A.map (Int.cast : ℤ → ℝ)) = 0 := by
  refine ⟨!![2 ^ (j + 1), 2 ^ (j + 1) * (2 * 2 ^ j); 2 ^ (j + 1) * (2 * 2 ^ j) + 1,
      2 ^ (j + 1) * (4 * (2 ^ j) ^ 2 + 1)], !![0, -2 ^ j; -2 ^ j, -2 * (2 ^ j) ^ 2],
    !![0, 0; -(2 ^ (j + 1) : ℝ)⁻¹, 0], ?_, ?_, ?_⟩
  · ext i k
    fin_cases i <;> fin_cases k <;> simp <;> (try field_simp) <;> ring
  · intro i k
    fin_cases i <;> fin_cases k <;> simp <;> positivity
  · rw [Matrix.det_fin_two]
    simp
    field_simp
    ring

end

end WaveLib.WrappedMinor
