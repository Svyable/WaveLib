-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.Recovery.GrowthScans
public import WaveLib.Recovery.BadReadings

/-!
# Growth from scans when some of them are badly wrong

As in `GrowthScans`, the logarithm of a lesion's volume is `v + g * t` on day `t`, and a scan reads
it within `ε`. Now up to `k` of the scans may be worthless, for example because another lesion was
measured, and nothing says which.

* `isLeast_growthError`: with `2 * k + m + 1` scans the best guaranteed error of the growth rate is
  exactly `2 * ε / L`, where `L` is the shortest time that `m + 1` scans in a row take.
* `isLeast_growthError_evenly`: for evenly spaced scans this is the error of a series with `2 * k`
  scans fewer and no bad one. So one scan that may be bad costs two visits.
* `no_bound_of_few`: with `2 * k + 1` scans or fewer there is no guarantee at all. One bad scan can
  only be survived with four or more.
* `no_weighted_sum`: no weighted sum of the scans, such as the slope of a fitted line, has a finite
  guarantee if a single scan may be bad.

These are statements about a model with worst-case errors, not clinical evidence or advice. The
general theorem is in `WaveLib.Recovery.BadReadings`, with its sources.
-/

@[expose] public section

open Finset WaveLib.Recovery CancerLib.GrowthScans

namespace CancerLib.BadScan

noncomputable section

variable {n k m : ℕ} {ε : ℝ}

/-- Whichever `2 * k` scans are left out, two of the others are at least `m` places apart. -/
theorem exists_kept_pair {S : Finset (Fin (2 * k + m + 1))} (hS : #S ≤ 2 * k) :
    ∃ i ∉ S, ∃ j ∉ S, (i : ℕ) + m ≤ j := by
  have hc : m + 1 ≤ #Sᶜ := by
    rw [card_compl, Fintype.card_fin]
    lia
  have hne : Sᶜ.Nonempty := card_pos.mp (by lia)
  refine ⟨Sᶜ.min' hne, mem_compl.mp (min'_mem _ _), Sᶜ.max' hne, mem_compl.mp (max'_mem _ _), ?_⟩
  have hsub : Sᶜ ⊆ Icc (Sᶜ.min' hne) (Sᶜ.max' hne) := fun i hi =>
    mem_Icc.mpr ⟨min'_le _ _ hi, le_max' _ _ hi⟩
  have := card_le_card hsub
  rw [Fin.card_Icc] at this
  lia

/-- **The growth rate when `k` scans may be bad.** The scans `i₀` and `j₀` are `m` places apart and
as close in time as any such two. The best guaranteed error is twice the scan error divided by the
time between them. -/
theorem isLeast_growthError {t : Fin (2 * k + m + 1) → ℝ} (hε : 0 ≤ ε) (ht : Monotone t)
    {i₀ j₀ : Fin (2 * k + m + 1)} (hij : (i₀ : ℕ) + m = j₀) (hL : t i₀ < t j₀)
    (hmin : ∀ i j : Fin (2 * k + m + 1), (i : ℕ) + m ≤ j → t j₀ - t i₀ ≤ t j - t i) :
    IsLeast {C | ∃ D, RecoversDespite Set.univ (fun i => logVolume (t i)) (fun _ => ε) growthRate k
      C D} (2 * ε / (t j₀ - t i₀)) := by
  have hT : 0 < t j₀ - t i₀ := sub_pos.mpr hL
  have hg : (4 * ε / (t j₀ - t i₀)) * (t j₀ - t i₀) = 4 * ε := div_mul_cancel₀ _ hT.ne'
  have hg0 : 0 ≤ 4 * ε / (t j₀ - t i₀) := div_nonneg (by linarith only [hε]) hT.le
  have h2 : 2 * (2 * ε / (t j₀ - t i₀)) = 4 * ε / (t j₀ - t i₀) := by ring
  constructor
  · refine (exists_recoversDespite_iff_pairs fun _ => hε).mpr fun S hS x _ x' _ h => ?_
    obtain ⟨i, hi, j, hj, hm⟩ := exists_kept_pair hS
    have h1 := abs_le.mp (h i hi)
    have h3 := abs_le.mp (h j hj)
    simp only [logVolume_apply] at h1 h3
    rw [h2, growthRate_apply, growthRate_apply, le_div_iff₀ hT]
    rcases le_total x.2 x'.2 with hx | hx
    · have := mul_nonneg (sub_nonneg.mpr hx) hT.le
      linarith only [this, hε]
    · have := mul_le_mul_of_nonneg_left (hmin i j hm) (sub_nonneg.mpr hx)
      linarith only [this, h1.1, h3.2]
  · rintro C hC
    have h := (exists_recoversDespite_iff_pairs fun _ => hε).mp hC (Icc i₀ j₀)ᶜ (by
      rw [card_compl, Fintype.card_fin, Fin.card_Icc]
      lia) (-2 * ε - t i₀ * (4 * ε / (t j₀ - t i₀)), 4 * ε / (t j₀ - t i₀)) (Set.mem_univ _) 0
      (Set.mem_univ _) fun i hi => by
        rw [mem_compl, not_not, mem_Icc] at hi
        have e1 := mul_le_mul_of_nonneg_right (ht hi.1) hg0
        have e2 := mul_le_mul_of_nonneg_right (ht hi.2) hg0
        rw [map_zero, sub_zero, logVolume_apply, abs_le]
        constructor <;> linarith only [e1, e2, hg]
    rw [map_zero, sub_zero, growthRate_apply] at h
    change 4 * ε / (t j₀ - t i₀) ≤ 2 * C at h
    linarith only [h, h2]

/-- **One bad scan costs two visits.** For scans every `d` days, `2 * k` of them are lost. -/
theorem isLeast_growthError_evenly (hε : 0 ≤ ε) (hm : 1 ≤ m) {d : ℝ} (hd : 0 < d) (t₀ : ℝ) :
    IsLeast {C | ∃ D, RecoversDespite Set.univ
      (fun i : Fin (2 * k + m + 1) => logVolume (t₀ + (i : ℕ) * d)) (fun _ => ε) growthRate k C D}
      (2 * ε / (m * d)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have key := isLeast_growthError (t := fun i : Fin (2 * k + m + 1) => t₀ + (i : ℕ) * d) hε
    (fun i j h => by
      have : ((i : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h
      have := mul_le_mul_of_nonneg_right this hd.le
      change t₀ + (i : ℕ) * d ≤ t₀ + (j : ℕ) * d
      linarith only [this])
    (i₀ := ⟨0, by lia⟩) (j₀ := ⟨m, by lia⟩) (Nat.zero_add m)
    (by
      have := mul_pos hm0 hd
      change t₀ + ((0 : ℕ) : ℝ) * d < t₀ + (m : ℝ) * d
      rw [Nat.cast_zero]
      linarith only [this])
    (fun i j h => by
      have : ((i : ℕ) : ℝ) + m ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h
      have := mul_le_mul_of_nonneg_right this hd.le
      change t₀ + (m : ℝ) * d - (t₀ + ((0 : ℕ) : ℝ) * d) ≤ t₀ + (j : ℕ) * d - (t₀ + (i : ℕ) * d)
      rw [Nat.cast_zero]
      linarith only [this])
  have hs : t₀ + (m : ℝ) * d - (t₀ + ((0 : ℕ) : ℝ) * d) = m * d := by
    rw [Nat.cast_zero]
    ring
  change IsLeast _ (2 * ε / (t₀ + (m : ℝ) * d - (t₀ + ((0 : ℕ) : ℝ) * d))) at key
  rwa [hs] at key

/-- **Too few scans.** With at most `2 * k + 1` scans, `k` of which may be bad, no procedure has a
finite error for the growth rate. -/
theorem no_bound_of_few (hε : 0 ≤ ε) (hn : n ≤ 2 * k + 1) (t : Fin n → ℝ) (C : ℝ)
    (D : (Fin n → ℝ) → ℝ) :
    ¬ RecoversDespite Set.univ (fun i => logVolume (t i)) (fun _ => ε) growthRate k C D := by
  intro h
  have key := (exists_recoversDespite_iff_pairs fun _ => hε).mp ⟨D, h⟩
  -- all scans but the first are left out
  let s : ℝ := if h0 : 0 < n then t ⟨0, h0⟩ else 0
  have h1 := key {i | (i : ℕ) ≠ 0} (by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      exact (card_le_univ _).trans (by rw [Fintype.card_fin]; exact Nat.zero_le _)
    · have hlt : #({i | (i : ℕ) ≠ 0} : Finset (Fin n)) < #(univ : Finset (Fin n)) :=
        card_lt_card (Finset.ssubset_univ_iff.mpr fun hu => by
          have := hu ▸ mem_univ (⟨0, h0⟩ : Fin n)
          exact (mem_filter.mp this).2 rfl)
      rw [card_univ, Fintype.card_fin] at hlt
      lia) (-(s * (2 * |C| + 1)), 2 * |C| + 1) (Set.mem_univ _) 0 (Set.mem_univ _) fun i hi => by
        have hi0 : (i : ℕ) = 0 := by
          rw [mem_filter, not_and, not_not] at hi
          exact hi (mem_univ i)
        have hs : s = t i := by
          have h0 : 0 < n := i.pos
          change (if h0 : 0 < n then t ⟨0, h0⟩ else 0) = t i
          rw [dite_eq_left h0]
          exact congrArg t (Fin.ext hi0.symm)
        rw [map_zero, sub_zero, logVolume_apply, hs, neg_add_cancel, abs_zero]
        linarith only [hε]
  rw [map_zero, sub_zero, growthRate_apply] at h1
  change 2 * |C| + 1 ≤ 2 * C at h1
  linarith only [h1, le_abs_self C]

/-- **A fitted line has no guarantee.** If one scan may be bad, no weighted sum of the scans plus a
constant has a finite error for the growth rate, however many scans there are. -/
theorem no_weighted_sum (hε : 0 ≤ ε) (hk : 1 ≤ k) (t : Fin n → ℝ) (w : Fin n → ℝ) (c C : ℝ) :
    ¬ RecoversDespite Set.univ (fun i => logVolume (t i)) (fun _ => ε) growthRate k C
      fun y => ∑ i, w i * y i + c := by
  intro h
  have h1 := abs_const_sub_le (fun _ => hε) hk h (Set.mem_univ ((0, c - C - 1) : ℝ × ℝ))
  rw [growthRate_apply] at h1
  have := (abs_le.mp h1).2
  linarith only [this]

end

end CancerLib.BadScan
