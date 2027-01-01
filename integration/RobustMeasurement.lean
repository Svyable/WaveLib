-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.Seed.SparseRecovery
public import MathEconLib.Econometrics.Identification

/-!
# Recovering a sparse waveform with arbitrarily corrupted readings

A linear sensor returns real numbers. An adversary may alter any k of
them by arbitrary amounts, with the positions unknown. Identification is
required at every feasible report. The error locations may differ between
models that explain the same data.

The number of measurements is exact. First use WaveLib's moment sensor,
then evaluate the polynomial with those moments as coefficients at
distinct integers (Reed–Solomon coding over the reals). This is an exact
arithmetic result, with no conditioning or floating-point guarantee.
-/

@[expose] public noncomputable section
namespace WaveLib.SparseRecovery

open MathEconLib.Identification

variable {N M s k d : ℕ}

/-- The nuisance parameter is an unknown error vector, not a fixed mask. -/
def faultModels (N M s k : ℕ) : Set ((Fin N → ℝ) × (Fin M → ℝ)) :=
  {p | Sparse s p.1 ∧ Sparse k p.2}

/-- Only the signal, not the nuisance parameter, is the target. -/
def FaultIdentifies (A : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ)) (s k : ℕ) : Prop :=
  ∀ x e, Sparse s x → Sparse k e →
    IsPointIdentified (faultModels N M s k) (fun p => A p.1 + p.2) Prod.fst (A x + e)

/-- The two competing explanations can each use their whole error budget. -/
theorem faultIdentifies_iff (A : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ)) (s k : ℕ) :
    FaultIdentifies A s k ↔ ∀ z, Sparse (2 * s) z → Sparse (2 * k) (A z) → z = 0 := by
  rw [two_mul, two_mul]
  constructor
  · intro h z hz ha
    obtain ⟨x, y, hx, hy, rfl⟩ := (sparse_difference_iff z s s).mp hz
    obtain ⟨f, e, hf, he, heq⟩ := (sparse_difference_iff (A (x - y)) k k).mp ha
    rw [map_sub] at heq
    have hsame : A y + f = A x + e := by
      calc
        A y + f = A y + (f - e) + e := by abel
        _ = A x + e := by rw [heq]; abel
    by_contra hn
    apply not_isPointIdentified_of_ne (M := faultModels N M s k)
      (O := fun p => A p.1 + p.2) (T := Prod.fst) (p := A x + e)
      (m₁ := (x, e)) (m₂ := (y, f)) ⟨hx, he⟩ rfl ⟨hy, hf⟩ hsame
      (sub_ne_zero.mp hn) (h x e hx he)
  · intro h x e hx he
    apply isPointIdentified_iff.mpr
    refine ⟨(x, e), ⟨hx, he⟩, rfl, ?_⟩
    rintro ⟨y, f⟩ ⟨hy, hf⟩ hsame
    change A y + f = A x + e at hsame
    have heq : A (y - x) = e - f := by
      rw [map_sub]
      calc
        A y - A x = (A y + f) - A x - f := by abel
        _ = e - f := by rw [hsame]; abel
    exact sub_eq_zero.mp (h (y - x) (hy.sub hx) (heq.symm ▸ he.sub hf))

/-- Keeping any fixed prefix after discarding 2k readings must still give
an ordinary exact sparse sensor. Natural subtraction also covers M < 2k. -/
theorem fault_measurement_lower_bound {A : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ)}
    (h : FaultIdentifies A s k) : min N (2 * s) ≤ M - 2 * k := by
  let keep (i : Fin (M - 2 * k)) : Fin M :=
    ⟨i.val, i.isLt.trans_le (Nat.sub_le _ _)⟩
  have hi : Function.Injective keep := by
    intro i j he
    have hv := congrArg (fun u : Fin M => u.val) he
    exact Fin.ext hv
  let B : (Fin N → ℝ) →ₗ[ℝ] (Fin (M - 2 * k) → ℝ) :=
    LinearMap.pi fun i => (LinearMap.proj (keep i)).comp A
  apply measurement_lower_bound (A := B)
  apply (recovers_iff_kernel B s).mpr
  intro z hz he
  apply (faultIdentifies_iff A s k).mp h z hz
  refine ⟨Finset.univ \ Finset.univ.image keep, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_image_of_injective _ hi]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  · intro j hj
    have hmem : j ∈ Finset.univ.image keep := by
      by_contra hnot
      exact hj (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
    exact congrFun he i

/-- Redundant readings of d coefficients at M distinct real nodes. -/
def evalReadings (d M : ℕ) : (Fin d → ℝ) →ₗ[ℝ] (Fin M → ℝ) :=
  LinearMap.pi fun i => (Polynomial.leval (i.val : ℝ)).comp (Polynomial.ofFn d)

/-- Removing up to 2k evaluation nodes cannot hide a nonzero polynomial
of degree below d if at least d nodes remain. -/
theorem evalReadings_separates (hc : d ≤ M - 2 * k) (v : Fin d → ℝ)
    (hv : Sparse (2 * k) (evalReadings d M v)) : v = 0 := by
  obtain ⟨u, hu, hz⟩ := hv
  let good := Finset.univ \ u
  have hg : d ≤ Fintype.card ↥good := by
    rw [Fintype.card_coe]
    unfold good
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin]
    omega
  let node (i : ↥good) : ℝ := i.val.val
  have hi : Function.Injective node := by
    intro i j h
    apply Subtype.ext
    apply Fin.ext
    change (i.val.val : ℝ) = (j.val.val : ℝ) at h
    exact_mod_cast h
  apply Polynomial.injective_ofFn d
  rw [Polynomial.ofFn_zero]
  by_contra hn
  have hd := Nat.one_le_iff_ne_zero.mpr (Polynomial.ne_zero_of_ofFn_ne_zero hn)
  apply hn
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi
  · intro i
    exact hz i.val (Finset.mem_sdiff.mp i.property).2
  · exact (Polynomial.ofFn_natDegree_lt hd v).trans_le hg

/-- A single sensor meeting the lower bound for every admissible k. -/
theorem coded_moments_identify (hc : min N (2 * s) ≤ M - 2 * k) :
    FaultIdentifies ((evalReadings (min N (2 * s)) M).comp
      (moments N (min N (2 * s)))) s k := by
  apply (faultIdentifies_iff _ _ _).mpr
  intro z hz he
  have hrec := (moments_recover_iff N (min N (2 * s)) s).mpr le_rfl
  exact (recovers_iff_kernel _ _).mp hrec z hz
    (evalReadings_separates hc (moments N (min N (2 * s)) z) he)

/-- For nontrivial signal classes the exact surcharge is two readings per
arbitrary error. A singleton signal class needs no readings. -/
theorem fault_measurement_count_iff (N M s k : ℕ) :
    (∃ A : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ), FaultIdentifies A s k) ↔
      min N (2 * s) ≤ M - 2 * k := by
  constructor
  · rintro ⟨A, h⟩
    exact fault_measurement_lower_bound h
  · exact fun h => ⟨_, coded_moments_identify h⟩

/-- Two spikes and a single bad reading require six measurements. -/
theorem six_readings :
    (∃ A : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ), FaultIdentifies A 2 1) ∧
    ¬ ∃ A : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ), FaultIdentifies A 2 1 := by
  rw [fault_measurement_count_iff, fault_measurement_count_iff]
  decide

end WaveLib.SparseRecovery
