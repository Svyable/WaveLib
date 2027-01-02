-- SPDX-License-Identifier: 0BSD
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import WaveLib.Recovery.WeightedSum

/-!
# What a series of scans can guarantee about growth

A lesion grows exponentially, so the logarithm of its volume is `v + g * t` on day `t`. Each scan
reads that logarithm with an error of at most `ε`: with `ε = log ρ`, every measured volume is within
a factor `ρ` of the true one. Nothing else is assumed about the errors.

* `isLeast_growthError`: the best guaranteed error of the growth rate `g` is exactly `2 * ε / T`,
  where `T` is the time between the first and the last scan. Scans in between do not improve it, and
  no way of fitting does better.
* `isLeast_forecastError`: the best guaranteed error of a forecast for a day `s` after the last scan
  is exactly `ε * (1 + 2 * (s - last) / T)`.
* `exists_two_scans`: if anything is known beforehand, such as limits on size and growth rate, then
  for every convex set of such knowledge and every linear quantity some weighted sum of at most two
  scans has the same guarantee as the best use of all of them.
* `exists_scans_of_model`: with `p` unknown coefficients in the growth curve, at most `p` scans.
* `growing_looks_stable_iff`: a growing lesion and a stable one can give the same scans, whatever
  their number, if and only if the lesion has grown at most `ρ ^ 4`-fold between the first and the
  last scan. `doubling_looks_stable_iff` says the same with a doubling time.

These are statements about the model. They say what worst-case errors allow, not how large errors
are in a clinic, and they do not apply to errors that average out. That a weighted sum is as good as
any procedure is `WaveLib.Recovery`, a classical theorem of Smolyak, Micchelli, Rivlin and Sukharev.
-/

@[expose] public section

open Finset Module WaveLib.Recovery

namespace CancerLib.GrowthScans

noncomputable section

variable {ι : Type*} {t : ι → ℝ} {ε : ℝ} {a b : ι}

/-- The logarithm of the volume on day `s`, for the state `(v, g)`. -/
def logVolume (s : ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ + s • LinearMap.snd ℝ ℝ ℝ

@[simp] theorem logVolume_apply (s : ℝ) (x : ℝ × ℝ) : logVolume s x = x.1 + s * x.2 := rfl

/-- The growth rate. -/
def growthRate : ℝ × ℝ →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ

@[simp] theorem growthRate_apply (x : ℝ × ℝ) : growthRate x = x.2 := rfl

/-- Two states can give the same scans if and only if their volumes agree within a factor `ρ ^ 2` at
the first and at the last scan. -/
theorem forall_scans_iff (ha : ∀ i, t a ≤ t i) (hb : ∀ i, t i ≤ t b) (x x' : ℝ × ℝ) :
    (∀ i, |logVolume (t i) x - logVolume (t i) x'| ≤ 2 * ε) ↔
      |logVolume (t a) x - logVolume (t a) x'| ≤ 2 * ε ∧
        |logVolume (t b) x - logVolume (t b) x'| ≤ 2 * ε := by
  refine ⟨fun h => ⟨h a, h b⟩, fun ⟨h1, h2⟩ i => ?_⟩
  simp only [logVolume_apply, abs_le] at h1 h2 ⊢
  rcases le_total x.2 x'.2 with h | h
  · have e1 := mul_le_mul_of_nonneg_right (ha i) (sub_nonneg.mpr h)
    have e2 := mul_le_mul_of_nonneg_right (hb i) (sub_nonneg.mpr h)
    constructor <;> linarith only [e1, e2, h1.1, h1.2, h2.1, h2.2]
  · have e1 := mul_le_mul_of_nonneg_right (ha i) (sub_nonneg.mpr h)
    have e2 := mul_le_mul_of_nonneg_right (hb i) (sub_nonneg.mpr h)
    constructor <;> linarith only [e1, e2, h1.1, h1.2, h2.1, h2.2]

/-- For a quantity `ℓ` of the whole plane of states, the best error is half of its largest value on
differences that stay within `2 * ε` at the first and the last scan. -/
theorem isLeast_of_extreme (ha : ∀ i, t a ≤ t i) (hb : ∀ i, t i ≤ t b)
    {ℓ : ℝ × ℝ →ₗ[ℝ] ℝ} {C : ℝ}
    (hle : ∀ d : ℝ × ℝ, |logVolume (t a) d| ≤ 2 * ε → |logVolume (t b) d| ≤ 2 * ε → ℓ d ≤ 2 * C)
    {d : ℝ × ℝ} (hda : |logVolume (t a) d| ≤ 2 * ε) (hdb : |logVolume (t b) d| ≤ 2 * ε)
    (hd : ℓ d = 2 * C) :
    IsLeast {C | ∃ D, RecoversWithin Set.univ (LinearMap.pi fun i => logVolume (t i))
      (box fun _ => ε) ℓ C D} C := by
  constructor
  · refine (exists_recovers_iff_pairs convex_univ _ (convex_box _) ℓ C).mpr fun r hr => ?_
    obtain ⟨x, -, x', -, h, rfl⟩ := (mem_confusion_box_iff _ _).mp hr
    rw [← map_sub]
    refine hle _ ?_ ?_
    · rw [map_sub]
      exact h a
    · rw [map_sub]
      exact h b
  · rintro C' ⟨D, hD⟩
    have h := confusion_le hD (ℓ d - ℓ 0) ((mem_confusion_box_iff _ _).mpr
      ⟨d, Set.mem_univ _, 0, Set.mem_univ _, (forall_scans_iff ha hb d 0).mpr
        ⟨by rwa [map_zero, sub_zero], by rwa [map_zero, sub_zero]⟩, rfl⟩)
    rw [map_zero, sub_zero, hd] at h
    linarith only [h]

/-- **The growth rate.** The best guaranteed error is twice the scan error divided by the time
between the first and the last scan, however many scans lie in between. -/
theorem isLeast_growthError (hε : 0 ≤ ε) (ha : ∀ i, t a ≤ t i) (hb : ∀ i, t i ≤ t b)
    (hab : t a < t b) :
    IsLeast {C | ∃ D, RecoversWithin Set.univ (LinearMap.pi fun i => logVolume (t i))
      (box fun _ => ε) growthRate C D} (2 * ε / (t b - t a)) := by
  have hT : 0 < t b - t a := sub_pos.mpr hab
  have hg : (4 * ε / (t b - t a)) * (t b - t a) = 4 * ε := div_mul_cancel₀ _ hT.ne'
  refine isLeast_of_extreme ha hb (d := (-2 * ε - t a * (4 * ε / (t b - t a)),
    4 * ε / (t b - t a))) (fun d h1 h2 => ?_) ?_ ?_ ?_
  · rw [growthRate_apply, ← mul_div_assoc, le_div_iff₀ hT]
    rw [logVolume_apply, abs_le] at h1 h2
    linarith only [h1.1, h2.2]
  · rw [logVolume_apply, abs_le]
    constructor <;> linarith only [hε]
  · rw [logVolume_apply, abs_le]
    constructor <;> linarith only [hε, hg]
  · rw [growthRate_apply]
    ring

/-- **A forecast.** The best guaranteed error for a day `s` after the last scan. -/
theorem isLeast_forecastError (hε : 0 ≤ ε) (ha : ∀ i, t a ≤ t i) (hb : ∀ i, t i ≤ t b)
    (hab : t a < t b) {s : ℝ} (hs : t b ≤ s) :
    IsLeast {C | ∃ D, RecoversWithin Set.univ (LinearMap.pi fun i => logVolume (t i))
      (box fun _ => ε) (logVolume s) C D} (ε * (1 + 2 * (s - t b) / (t b - t a))) := by
  have hT : 0 < t b - t a := sub_pos.mpr hab
  have hg : (4 * ε / (t b - t a)) * (t b - t a) = 4 * ε := div_mul_cancel₀ _ hT.ne'
  have hC : 2 * (ε * (1 + 2 * (s - t b) / (t b - t a))) =
      2 * ε + (s - t b) * (4 * ε / (t b - t a)) := by ring
  refine isLeast_of_extreme ha hb (d := (-2 * ε - t a * (4 * ε / (t b - t a)),
    4 * ε / (t b - t a))) (fun d h1 h2 => ?_) ?_ ?_ ?_
  · rw [logVolume_apply, abs_le] at h1 h2
    have h3 : d.2 ≤ 4 * ε / (t b - t a) := by
      rw [le_div_iff₀ hT]
      linarith only [h1.1, h2.2]
    have h4 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hs)
    rw [hC, logVolume_apply]
    linarith only [h4, h2.2]
  · rw [logVolume_apply, abs_le]
    constructor <;> linarith only [hε]
  · rw [logVolume_apply, abs_le]
    constructor <;> linarith only [hε, hg]
  · rw [hC, logVolume_apply]
    linarith only [hg]

/-- **Two scans carry the whole guarantee.** Whatever convex prior knowledge `K` there is about
size and growth rate, and whatever linear quantity `ℓ` is wanted, if some way of using all scans is
right within `C`, then a weighted sum of at most two of them plus a constant is too. The scans may
have different error bounds. -/
theorem exists_two_scans [Fintype ι] (t : ι → ℝ) {δ : ι → ℝ} (hδ : ∀ i, 0 ≤ δ i)
    {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) {ℓ : ℝ × ℝ →ₗ[ℝ] ℝ} {C : ℝ} {D : (ι → ℝ) → ℝ}
    (hD : RecoversWithin K (LinearMap.pi fun i => logVolume (t i)) (box δ) ℓ C D) :
    ∃ (w : ι → ℝ) (c : ℝ), #{i | w i ≠ 0} ≤ 2 ∧
      RecoversWithin K (LinearMap.pi fun i => logVolume (t i)) (box δ) ℓ C
        fun y => ∑ i, w i * y i + c := by
  obtain ⟨w, c, hw, h⟩ := exists_few_readings_card _ hδ hK hD
  rw [finrank_prod, finrank_self] at hw
  exact ⟨w, c, hw, h⟩

/-- With a growth curve `∑ j, x j * f j s` that has `p` unknown coefficients, at most `p` scans
carry the whole guarantee. -/
theorem exists_scans_of_model [Fintype ι] {p : ℕ} (f : Fin p → ℝ → ℝ) (t : ι → ℝ) {δ : ι → ℝ}
    (hδ : ∀ i, 0 ≤ δ i) {K : Set (Fin p → ℝ)} (hK : Convex ℝ K) {ℓ : (Fin p → ℝ) →ₗ[ℝ] ℝ} {C : ℝ}
    {D : (ι → ℝ) → ℝ}
    (hD : RecoversWithin K (LinearMap.pi fun i => ∑ j, f j (t i) • LinearMap.proj j) (box δ) ℓ C
      D) :
    ∃ (w : ι → ℝ) (c : ℝ), #{i | w i ≠ 0} ≤ p ∧
      RecoversWithin K (LinearMap.pi fun i => ∑ j, f j (t i) • LinearMap.proj j) (box δ) ℓ C
        fun y => ∑ i, w i * y i + c := by
  obtain ⟨w, c, hw, h⟩ := exists_few_readings_card _ hδ hK hD
  rw [finrank_fin_fun] at hw
  exact ⟨w, c, hw, h⟩

/-- **When growth can look like no growth.** Some lesion that grows at rate `g` and some lesion that
does not grow can give the same scans if and only if the growth between the first and the last scan
is at most `4 * ε` on the logarithmic scale. -/
theorem growing_looks_stable_iff (hε : 0 ≤ ε) (ha : ∀ i, t a ≤ t i) (hb : ∀ i, t i ≤ t b)
    {g : ℝ} (hg : 0 ≤ g) :
    (∃ v v' : ℝ, ∃ e ∈ box (fun _ : ι => ε), ∃ e' ∈ box (fun _ : ι => ε),
      ∀ i, logVolume (t i) (v, g) + e i = logVolume (t i) (v', 0) + e' i) ↔
      g * (t b - t a) ≤ 4 * ε := by
  constructor
  · rintro ⟨v, v', e, he, e', he', h⟩
    have h1 := h a
    have h2 := h b
    simp only [logVolume_apply, mul_zero, add_zero] at h1 h2
    linarith only [h1, h2, (abs_le.mp (he a)).1, (abs_le.mp (he b)).1, (abs_le.mp (he a)).2,
      (abs_le.mp (he b)).2, (abs_le.mp (he' a)).1, (abs_le.mp (he' b)).1, (abs_le.mp (he' a)).2,
      (abs_le.mp (he' b)).2]
  · intro h
    have key := (forall_scans_iff (ε := ε) ha hb (-(t a + t b) / 2 * g, g) (0, 0)).mpr (by
      simp only [logVolume_apply, mul_zero, add_zero, sub_zero, abs_le]
      have h0 := mul_nonneg hg (sub_nonneg.mpr (ha b))
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith only [h, h0, hε])
    refine ⟨-(t a + t b) / 2 * g, 0, fun i => -(logVolume (t i) (-(t a + t b) / 2 * g, g)) / 2,
      fun i => ?_, fun i => logVolume (t i) (-(t a + t b) / 2 * g, g) / 2, fun i => ?_, fun i => ?_⟩
    · have := abs_le.mp (key i)
      simp only [logVolume_apply, mul_zero, add_zero, sub_zero] at this ⊢
      rw [abs_le]
      constructor <;> linarith only [this.1, this.2]
    · have := abs_le.mp (key i)
      simp only [logVolume_apply, mul_zero, add_zero, sub_zero] at this ⊢
      rw [abs_le]
      constructor <;> linarith only [this.1, this.2]
    · simp only [logVolume_apply, mul_zero, add_zero]
      ring

/-- The same with a doubling time `τ` and volumes that are measured within a factor `ρ`: a lesion
can look stable on every scan if and only if it has grown at most `ρ ^ 4`-fold. -/
theorem doubling_looks_stable_iff {ρ τ : ℝ} (hρ : 1 ≤ ρ) (hτ : 0 < τ) (ha : ∀ i, t a ≤ t i)
    (hb : ∀ i, t i ≤ t b) :
    (∃ v v' : ℝ, ∃ e ∈ box (fun _ : ι => Real.log ρ), ∃ e' ∈ box (fun _ : ι => Real.log ρ),
      ∀ i, logVolume (t i) (v, Real.log 2 / τ) + e i = logVolume (t i) (v', 0) + e' i) ↔
      (2 : ℝ) ^ ((t b - t a) / τ) ≤ ρ ^ 4 := by
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  rw [growing_looks_stable_iff (Real.log_nonneg hρ) ha hb (div_nonneg h2 hτ.le),
    ← Real.log_le_log_iff (Real.rpow_pos_of_pos two_pos _) (pow_pos (one_pos.trans_le hρ) 4),
    Real.log_rpow two_pos, Real.log_pow]
  have : Real.log 2 / τ * (t b - t a) = (t b - t a) / τ * Real.log 2 := by ring
  rw [this]
  norm_num

/-- If each volume is known within a quarter, a lesion that doubles every 400 days can look stable
on every scan of a 500-day series but not of a 520-day series. -/
theorem quarter_and_400_days :
    (2 : ℝ) ^ ((500 : ℝ) / 400) ≤ (5 / 4) ^ 4 ∧ ((5 : ℝ) / 4) ^ 4 < 2 ^ ((520 : ℝ) / 400) := by
  constructor
  · have h : ((2 : ℝ) ^ ((500 : ℝ) / 400)) ^ 4 = 2 ^ 5 := by
      rw [← Real.rpow_mul_natCast two_pos.le, ← Real.rpow_natCast]
      norm_num
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
    rw [h]
    norm_num
  · have h : ((2 : ℝ) ^ ((520 : ℝ) / 400)) ^ 10 = 2 ^ 13 := by
      rw [← Real.rpow_mul_natCast two_pos.le, ← Real.rpow_natCast]
      norm_num
    refine lt_of_pow_lt_pow_left₀ 10 (by positivity) ?_
    rw [h]
    norm_num

end

end CancerLib.GrowthScans
