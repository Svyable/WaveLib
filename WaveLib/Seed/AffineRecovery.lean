-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.Seed.EnergyBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Sharp gain recovery in the presence of unknown DC drift

The template is known, the gain and constant offset are unknown, and additive
error has bounded total sample energy. All estimators see the entire observed
trace. Two choices of gain and offset can produce the same trace even when the
template has nonzero energy. Its *centered* energy sets the minimax scale.
-/

@[expose] public section
noncomputable section
namespace WaveLib.Metrics.Affine

variable {N : ℕ}

def center (y : Fin N → ℝ) : Fin N → ℝ := fun i => y i - signedMean y

def gain (x y : Fin N → ℝ) : ℝ :=
  crossInner (center x) (center y) / centeredEnergy y

def offset (x y : Fin N → ℝ) (g : ℝ) : ℝ := signedMean x - g * signedMean y

def loss (x y : Fin N → ℝ) (g b : ℝ) : ℝ :=
  sampleEnergy (fun i => x i - g * y i - b)

def Best (x y : Fin N → ℝ) (g b : ℝ) : Prop :=
  ∀ a d : ℝ, loss x y g b ≤ loss x y a d

theorem center_energy (y : Fin N → ℝ) : sampleEnergy (center y) = centeredEnergy y := rfl

theorem centered_nonneg (y : Fin N → ℝ) : 0 ≤ centeredEnergy y :=
  sampleEnergy_nonneg (center y)

theorem singular_iff (y : Fin N → ℝ) :
    centeredEnergy y = 0 ↔ ∃ c : ℝ, ∀ i, y i = c := by
  rw [← center_energy, sampleEnergy_eq_zero_iff]
  constructor
  · intro h
    exact ⟨signedMean y, fun i => sub_eq_zero.mp (h i)⟩
  · rintro ⟨c, hc⟩ i
    have hn : N ≠ 0 := (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt).ne'
    have hm : signedMean y = c := by
      unfold signedMean
      rw [show (∑ j, y j) = ∑ _ : Fin N, c from Finset.sum_congr rfl fun j _ => hc j,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_comm, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn)]
    exact sub_eq_zero.mpr ((hc i).trans hm.symm)

theorem mean_residual (x y : Fin N → ℝ) (g : ℝ) :
    signedMean (fun i => x i - g * y i) = offset x y g := by
  unfold offset signedMean
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div, mul_div_assoc]

theorem loss_split (x y : Fin N → ℝ) (g b : ℝ) :
    loss x y g b = sampleEnergy (fun i => center x i - g * center y i) +
      (N : ℝ) * (b - offset x y g) ^ 2 := by
  unfold loss
  rw [offset_loss (fun i => x i - g * y i) b, mean_residual]
  congr 1
  unfold centeredEnergy sampleEnergy
  rw [mean_residual]
  apply Finset.sum_congr rfl
  intro i _
  unfold center offset
  ring

theorem gain_penalty (x y : Fin N → ℝ) (g : ℝ) :
    sampleEnergy (fun i => center x i - g * center y i) =
      sampleEnergy (fun i => center x i - gain x y * center y i) +
      centeredEnergy y * (g - gain x y) ^ 2 := by
  rcases (sampleEnergy_nonneg (center y)).eq_or_lt with h | h
  · have hz := (sampleEnergy_eq_zero_iff _).mp h.symm
    rw [← center_energy, ← h]
    simp [hz]
  · apply mul_left_cancel₀ h.ne'
    rw [mul_add, weighted_gain_loss, weighted_gain_loss, ← center_energy]
    have hg : gain x y * sampleEnergy (center y) = crossInner (center x) (center y) :=
      div_mul_cancel₀ _ h.ne'
    rw [← hg]
    ring

/-- Full loss splits into the unavoidable residual and two independent squares
in the mean and centered-template coordinates. -/
theorem loss_identity (x y : Fin N → ℝ) (g b : ℝ) :
    loss x y g b = loss x y (gain x y) (offset x y (gain x y)) +
      centeredEnergy y * (g - gain x y) ^ 2 + (N : ℝ) * (b - offset x y g) ^ 2 := by
  rw [loss_split, loss_split, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero,
    gain_penalty x y g]

theorem fit_best (x y : Fin N → ℝ) : Best x y (gain x y) (offset x y (gain x y)) := by
  intro g b
  rw [loss_identity x y g b]
  exact (le_add_of_nonneg_right (mul_nonneg (centered_nonneg y) (sq_nonneg _))).trans
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg N) (sq_nonneg _)))

/-- All minimizers, including every gain when the template is constant. -/
theorem best_iff (x y : Fin N → ℝ) (g b : ℝ) (hn : 0 < N) :
    Best x y g b ↔ (centeredEnergy y = 0 ∨ g = gain x y) ∧ b = offset x y g := by
  constructor
  · intro h
    have ht := h (gain x y) (offset x y (gain x y))
    rw [loss_identity x y g b] at ht
    have hg := mul_nonneg (centered_nonneg y) (sq_nonneg (g - gain x y))
    have hb := mul_nonneg (Nat.cast_nonneg N) (sq_nonneg (b - offset x y g))
    have he : centeredEnergy y * (g - gain x y) ^ 2 = 0 := by linarith only [hg, hb, ht]
    have hd : (N : ℝ) * (b - offset x y g) ^ 2 = 0 := by linarith only [hg, hb, ht]
    refine ⟨?_, sub_eq_zero.mp (eq_zero_of_pow_eq_zero
      ((mul_eq_zero.mp hd).resolve_left (Nat.cast_ne_zero.mpr hn.ne')))⟩
    exact (mul_eq_zero.mp he).imp_right fun hz => sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz)
  · rintro ⟨hg, rfl⟩ a d
    have hs : centeredEnergy y * (g - gain x y) ^ 2 = 0 := by
      rcases hg with he | he <;> simp [he]
    rw [loss_identity x y g (offset x y g), hs, sub_self, zero_pow (by decide : 2 ≠ 0),
      mul_zero, add_zero, add_zero]
    exact fit_best x y a d

def observe (y : Fin N → ℝ) (g b : ℝ) (e : Fin N → ℝ) : Fin N → ℝ :=
  fun i => g * y i + b + e i

theorem observe_loss (y : Fin N → ℝ) (g b : ℝ) (e : Fin N → ℝ) :
    loss (observe y g b e) y g b = sampleEnergy e := by
  unfold loss
  have he : (fun i => observe y g b e i - g * y i - b) = e := by
    funext i
    unfold observe
    ring
  rw [he]

/-- The estimate after fitting an arbitrary offset. Only centered template
energy converts a bound on corruption energy to a gain certificate. -/
theorem gain_bound (y : Fin N → ℝ) (g b : ℝ) (e : Fin N → ℝ) :
    centeredEnergy y * (gain (observe y g b e) y - g) ^ 2 ≤ sampleEnergy e := by
  have h := observe_loss y g b e
  rw [loss_identity] at h
  let x := observe y g b e
  have hl : 0 ≤ loss x y (gain x y) (offset x y (gain x y)) := sampleEnergy_nonneg _
  have hb := mul_nonneg (Nat.cast_nonneg N) (sq_nonneg (b - offset x y g))
  rw [← h, show (gain (observe y g b e) y - g) ^ 2 = (g - gain x y) ^ 2 by
    unfold x
    ring]
  exact (le_add_of_nonneg_left hl).trans (le_add_of_nonneg_right hb)

theorem exact_gain (y : Fin N → ℝ) (hy : 0 < centeredEnergy y) (g b : ℝ) :
    gain (observe y g b (fun _ => 0)) y = g := by
  have h := gain_bound y g b (fun _ => 0)
  rw [show sampleEnergy (fun _ : Fin N => 0) = 0 from
    (sampleEnergy_eq_zero_iff _).mpr fun _ => rfl] at h
  by_contra hn
  exact (not_lt.mpr h) (mul_pos hy (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)))

/-- The least-squares estimate meets every radius admitted by the energy cap. -/
theorem gain_radius (y : Fin N → ℝ) (hy : 0 < centeredEnergy y) (δ : ℝ) (hδ : 0 ≤ δ)
    (g b : ℝ) (e : Fin N → ℝ) (he : sampleEnergy e ≤ centeredEnergy y * δ ^ 2) :
    |gain (observe y g b e) y - g| ≤ δ := by
  have hs := (mul_le_mul_iff_right₀ hy).mp ((gain_bound y g b e).trans he)
  rw [← sq_abs] at hs
  nlinarith [abs_nonneg (gain (observe y g b e) y - g)]

/-- The adversary chooses a gain whose centered trace can be canceled exactly. -/
theorem hide_gain (y : Fin N → ℝ) (g : ℝ) :
    ∃ b e, sampleEnergy e = centeredEnergy y * g ^ 2 ∧
      observe y g b e = (fun _ => 0) := by
  refine ⟨-g * signedMean y, fun i => -g * center y i, ?_, ?_⟩
  · rw [sampleEnergy_scale, center_energy]
    ring
  · funext i
    unfold observe center
    ring

/-- Arbitrary deterministic estimator. The radius is uniform in gain, offset
and all admissible additive errors. -/
def Guaranteed (y : Fin N → ℝ) (δ r : ℝ) (estimate : (Fin N → ℝ) → ℝ) : Prop :=
  ∀ (g b : ℝ) (e : Fin N → ℝ), sampleEnergy e ≤ centeredEnergy y * δ ^ 2 →
    |estimate (observe y g b e) - g| ≤ r

theorem zero_trace_test {y : Fin N → ℝ} {δ r : ℝ} {estimate : (Fin N → ℝ) → ℝ}
    (h : Guaranteed y δ r estimate) (g : ℝ)
    (hg : centeredEnergy y * g ^ 2 ≤ centeredEnergy y * δ ^ 2) :
    |estimate (fun _ => 0) - g| ≤ r := by
  obtain ⟨b, e, he, hz⟩ := hide_gain y g
  have ht := h g b e (he.le.trans hg)
  rw [hz] at ht
  exact ht

/-- Two opposite gains are indistinguishable at zero. A constant template
allows *every* gain at zero noise, so no finite radius is possible. -/
theorem minimax_iff (y : Fin N → ℝ) (δ r : ℝ) (hδ : 0 ≤ δ) :
    (∃ estimate, Guaranteed y δ r estimate) ↔
      (¬ ∃ c : ℝ, ∀ i, y i = c) ∧ δ ≤ r := by
  rw [← singular_iff]
  constructor
  · rintro ⟨f, hf⟩
    constructor
    · intro hz
      have ht := zero_trace_test hf (f (fun _ => 0) + r + 1) (by rw [hz, zero_mul, zero_mul])
      linarith only [(abs_le.mp ht).1]
    · have hp := zero_trace_test hf δ le_rfl
      have hm := zero_trace_test hf (-δ) (by rw [neg_sq])
      linarith only [(abs_le.mp hp).1, (abs_le.mp hm).2]
  · rintro ⟨hy, hr⟩
    refine ⟨fun x => gain x y, ?_⟩
    intro g b e he
    exact (gain_radius y (lt_of_le_of_ne (centered_nonneg y) (Ne.symm hy)) δ hδ g b e he).trans hr

/-- Absolute noise budget. The best uniform radius for every nonconstant
template is exactly the square root of budget divided by centered energy. -/
theorem energy_minimax_iff (y : Fin N → ℝ) (E r : ℝ) (hE : 0 ≤ E) :
    (∃ f : (Fin N → ℝ) → ℝ, ∀ (g b : ℝ) (e : Fin N → ℝ), sampleEnergy e ≤ E →
        |f (observe y g b e) - g| ≤ r) ↔
      0 < centeredEnergy y ∧ Real.sqrt (E / centeredEnergy y) ≤ r := by
  let δ := Real.sqrt (E / centeredEnergy y)
  have hδ : 0 ≤ δ := Real.sqrt_nonneg _
  have hle : centeredEnergy y * δ ^ 2 ≤ E := by
    rw [show δ ^ 2 = E / centeredEnergy y from Real.sq_sqrt (div_nonneg hE (centered_nonneg y))]
    rcases (centered_nonneg y).eq_or_lt with h | h
    · rw [← h, zero_mul]
      exact hE
    · rw [mul_comm, div_mul_cancel₀ _ h.ne']
  constructor
  · rintro ⟨f, hf⟩
    have ht : Guaranteed y δ r f := fun g b e he => hf g b e (he.trans hle)
    obtain ⟨hn, hr⟩ := (minimax_iff y δ r hδ).mp ⟨f, ht⟩
    exact ⟨lt_of_le_of_ne (centered_nonneg y) (Ne.symm (mt (singular_iff y).mp hn)), hr⟩
  · rintro ⟨hy, hr⟩
    have heq : centeredEnergy y * δ ^ 2 = E := by
      rw [show δ ^ 2 = E / centeredEnergy y from Real.sq_sqrt (div_nonneg hE hy.le),
        mul_comm, div_mul_cancel₀ _ hy.ne']
    refine ⟨fun x => gain x y, fun g b e he => ?_⟩
    exact (gain_radius y hy δ hδ g b e (he.trans heq.ge)).trans hr

/-- Peak-constrained design. To reach the full energy ceiling despite
an unknown offset, a training sequence must both balance and saturate. -/
theorem design_ceiling {y : Fin N → ℝ} {B : ℝ} (h : peakWithin y B) (hn : 0 < N) :
    centeredEnergy y ≤ (N : ℝ) * B ^ 2 ∧
    (centeredEnergy y = (N : ℝ) * B ^ 2 ↔ signedMean y = 0 ∧ ∀ i, |y i| = B) := by
  have he := centeredEnergy_decomp y
  have hp := h.energy_le
  have hc := mul_nonneg (Nat.cast_nonneg N) (sq_nonneg (signedMean y))
  refine ⟨by linarith only [he, hp, hc], ?_⟩
  rw [← h.energy_eq_iff]
  constructor
  · intro ht
    have hz : (N : ℝ) * signedMean y ^ 2 = 0 := by linarith only [he, hp, hc, ht]
    exact ⟨eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr hn.ne')),
      by linarith only [he, ht, hz]⟩
  · rintro ⟨hz, ht⟩
    rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at he
    exact he.symm.trans ht

/-- Even at zero noise, a constant pilot reveals no gain. -/
theorem constant_obstruction (N : ℕ) (c r : ℝ) :
    ¬ ∃ f, Guaranteed (fun _ : Fin N => c) 0 r f := by
  intro h
  exact ((minimax_iff _ _ _ le_rfl).mp h).1 ⟨c, fun _ => rfl⟩

/-- Difference pair with the same sample energy as a unit constant pair.
At total noise energy 2, the sharp guaranteed radius is 1. -/
theorem balanced_pair (r : ℝ) :
    (∃ f : (Fin 2 → ℝ) → ℝ, ∀ (g b : ℝ) (e : Fin 2 → ℝ), sampleEnergy e ≤ 2 →
      |f (observe (fun i => if i = 0 then -1 else 1) g b e) - g| ≤ r) ↔ 1 ≤ r := by
  rw [energy_minimax_iff (fun i : Fin 2 => if i = 0 then -1 else 1) 2 r (by norm_num)]
  norm_num [centeredEnergy, signedMean, Fin.sum_univ_two]

/-- Invert a measured trace at a fixed noise-energy budget. The residual of
the best fit consumes part of the budget even at the fitted gain. Every
surviving gain has an explicit offset and noise witness, including at equality. -/
theorem compatible_gain_iff (x y : Fin N → ℝ) (g E : ℝ) :
    (∃ b e, observe y g b e = x ∧ sampleEnergy e ≤ E) ↔
      loss x y (gain x y) (offset x y (gain x y)) +
        centeredEnergy y * (g - gain x y) ^ 2 ≤ E := by
  constructor
  · rintro ⟨b, e, hx, he⟩
    have h : loss x y g b ≤ E := by
      rw [← hx, observe_loss]
      exact he
    rw [loss_identity x y g b] at h
    exact le_trans (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg N) (sq_nonneg _))) h
  · intro h
    let b := offset x y g
    refine ⟨b, fun i => x i - g * y i - b, ?_, ?_⟩
    · funext i
      simp only [observe]
      ring
    · change loss x y g (offset x y g) ≤ E
      rw [loss_identity x y g (offset x y g), sub_self, zero_pow (by decide : 2 ≠ 0),
        mul_zero, add_zero]
      exact h

end WaveLib.Metrics.Affine
