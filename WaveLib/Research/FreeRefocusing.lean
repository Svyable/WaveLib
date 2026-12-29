-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.Research.Refocusing
import Mathlib.Tactic

/-!
# Optimal refocusing schedules with unrestricted terminal phase

This companion minimizes the exact squared-phase integral for the same
alternating constant-gradient model but imposes only zero initial phase.
It is not an echo constraint: the optimal phase at time T is generally
nonzero. The first interval has half the effective duration; all subsequent
intervals have the full effective duration, including the final interval.
The number of reversals may be zero.

See Refocusing for the balanced echo model and physics scope. No new
stochastic phase law, Bloch--Torrey PDE or finite-pulse model is asserted.
-/

@[expose] public noncomputable section
open scoped BigOperators
namespace WaveLib.FreeRefocusing
open WaveLib.Refocusing

/-- The total weight is the number of reversals plus one half. -/
def totalWeight (n : ℕ) : ℝ := (n : ℝ) + 1 / 2

private theorem totalWeight_pos (n : ℕ) : 0 < totalWeight n := by
  unfold totalWeight
  positivity

/-- The desired effective interval duration. -/
def meanLength (n : ℕ) (l : ℕ → ℝ) : ℝ := duration n l / totalWeight n

/-- Half weight on the first interval only. -/
def weight (i : ℕ) : ℝ := if i = 0 then 1 / 2 else 1

/-- Double only the first length in the weighted cubic identity. -/
def scaledLength (l : ℕ → ℝ) (i : ℕ) : ℝ := if i = 0 then 2 * l i else l i

/-- Midpoint penalty on every noninitial interval. The initial term is absorbed into the cube. -/
def interiorPenalty (n : ℕ) (l q : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1),
    if i = 0 then 0 else l i * ((q i + q (i + 1)) / 2) ^ 2

/-- Weighted squared deviations from the optimal effective interval. -/
def squaredDeviation (n : ℕ) (l : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), weight i * (scaledLength l i - meanLength n l) ^ 2

/-- Nonnegative weighted cubic defect term. -/
def cubeDefect (n : ℕ) (l : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1),
    weight i * (scaledLength l i - meanLength n l) ^ 2 *
      (scaledLength l i + 2 * meanLength n l)

/-- The optimal cost at the actual total duration. -/
def optimum (n : ℕ) (l : ℕ → ℝ) : ℝ :=
  duration n l ^ 3 / (3 * (2 * (n : ℝ) + 1) ^ 2)

/-- Admissibility: nonnegative intervals, zero initial phase, alternating unit slopes. -/
def Admissible (n : ℕ) (l q : ℕ → ℝ) : Prop :=
  (∀ i < n + 1, 0 ≤ l i) ∧ q 0 = 0 ∧
    ∀ i < n + 1, q (i + 1) = q i + sign i * l i

/-- Ideal half-length initial interval and full-length subsequent intervals. -/
def idealLength (m : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then m / 2 else m

/-- Alternating boundary phases of the ideal schedule. -/
def idealPhase (m : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 0 else sign (i - 1) * m / 2

private theorem sign_sq (i : ℕ) : sign i ^ 2 = 1 := by
  unfold sign
  rw [← pow_mul, mul_comm i 2, pow_mul]
  norm_num

private theorem sign_pred (i : ℕ) (hi : 0 < i) : sign i = -sign (i - 1) := by
  unfold sign
  calc
    (-1 : ℝ) ^ i = (-1 : ℝ) ^ ((i - 1) + 1) :=
      congrArg (fun k : ℕ => (-1 : ℝ) ^ k) (by omega)
    _ = -((-1 : ℝ) ^ (i - 1)) := by rw [pow_succ]; ring

private theorem weight_pos (i : ℕ) : 0 < weight i := by
  unfold weight
  split <;> norm_num

private theorem weighted_length (i : ℕ) (l : ℕ → ℝ) :
    weight i * scaledLength l i = l i := by
  by_cases h : i = 0 <;> simp [weight, scaledLength, h]

private theorem scaled_nonneg (i : ℕ) (l : ℕ → ℝ) (h : 0 ≤ l i) :
    0 ≤ scaledLength l i := by
  by_cases hi : i = 0
  · subst i
    simp only [scaledLength]
    exact mul_nonneg (by norm_num) h
  · simpa only [scaledLength, ite_eq_right hi] using h

private theorem scaled_eq_iff (i : ℕ) (l : ℕ → ℝ) (m : ℝ) :
    scaledLength l i = m ↔ l i = idealLength m i := by
  by_cases h : i = 0
  · simp only [scaledLength, idealLength, ite_eq_left h]
    constructor <;> intro h' <;> linarith
  · simp [scaledLength, idealLength, h]

/-- Sum over any positive prefix of intervals. -/
theorem prefix_weight {j : ℕ} (hj : 0 < j) :
    (∑ i ∈ Finset.range j, weight i) = (j : ℝ) - 1 / 2 := by
  classical
  calc
    _ = ∑ i ∈ Finset.range j, (1 - if i = 0 then (1 / 2 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h0 : i = 0 <;> simp [weight, h0]; norm_num
    _ = _ := by
      rw [Finset.sum_sub_distrib]
      simp [Finset.mem_range.mpr hj]

/-- The total weight equals n+1/2, including n=0. -/
theorem weight_sum (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), weight i) = totalWeight n := by
  rw [prefix_weight (Nat.zero_lt_succ n)]
  push_cast
  unfold totalWeight
  ring

private theorem mean_nonneg {n : ℕ} {l q : ℕ → ℝ} (h : Admissible n l q) :
    0 ≤ meanLength n l := by
  unfold meanLength duration
  exact div_nonneg (Finset.sum_nonneg fun i hi => h.1 i (Finset.mem_range.mp hi))
    (totalWeight_pos n).le

/-- The algebraic objective is the sum of actual local interval integrals. -/
theorem timingCost_eq_integrals {n : ℕ} {l q : ℕ → ℝ} (h : Admissible n l q) :
    timingCost n l q =
      ∑ i ∈ Finset.range (n + 1), ∫ t in (0 : ℝ)..(l i), (q i + sign i * t) ^ 2 := by
  unfold timingCost
  apply Finset.sum_congr rfl
  intro i hi
  rw [h.2.2 i (Finset.mem_range.mp hi)]
  exact (segment_integral (l i) (q i) (sign i) (sign_sq i)).symm

private theorem cost_decomp {n : ℕ} {l q : ℕ → ℝ} (h : Admissible n l q) :
    timingCost n l q =
      (∑ i ∈ Finset.range (n + 1), weight i * scaledLength l i ^ 3) / 12 +
        interiorPenalty n l q := by
  classical
  unfold timingCost interiorPenalty
  calc
    _ = ∑ i ∈ Finset.range (n + 1),
      (weight i * scaledLength l i ^ 3 / 12 +
        if i = 0 then 0 else l i * ((q i + q (i + 1)) / 2) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h0 : i = 0
      · subst i
        have hq1 : q 1 = l 0 := by
          have hh := h.2.2 0 (Nat.zero_lt_succ n)
          simpa [h.2.1, sign] using hh
        simp [segmentCost, h.2.1, hq1, weight, scaledLength]
        ring
      · simp [segmentCost, weight, scaledLength, h0]
        ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_div]

private theorem weighted_cube_identity {n : ℕ} (l : ℕ → ℝ) :
    cubeDefect n l =
      (∑ i ∈ Finset.range (n + 1), weight i * scaledLength l i ^ 3) -
        meanLength n l ^ 3 * totalWeight n := by
  have hwu : (∑ i ∈ Finset.range (n + 1), weight i * scaledLength l i) =
      duration n l := by
    unfold duration
    exact Finset.sum_congr rfl fun i _ => weighted_length i l
  have hn' : totalWeight n ≠ 0 := (totalWeight_pos n).ne'
  have hm : meanLength n l * totalWeight n = duration n l := by
    unfold meanLength
    exact div_mul_cancel₀ _ hn'
  unfold cubeDefect
  calc
    _ = ∑ i ∈ Finset.range (n + 1),
      (weight i * scaledLength l i ^ 3 -
        (3 * meanLength n l ^ 2) * (weight i * scaledLength l i) +
        (2 * meanLength n l ^ 3) * weight i) := by
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hwu, weight_sum n, ← hm]
      ring

private theorem optimum_mean {n : ℕ} (l : ℕ → ℝ) :
    optimum n l = meanLength n l ^ 3 * totalWeight n / 12 := by
  have hn' : totalWeight n ≠ 0 := (totalWeight_pos n).ne'
  unfold optimum meanLength
  unfold totalWeight at hn' ⊢
  have hd : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hn', hd]
  ring

/-- Exact nonnegative defect identity relative to free-terminal optimal timing. -/
theorem timing_gap {n : ℕ} {l q : ℕ → ℝ} (h : Admissible n l q) :
    timingCost n l q - optimum n l = cubeDefect n l / 12 + interiorPenalty n l q := by
  rw [cost_decomp h, weighted_cube_identity l, optimum_mean l]
  ring

private theorem deviation_nonneg (n : ℕ) (l : ℕ → ℝ) : 0 ≤ squaredDeviation n l := by
  unfold squaredDeviation
  exact Finset.sum_nonneg fun i _ => mul_nonneg (weight_pos i).le (sq_nonneg _)

private theorem interior_nonneg {n : ℕ} {l q : ℕ → ℝ} (h : Admissible n l q) :
    0 ≤ interiorPenalty n l q := by
  unfold interiorPenalty
  apply Finset.sum_nonneg
  intro i hi
  split
  · exact le_rfl
  · exact mul_nonneg (h.1 i (Finset.mem_range.mp hi)) (sq_nonneg _)

/-- Quantitative stability: duration-weighted squared displacement of the timings. -/
theorem timing_stability {n : ℕ} {l q : ℕ → ℝ} (h : Admissible n l q) :
    meanLength n l / 6 * squaredDeviation n l ≤ timingCost n l q - optimum n l := by
  have hbound : 2 * meanLength n l * squaredDeviation n l ≤ cubeDefect n l := by
    unfold squaredDeviation cubeDefect
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hz : 0 ≤ weight i * (scaledLength l i - meanLength n l) ^ 2 *
        scaledLength l i :=
      mul_nonneg (mul_nonneg (weight_pos i).le (sq_nonneg _))
        (scaled_nonneg i l (h.1 i (Finset.mem_range.mp hi)))
    nlinarith only [hz]
  rw [timing_gap h]
  nlinarith only [hbound, interior_nonneg h]

/-- Every admissible timing has at least the free-terminal minimum cost. -/
theorem timing_optimal {n : ℕ} {l q : ℕ → ℝ} (h : Admissible n l q) :
    optimum n l ≤ timingCost n l q := by
  have hp : 0 ≤ meanLength n l / 6 * squaredDeviation n l :=
    mul_nonneg (div_nonneg (mean_nonneg h) (by norm_num)) (deviation_nonneg n l)
  linarith only [timing_stability h, hp]

private theorem ideal_step (m : ℝ) (i : ℕ) :
    idealPhase m (i + 1) = idealPhase m i + sign i * idealLength m i := by
  by_cases h0 : i = 0
  · subst i
    simp [idealPhase, idealLength, sign]
  · have hip : 0 < i := Nat.pos_of_ne_zero h0
    simp [idealPhase, idealLength, h0, sign_pred i hip]
    ring

/-- Explicit alternating phase is admissible, including zero duration. -/
theorem ideal_admissible (n : ℕ) (m : ℝ) (hm : 0 ≤ m) :
    Admissible n (idealLength m) (idealPhase m) := by
  refine ⟨?_, ?_, fun i _ => ideal_step m i⟩
  · intro i _
    unfold idealLength
    split <;> positivity
  · simp [idealPhase]

/-- Actual pulse times, measured by the sum of preceding ideal intervals. -/
theorem ideal_pulse_time (m : ℝ) {j : ℕ} (hj : 0 < j) :
    (∑ i ∈ Finset.range j, idealLength m i) = ((j : ℝ) - 1 / 2) * m := by
  calc
    _ = ∑ i ∈ Finset.range j, weight i * m := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i = 0 <;> simp [weight, idealLength, hi]; ring
    _ = _ := by rw [← Finset.sum_mul, prefix_weight hj]

/-- The explicit ideal schedule has the requested duration. -/
theorem ideal_duration (n : ℕ) (m : ℝ) :
    duration n (idealLength m) = totalWeight n * m := by
  unfold duration
  rw [ideal_pulse_time m (Nat.zero_lt_succ n)]
  push_cast
  unfold totalWeight
  ring

private theorem ideal_midpoint (m : ℝ) {i : ℕ} (hi : 0 < i) :
    idealPhase m i + idealPhase m (i + 1) = 0 := by
  simp [idealPhase, hi.ne', sign_pred i hi]
  ring

private theorem phase_agrees {n : ℕ} {l q : ℕ → ℝ} (h : Admissible n l q)
    (m : ℝ) (hl : ∀ i < n + 1, l i = idealLength m i) :
    ∀ i ≤ n + 1, q i = idealPhase m i := by
  intro i
  induction i with
  | zero =>
    intro _
    simp [h.2.1, idealPhase]
  | succ i ih =>
    intro hi
    have hi' : i < n + 1 := by omega
    rw [h.2.2 i hi', ideal_step m i, ih (by omega), hl i hi']

private theorem cost_eq_of_ideal {n : ℕ} {l q : ℕ → ℝ}
    (h : Admissible n l q) (hl : ∀ i < n + 1, l i = idealLength (meanLength n l) i) :
    timingCost n l q = optimum n l := by
  have hz : cubeDefect n l = 0 := by
    unfold cubeDefect
    apply Finset.sum_eq_zero
    intro i hi
    have he := (scaled_eq_iff i l (meanLength n l)).2 (hl i (Finset.mem_range.mp hi))
    simp [he]
  have hp : interiorPenalty n l q = 0 := by
    unfold interiorPenalty
    apply Finset.sum_eq_zero
    intro i hi
    by_cases he : i = 0
    · simp [he]
    · have hi0 : 0 < i := Nat.pos_of_ne_zero he
      have hq := phase_agrees h (meanLength n l) hl
      have hi' : i < n + 1 := Finset.mem_range.mp hi
      rw [ite_eq_right he, hq i (Nat.le_of_lt hi'), hq (i + 1) (Nat.succ_le_of_lt hi'),
        ideal_midpoint (meanLength n l) hi0]
      ring
  have hg := timing_gap h
  rw [hz, hp] at hg
  linarith

/-- All attaining timings are exactly the ideal interval lengths. -/
theorem timing_eq_iff {n : ℕ} {l q : ℕ → ℝ} (h : Admissible n l q) :
    timingCost n l q = optimum n l ↔
      ∀ i < n + 1, l i = idealLength (meanLength n l) i := by
  constructor
  · intro he i hi
    have hi' : i ∈ Finset.range (n + 1) := Finset.mem_range.mpr hi
    by_cases hm : 0 < meanLength n l
    · have hv : squaredDeviation n l = 0 := by
        have hb := timing_stability h
        rw [he, sub_self] at hb
        have hvn := deviation_nonneg n l
        have hmp : 0 < meanLength n l / 6 := div_pos hm (by norm_num)
        by_contra hne
        have hpos : 0 < squaredDeviation n l := lt_of_le_of_ne hvn (Ne.symm hne)
        exact (not_lt_of_ge hb) (mul_pos hmp hpos)
      have hs : weight i * (scaledLength l i - meanLength n l) ^ 2 ≤
          squaredDeviation n l := by
        unfold squaredDeviation
        exact Finset.single_le_sum (fun j _ => mul_nonneg (weight_pos j).le (sq_nonneg (scaledLength l j - meanLength n l))) hi'
      rw [hv] at hs
      have hp := weight_pos i
      have hsq : (scaledLength l i - meanLength n l) ^ 2 = 0 := by
        apply le_antisymm _ (sq_nonneg _)
        by_contra hnot
        exact (not_lt_of_ge hs) (mul_pos hp (lt_of_not_ge hnot))
      have hdiff : scaledLength l i - meanLength n l = 0 := by
        simpa only [pow_two, mul_self_eq_zero] using hsq
      have hd : scaledLength l i = meanLength n l := sub_eq_zero.mp hdiff
      exact (scaled_eq_iff i l (meanLength n l)).1 hd
    · have hm0 : meanLength n l = 0 := le_antisymm (le_of_not_gt hm) (mean_nonneg h)
      have hn' : totalWeight n ≠ 0 := (totalWeight_pos n).ne'
      have hT : duration n l = 0 := by
        unfold meanLength at hm0
        exact (div_eq_zero_iff.mp hm0).resolve_right hn'
      have hli : l i ≤ duration n l := by
        unfold duration
        exact Finset.single_le_sum (fun j hj => h.1 j (Finset.mem_range.mp hj)) hi'
      rw [hT] at hli
      have hl0 := le_antisymm hli (h.1 i hi)
      simp [hl0, hm0, idealLength]
  · exact cost_eq_of_ideal h

/-- The sharp bound is attained by an actual alternating schedule at each duration. -/
theorem ideal_attains (n : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    let m := T / totalWeight n
    Admissible n (idealLength m) (idealPhase m) ∧
    duration n (idealLength m) = T ∧
    timingCost n (idealLength m) (idealPhase m) = T ^ 3 / (3 * (2 * (n : ℝ) + 1) ^ 2) := by
  dsimp only
  have hm : 0 ≤ T / totalWeight n := div_nonneg hT (totalWeight_pos n).le
  have hb := ideal_admissible n (T / totalWeight n) hm
  have ht : duration n (idealLength (T / totalWeight n)) = T := by
    rw [ideal_duration]
    field_simp [(totalWeight_pos n).ne']
  refine ⟨hb, ht, ?_⟩
  have hlen : ∀ i < n + 1, idealLength (T / totalWeight n) i =
      idealLength (meanLength n (idealLength (T / totalWeight n))) i := by
    intro i _
    rw [meanLength, ht]
  have he := (timing_eq_iff hb).2 hlen
  simpa only [optimum, ht] using he

/-- At optimal timing, the terminal phase is signed T/(2n+1). -/
theorem terminal_residual {n : ℕ} {l q : ℕ → ℝ} (h : Admissible n l q)
    (he : timingCost n l q = optimum n l) :
    q (n + 1) = sign n * duration n l / (2 * (n : ℝ) + 1) := by
  rw [phase_agrees h (meanLength n l) ((timing_eq_iff h).1 he) (n+1) le_rfl]
  simp [idealPhase, meanLength, totalWeight]
  have hd : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hw : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
  field_simp [hd, hw]

/-- For fixed T, reverse at times (2j−1)T/(2n+1), 1 ≤ j ≤ n. -/
theorem pulse_time {n : ℕ} (T : ℝ) {j : ℕ} (hj : 0 < j) :
    (∑ i ∈ Finset.range j, idealLength (T / totalWeight n) i) =
      (2 * (j : ℝ) - 1) * T / (2 * (n : ℝ) + 1) := by
  rw [ideal_pulse_time _ hj]
  unfold totalWeight
  have hd : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hw : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
  field_simp [hd, hw]

/-- Nonzero scale factors preserve equality with the ideal cost; zero makes every timing tie. -/
theorem scaled_cost_eq_iff {n : ℕ} {l q : ℕ → ℝ} (h : Admissible n l q)
    (factor : ℝ) :
    factor * timingCost n l q = factor * optimum n l ↔
      factor = 0 ∨ ∀ i < n + 1, l i = idealLength (meanLength n l) i := by
  by_cases hz : factor = 0
  · simp [hz]
  · rw [or_iff_right hz, ← timing_eq_iff h]
    constructor
    · intro he
      exact mul_left_cancel₀ hz he
    · intro he
      rw [he]

/-- Every balanced schedule is admissible in the relaxed problem. -/
theorem of_balanced {n : ℕ} {l q : ℕ → ℝ} (h : Balanced n l q) :
    Admissible n l q := ⟨h.1, h.2.1, h.2.2.2⟩

/-- For positive total duration and at least one reversal, the relaxed
minimum is strictly smaller than the balanced echo minimum. -/
theorem relaxed_lt_balanced {n : ℕ} (hn : 0 < n) (l : ℕ → ℝ)
    (hT : 0 < duration n l) : optimum n l < WaveLib.Refocusing.optimum n l := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  unfold optimum WaveLib.Refocusing.optimum
  have hpositive : 0 < duration n l ^ 3 := pow_pos hT _
  apply div_lt_div_of_pos_left hpositive
  · positivity
  · nlinarith only [hnpos]

/-- Dropping the final echo constraint strictly improves cost at T=3, n=1.
    The same optimal witness fails the balanced echo premise. -/
theorem free_one_vs_balanced :
    let l := idealLength 2
    let q := idealPhase 2
    Admissible 1 l q ∧ duration 1 l = 3 ∧ timingCost 1 l q = 1 ∧
      q 2 = -1 ∧ ¬ Balanced 1 l q ∧ timingCost 1 l q < WaveLib.Refocusing.optimum 1 l := by
  dsimp only
  refine ⟨ideal_admissible 1 2 (by norm_num), ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [duration, Finset.sum_range_succ, idealLength]
  · norm_num [timingCost, Finset.sum_range_succ, segmentCost, idealLength, idealPhase, sign]
  · norm_num [idealPhase, sign]
  · intro hb
    have he := hb.2.2.1
    norm_num [idealPhase, sign] at he
  · norm_num [timingCost, Finset.sum_range_succ, segmentCost, idealLength, idealPhase, sign,
      WaveLib.Refocusing.optimum, duration]

end WaveLib.FreeRefocusing
