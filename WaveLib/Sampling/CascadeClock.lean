-- SPDX-License-Identifier: 0BSD
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Localization of a geometrically refined sampling clock

At scale `ℓ n`, the sample center moves by at most `P * ℓ n` and the time
step lies between half and twice the squared scale. The tail bounds below
restart from each observed scale, even when the scale ratio varies.

Source: OpenAI, *Robust blowup in unforced 3D Navier–Stokes IV: Stability
of a self-sustaining cascade* (December 28, 2026), “Localization from
transfers”, equations `TRratio`, `TRclock`, and `loc:remaining` in the source.
Only the discrete part after all epochs exist is used. The integrated
clock bounds are hypotheses. No PDE solution or singularity is asserted.
-/

@[expose] public section

open Filter Topology

namespace WaveLib.Sampling

variable {X : Type*} [MetricSpace X] [CompleteSpace X]

/-- A variable step budget with contraction ratio at most `r` gives an
a posteriori distance estimate from any sample to the limiting sample. -/
theorem geometric_step_limit {r : ℝ} {b : ℕ → ℝ} {x : ℕ → X}
    (hr : 0 ≤ r) (hr1 : r < 1)
    (hb : ∀ n, b (n + 1) ≤ r * b n)
    (hx : ∀ n, dist (x (n + 1)) (x n) ≤ b n) :
    ∃ z : X, Tendsto x atTop (𝓝 z) ∧ ∀ n, dist z (x n) ≤ b n / (1 - r) := by
  have hpow (n k : ℕ) : b (n + k) ≤ b n * r ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        b (n + (k + 1)) ≤ r * b (n + k) := hb (n + k)
        _ ≤ r * (b n * r ^ k) := mul_le_mul_of_nonneg_left ih hr
        _ = b n * r ^ (k + 1) := by rw [pow_succ]; ring
  have hstep (n k : ℕ) :
      dist (x (n + k)) (x (n + (k + 1))) ≤ b n * r ^ k := by
    rw [dist_comm]
    exact (hx (n + k)).trans (hpow n k)
  have hbase (k : ℕ) : dist (x k) (x (k + 1)) ≤ b 0 * r ^ k := by
    simpa using hstep 0 k
  obtain ⟨z, hz⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r (b 0) hr1 hbase)
  refine ⟨z, hz, fun n => ?_⟩
  have hshift : Tendsto (fun k => x (n + k)) atTop (𝓝 z) := by
    have h : Tendsto (fun k : ℕ => n + k) atTop atTop :=
      tendsto_atTop_mono (fun k => Nat.le_add_left k n) tendsto_id
    exact hz.comp h
  rw [dist_comm]
  exact dist_le_of_le_geometric_of_tendsto₀ (f := fun k => x (n + k))
    r (b n) hr1 (hstep n) hshift

/-- After infinitely many epochs, the limiting time and center are both finite.
The clock admits a two-sided bound from just the measured scale at epoch `n`. -/
theorem cascade_clock {r P : ℝ} {ℓ s : ℕ → ℝ} {x : ℕ → X}
    (hr : 0 < r) (hr1 : r < 1) (hP : 0 ≤ P)
    (hℓ : ∀ n, 0 < ℓ n) (hratio : ∀ n, ℓ (n + 1) ≤ r * ℓ n)
    (hx : ∀ n, dist (x (n + 1)) (x n) ≤ P * ℓ n)
    (hlo : ∀ n, ℓ n ^ 2 / 2 ≤ s (n + 1) - s n)
    (hhi : ∀ n, s (n + 1) - s n ≤ 2 * ℓ n ^ 2) :
    ∃ (z : X) (T : ℝ), Tendsto x atTop (𝓝 z) ∧ Tendsto s atTop (𝓝 T) ∧
      ∀ n, dist z (x n) ≤ P * ℓ n / (1 - r) ∧
        ℓ n ^ 2 / 2 ≤ T - s n ∧ T - s n ≤ 2 * ℓ n ^ 2 / (1 - r ^ 2) := by
  have hspace (n : ℕ) : P * ℓ (n + 1) ≤ r * (P * ℓ n) := by
    calc
      _ ≤ P * (r * ℓ n) := mul_le_mul_of_nonneg_left (hratio n) hP
      _ = _ := by ring
  obtain ⟨z, hz, hdist⟩ := geometric_step_limit hr.le hr1 hspace hx
  have htime (n : ℕ) : 2 * ℓ (n + 1) ^ 2 ≤ r ^ 2 * (2 * ℓ n ^ 2) := by
    calc
      _ ≤ 2 * (r * ℓ n) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hℓ _).le (hratio n) 2) (by norm_num)
      _ = _ := by ring
  have hs0 (n : ℕ) : 0 ≤ s (n + 1) - s n :=
    le_trans (div_nonneg (sq_nonneg _) (by norm_num)) (hlo n)
  have hs (n : ℕ) : dist (s (n + 1)) (s n) ≤ 2 * ℓ n ^ 2 := by
    rw [Real.dist_eq, abs_of_nonneg (hs0 n)]
    exact hhi n
  obtain ⟨T, hT, htail⟩ :=
    geometric_step_limit (sq_nonneg r) (by nlinarith [mul_pos hr (sub_pos.mpr hr1)]) htime hs
  have hmono : Monotone s := monotone_nat_of_le_succ fun n => sub_nonneg.mp (hs0 n)
  refine ⟨z, T, hz, hT, fun n => ⟨hdist n, ?_, ?_⟩⟩
  · linarith only [hlo n, hmono.ge_of_tendsto hT (n + 1)]
  · exact (le_abs_self _).trans ((Real.dist_eq _ _).symm.le.trans (htail n))

/-- A positive lower ratio also makes every later epoch contribute a
guaranteed amount of time. The source uses `a = 1 / (2 * N)` and
`r = 2 / N`. The lower estimate here retains the full geometric tail. -/
theorem cascade_clock_lower {a r T : ℝ} {ℓ s : ℕ → ℝ}
    (ha : 0 ≤ a) (har : a ≤ r) (hr1 : r < 1)
    (hℓ : ∀ n, 0 < ℓ n)
    (hmin : ∀ n, a * ℓ n ≤ ℓ (n + 1))
    (hmax : ∀ n, ℓ (n + 1) ≤ r * ℓ n)
    (hlo : ∀ n, ℓ n ^ 2 / 2 ≤ s (n + 1) - s n)
    (hT : Tendsto s atTop (𝓝 T)) (n : ℕ) :
    ℓ n ^ 2 / (2 * (1 - a ^ 2)) ≤ T - s n := by
  have hr : 0 ≤ r := ha.trans har
  have hpow (k : ℕ) : ℓ k ≤ ℓ 0 * r ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        ℓ (k + 1) ≤ r * ℓ k := hmax k
        _ ≤ r * (ℓ 0 * r ^ k) := mul_le_mul_of_nonneg_left ih hr
        _ = ℓ 0 * r ^ (k + 1) := by rw [pow_succ]; ring
  have hzero : Tendsto ℓ atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun k => (hℓ k).le) hpow
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).const_mul (ℓ 0)
  let u (k : ℕ) := s k + ℓ k ^ 2 / (2 * (1 - a ^ 2))
  have hu : Monotone u := by
    apply monotone_nat_of_le_succ
    intro k
    have ha1 := har.trans_lt hr1
    have hd : 0 < 2 * (1 - a ^ 2) := by
      nlinarith [mul_nonneg ha (sub_nonneg.mpr ha1.le)]
    have hsq := pow_le_pow_left₀ (mul_nonneg ha (hℓ k).le) (hmin k) 2
    have step : (ℓ k ^ 2 - ℓ (k + 1) ^ 2) / (2 * (1 - a ^ 2)) ≤ ℓ k ^ 2 / 2 := by
      rw [div_le_iff₀ hd]
      nlinarith only [hsq]
    rw [sub_div] at step
    dsimp [u]
    linarith only [step, hlo k]
  have hlim : Tendsto u atTop (𝓝 T) := by
    simpa [u] using hT.add ((hzero.pow 2).div_const (2 * (1 - a ^ 2)))
  have h := hu.ge_of_tendsto hlim n
  dsimp [u] at h
  linarith

/-- Exact geometric clocks realize both extremal coefficients.
Choose `q = r, c = 2` for the upper bounds on time and displacement,
or `q = a, c = 1 / 2` for the lower time bound when the floor is positive.
The scale is `q ^ n`, the limiting site and time are both zero. -/
theorem geometric_clock_attained {q P c : ℝ} (hq : 0 < q) (hq1 : q < 1) (hP : 0 ≤ P) :
    ∃ x s : ℕ → ℝ, Tendsto x atTop (𝓝 0) ∧ Tendsto s atTop (𝓝 0) ∧
      ∀ n, dist (x (n + 1)) (x n) = P * q ^ n ∧
        s (n + 1) - s n = c * (q ^ n) ^ 2 ∧
        dist 0 (x n) = P * q ^ n / (1 - q) ∧
        0 - s n = c * (q ^ n) ^ 2 / (1 - q ^ 2) := by
  have hd : 0 < 1 - q := sub_pos.mpr hq1
  have hd2 : 0 < 1 - q ^ 2 := by nlinarith [mul_pos hq hd]
  let x (n : ℕ) := -(P * q ^ n / (1 - q))
  let s (n : ℕ) := -(c * (q ^ n) ^ 2 / (1 - q ^ 2))
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1
  refine ⟨x, s, ?_, ?_, fun n => ⟨?_, ?_, ?_, ?_⟩⟩
  · simpa [x] using ((hlim.const_mul P).div_const (1 - q)).neg
  · simpa [s] using (((hlim.pow 2).const_mul c).div_const (1 - q ^ 2)).neg
  · have hdiff : x (n + 1) - x n = P * q ^ n := by
      dsimp [x]
      rw [pow_succ]
      field_simp [hd.ne']
      ring
    rw [Real.dist_eq, hdiff, abs_of_nonneg (mul_nonneg hP (pow_nonneg hq.le n))]
  · dsimp [s]
    rw [pow_succ]
    field_simp [hd2.ne']
    ring
  · rw [Real.dist_eq]
    simp only [x, zero_sub, neg_neg]
    exact abs_of_nonneg (div_nonneg (mul_nonneg hP (pow_nonneg hq.le n)) hd.le)
  · simp [s]

end WaveLib.Sampling
