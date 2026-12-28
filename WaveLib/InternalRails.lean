-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.Cascade
public import WaveLib.Seed.Quantization

/-! # Internal clipping and optimal common input drive for a finite sampled chain -/
@[expose] public section
noncomputable section
namespace WaveLib.Cascade
open Channels Sampling Quantization Finset

/-- A physical stage followed by a symmetric hard limiter. -/
structure Rail where
  stage : Stage
  limit : ℝ
  nonneg : 0 ≤ limit

namespace Rail
abbrev Signal := ℕ → ℝ

/-- The actual signal after one limiter, including any distortion. -/
def step (r : Rail) (x : Signal) : Signal :=
  fun n => saturatingClip r.limit (r.stage.run x n)

/-- Test every limiter along the actual clipped trajectory. -/
def clean : List Rail → Signal → Prop
  | [], _ => True
  | r :: rs, x => r.step x = r.stage.run x ∧ clean rs (r.step x)

/-- Pass the output of one physical limiter into the next stage. -/
def render : List Rail → Signal → Signal
  | [], x => x
  | r :: rs, x => render rs (r.step x)

/-- Append all stages to a linear prefix, ignoring limiters. -/
def linear (p : Stage) : List Rail → Stage
  | [] => p
  | r :: rs => linear (p.series r.stage) rs

/-- Input drive only. All subsequent interstage gains belong to the fixed stages. -/
def drive (t : ℝ) (x : Signal) : Signal := fun j => t * x j

theorem run_drive (p : Stage) (t : ℝ) (x : Signal) :
    p.run (drive t x) = drive t (p.run x) := by
  funext n
  simp only [Stage.run, multipathChannel, drive, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : p.lag i ≤ n <;> simp [delay, h, mul_left_comm]

theorem step_eq_iff (r : Rail) (x : Signal) :
    r.step x = r.stage.run x ↔ ∀ n, |r.stage.run x n| ≤ r.limit := by
  constructor
  · intro e n
    rw [← e, abs_le]
    exact ⟨le_max_left _ _, max_le (neg_nonpos.mpr r.nonneg |>.trans r.nonneg) (min_le_left _ _)⟩
  · intro h
    funext n
    obtain ⟨hl, hu⟩ := abs_le.mp (h n)
    exact (congrArg (max (-r.limit)) (min_eq_right hu)).trans (max_eq_right hl)

/-- If no limiter changes a sample, the physical output equals the linear prediction. -/
theorem render_eq (p : Stage) (rs : List Rail) (x : Signal)
    (h : clean rs (p.run x)) : render rs (p.run x) = (linear p rs).run x := by
  induction rs generalizing p with
  | nil => rfl
  | cons r rs ih =>
    rw [clean] at h
    rw [render, h.1, linear, ← Stage.run_series]
    apply ih
    rw [Stage.run_series, ← h.1]
    exact h.2

/-- Smallest peak allowance at the output of this prefix for unit drive. -/
def demand (p : Stage) (B : ℝ) : ℝ :=
  multipathPeak p.coeff p.lag (univ.sup p.lag) * B

theorem demand_nonneg (p : Stage) {B : ℝ} (hB : 0 ≤ B) : 0 ≤ demand p B := by
  unfold demand multipathPeak
  exact mul_nonneg (sum_nonneg fun _ _ => by split <;> simp [abs_nonneg]) hB

theorem prefix_iff (p : Stage) {B t : ℝ} (hB : 0 ≤ B) (ht : 0 ≤ t) (L : ℝ) :
    (∀ x : Signal, (∀ j, |x j| ≤ B) → ∀ n, |p.run (drive t x) n| ≤ L) ↔
      t * demand p B ≤ L := by
  have e := p.all_safe_iff t L hB (le_refl (0 : ℝ))
  simp only [Stage.peak, noiseBudget, abs_of_nonneg ht, add_zero] at e
  constructor
  · intro h
    apply e.mp
    intro x z hx hz n
    have z0 := abs_nonpos_iff.mp (hz n)
    simpa only [Stage.output, additiveChannel, z0, add_zero, run_drive, drive] using h x hx n
  · intro h x hx n
    have a := e.mpr h x (fun _ => 0) hx (by simp) n
    simpa only [Stage.output, additiveChannel, add_zero, run_drive, drive] using a

/-- A zero-demand prefix leaves the drive cap unchanged. -/
def ceiling (p : Stage) (B cap : ℝ) : List Rail → ℝ
  | [] => cap
  | r :: rs =>
    let q := p.series r.stage
    min (if demand q B = 0 then cap else r.limit / demand q B) (ceiling q B cap rs)

/-- The exact feasible drive interval, including a cap and any silent prefixes. -/
theorem clean_iff (p : Stage) (rs : List Rail) {B t : ℝ} (hB : 0 ≤ B) (ht : 0 ≤ t)
    (cap : ℝ) :
    (t ≤ cap ∧ ∀ x : Signal, (∀ j, |x j| ≤ B) → clean rs (p.run (drive t x))) ↔
      t ≤ ceiling p B cap rs := by
  induction rs generalizing p with
  | nil => simp [clean, ceiling]
  | cons r rs ih =>
    let q := p.series r.stage
    have one (x : Signal) : clean (r :: rs) (p.run (drive t x)) ↔
        (∀ n, |q.run (drive t x) n| ≤ r.limit) ∧ clean rs (q.run (drive t x)) := by
      rw [clean]
      unfold q
      rw [Stage.run_series, ← step_eq_iff]
      exact ⟨fun h => ⟨h.1, h.1 ▸ h.2⟩, fun h => ⟨h.1, h.1.symm ▸ h.2⟩⟩
    simp only [one, forall_and]
    rw [prefix_iff q hB ht, ceiling, le_min_iff, ← ih]
    by_cases hz : demand q B = 0
    · simp [q, hz, show demand (p.series r.stage) B = 0 from hz, r.nonneg]
    · have hp := lt_of_le_of_ne (demand_nonneg q hB) (Ne.symm hz)
      change _ ↔ t ≤ (if demand q B = 0 then cap else r.limit / demand q B) ∧ _
      rw [ite_eq_right hz, le_div_iff₀ hp]
      exact and_left_comm

/-- The delivered sample with a final additive disturbance before compensating trim. -/
def delivered (p : Stage) (rs : List Rail) (g t : ℝ) (x z : Signal) (n : ℕ) : ℝ :=
  g / t * (render rs (p.run (drive t x)) n + z n)

/-- Compensation cancels the drive on the signal alone. -/
theorem error_eq (p : Stage) (rs : List Rail) (g : ℝ) {t : ℝ} (ht : 0 < t)
    (x z : Signal) (n : ℕ) (h : clean rs (p.run (drive t x))) :
    delivered p rs g t x z n - g * (linear p rs).run x n = g / t * z n := by
  rw [delivered, render_eq p rs _ h, run_drive, drive, mul_add,
    ← mul_assoc, div_mul_cancel₀ g ht.ne']
  ring

/-- Worst-case absolute deviation from the intended linear chain. -/
def errorPeak (g M t : ℝ) := |g| * M / t

/-- A constant disturbance attains the bound at every sample on any clean signal. -/
theorem error_iff (p : Stage) (rs : List Rail) (g E : ℝ) {M t : ℝ}
    (hM : 0 ≤ M) (ht : 0 < t) (x : Signal) (h : clean rs (p.run (drive t x))) :
    (∀ z : Signal, (∀ j, |z j| ≤ M) → ∀ n,
      |delivered p rs g t x z n - g * (linear p rs).run x n| ≤ E) ↔
      errorPeak g M t ≤ E := by
  have he : errorPeak g M t = |g / t| * M := by
    rw [errorPeak, abs_div, abs_of_pos ht, div_mul_eq_mul_div]
  rw [he]
  constructor
  · intro hall
    have a := hall (fun _ => M) (fun _ => (abs_of_nonneg hM).le) 0
    rw [error_eq p rs g ht x _ _ h, abs_mul] at a
    simpa only [abs_of_nonneg hM] using a
  · intro a z hz n
    rw [error_eq p rs g ht x z n h, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hz n) (abs_nonneg _)).trans a

/-- Greatest feasible positive drive and least worst-case disturbance at fixed overall gain.
If the ceiling is nonpositive the feasible set is empty. -/
theorem optimal (p : Stage) (rs : List Rail) (g cap : ℝ) {B M : ℝ}
    (hB : 0 ≤ B) (hM : 0 ≤ M) :
    let T := ceiling p B cap rs
    let ok := fun t : ℝ => 0 < t ∧ t ≤ cap ∧
      ∀ x : Signal, (∀ j, |x j| ≤ B) → clean rs (p.run (drive t x))
    (0 < T ↔ ∃ t, ok t) ∧ (0 < T → ok T ∧
      ∀ t, ok t → t ≤ T ∧ errorPeak g M T ≤ errorPeak g M t) := by
  intro T ok
  have char (t : ℝ) : ok t ↔ 0 < t ∧ t ≤ T := by
    exact ⟨fun ht => ⟨ht.1, (clean_iff p rs hB ht.1.le cap).mp ht.2⟩,
      fun ht => ⟨ht.1, (clean_iff p rs hB ht.1.le cap).mpr ht.2⟩⟩
  have top (h : 0 < T) := (char T).mpr ⟨h, le_rfl⟩
  constructor
  · exact ⟨fun h => ⟨T, top h⟩, fun ⟨t, ht⟩ => ht.1.trans_le ((char t).mp ht).2⟩
  · intro h
    refine ⟨top h, fun t ht => ?_⟩
    have le := ((char t).mp ht).2
    exact ⟨le, div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg g) hM) ht.1 le⟩

/-- A downstream attenuator hides a real first-stage overload. -/
theorem hidden_overload :
    let rs : List Rail := [⟨Stage.fir ![(2 : ℝ)], 1, by norm_num⟩,
                           ⟨Stage.fir ![(1 / 4 : ℝ)], 1, by norm_num⟩]
    let x : Signal := fun _ => 1
    (∀ n, render rs x n = 1 / 4) ∧ ¬clean rs x := by
  intro rs x
  constructor
  · intro n
    norm_num [rs, render, step, Stage.run_fir, FIR.tapOutput, saturatingClip, delay, x]
  · intro h
    have he := congrFun h.1 0
    norm_num [rs, step, Stage.run_fir, FIR.tapOutput, saturatingClip, delay, x] at he

end Rail
end WaveLib.Cascade
