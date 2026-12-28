-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.Seed.Channels
public import WaveLib.Seed.FIR

/-! # Exact peak of a finite sampled echo channel, including startup -/
@[expose] public section
noncomputable section
namespace WaveLib.Channels
open Finset Sampling
variable {K : ℕ} (g : Fin K → ℝ) (lag : Fin K → ℕ)

/-- Paths reading the same sample contribute their signed sum. -/
def gainAtDelay (d : ℕ) : ℝ := ∑ i with lag i = d, g i

/-- Unit peak at sample n. Ignore paths still reading the causal zero padding. -/
def multipathPeak (n : ℕ) : ℝ :=
  ∑ d ∈ univ.image lag, if d ≤ n then |gainAtDelay g lag d| else 0

theorem multipath_grouped (x : ℕ → ℝ) (n : ℕ) :
    multipathChannel g lag x n =
      ∑ d ∈ univ.image lag, gainAtDelay g lag d * delay d x n := by
  unfold multipathChannel
  refine Eq.trans (sum_fiberwise_of_maps_to (s := univ) (g := lag) (t := univ.image lag) (fun i hi => mem_image_of_mem lag hi)
    (fun i => g i * delay (lag i) x n)).symm ?_
  refine sum_congr rfl fun d _ => ?_
  rw [gainAtDelay, sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem multipath_peak_le {x : ℕ → ℝ} {B : ℝ} (hx : ∀ j, |x j| ≤ B) (n : ℕ) :
    |multipathChannel g lag x n| ≤ multipathPeak g lag n * B := by
  rw [multipath_grouped, multipathPeak, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
  by_cases hd : d ≤ n
  · rw [delay, ite_eq_left hd, ite_eq_left hd, abs_mul]
    exact mul_le_mul_of_nonneg_left (hx _) (abs_nonneg _)
  · simp [delay, hd]

/-- Choose one input sign per source sample, after grouping paths. -/
theorem multipath_attains {B : ℝ} (hB : 0 ≤ B) (n : ℕ) :
    ∃ x : ℕ → ℝ, (∀ j, |x j| ≤ B) ∧
      multipathChannel g lag x n = multipathPeak g lag n * B := by
  refine ⟨fun j => if 0 ≤ gainAtDelay g lag (n-j) then B else -B, ?_, ?_⟩
  · intro j
    by_cases h : 0 ≤ gainAtDelay g lag (n - j) <;> simp [h, abs_of_nonneg hB]
  rw [multipath_grouped, multipathPeak, sum_mul]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : d ≤ n
  · simp only [delay, ite_eq_left hd, Nat.sub_sub_self hd]
    split
    · next h => rw [abs_of_nonneg h]
    · next h => rw [abs_of_neg (lt_of_not_ge h), neg_mul, mul_neg]
  · simp [delay, hd]

theorem multipath_safe_iff {B : ℝ} (hB : 0 ≤ B) (n : ℕ) (L : ℝ) :
    (∀ x : ℕ → ℝ, (∀ j, |x j| ≤ B) → |multipathChannel g lag x n| ≤ L) ↔
      multipathPeak g lag n * B ≤ L := by
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := multipath_attains g lag hB n
    exact he.symm.le.trans ((le_abs_self _).trans (h x hx))
  · exact fun h _ hx => (multipath_peak_le g lag hx n).trans h

theorem multipathPeak_le_tapBudget (n : ℕ) : multipathPeak g lag n ≤ FIR.tapBudget g := by
  unfold FIR.tapBudget multipathPeak
  refine le_trans ?_ (sum_fiberwise_of_maps_to (s := univ) (g := lag) (t := univ.image lag) (fun i hi => mem_image_of_mem lag hi)
    (fun i => |g i|)).le
  refine sum_le_sum fun d _ => ?_
  split
  · exact abs_sum_le_sum_abs _ _
  · exact sum_nonneg fun i _ => abs_nonneg _

/-- W086, including the empty channel and arbitrary repeated delays. -/
theorem multipath_tap_bound {x : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hx : ∀ j, |x j| ≤ B) (n : ℕ) :
    |multipathChannel g lag x n| ≤ FIR.tapBudget g * B :=
  (multipath_peak_le g lag hx n).trans
    (mul_le_mul_of_nonneg_right (multipathPeak_le_tapBudget g lag n) hB)

/-- Once the last path has arrived, this single test covers every sample, including startup. -/
theorem multipath_all_safe_iff {B : ℝ} (hB : 0 ≤ B) (L : ℝ) :
    (∀ x : ℕ → ℝ, (∀ j, |x j| ≤ B) → ∀ n, |multipathChannel g lag x n| ≤ L) ↔
      (∑ d ∈ univ.image lag, |gainAtDelay g lag d|) * B ≤ L := by
  constructor
  · intro h
    have hpeak := (multipath_safe_iff g lag hB (univ.sup lag) L).mp
      (fun x hx => h x hx _)
    have active : ∀ d ∈ univ.image lag, d ≤ univ.sup lag := by
      intro d hd
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
      exact le_sup hi
    rw [multipathPeak, sum_ite_of_true active] at hpeak
    exact hpeak
  · intro h x hx n
    apply (multipath_peak_le g lag hx n).trans
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hB) h
    unfold multipathPeak
    exact sum_le_sum fun d _ => by split <;> simp [abs_nonneg]

theorem multipath_cancel (a : ℝ) (d : ℕ) (x : ℕ → ℝ) (n : ℕ) :
    multipathChannel ![a,-a] (fun _ => d) x n = 0 := by
  simp [multipathChannel, Fin.sum_univ_two]

theorem multipath_empty (gEmpty : Fin 0 → ℝ) (lEmpty : Fin 0 → ℕ) (x : ℕ → ℝ) (n : ℕ) :
    multipathChannel (K := 0) gEmpty lEmpty x n = 0 := by
  simp [multipathChannel]
end WaveLib.Channels
