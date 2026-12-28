-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.Multipath
public import WaveLib.Headroom

/-! # Sharp sampled peaks for finite feedforward chains -/
@[expose] public section
noncomputable section
namespace WaveLib.Cascade
open Channels Sampling Finset

/-- A finite path description, with signed coefficients and natural delays. -/
structure Stage where
  count : ℕ
  coeff : Fin count → ℝ
  lag : Fin count → ℕ

namespace Stage
variable (p q : Stage)

/-- Interpret a stage using WaveLib's causal channel. -/
def run (x : ℕ → ℝ) := multipathChannel p.coeff p.lag x

/-- Native FIR taps are paths at consecutive delays starting at zero. -/
def fir {k : ℕ} (a : Fin k → ℝ) : Stage := ⟨k, a, Fin.val⟩

theorem run_fir {k : ℕ} (a : Fin k → ℝ) (x : ℕ → ℝ) :
    (fir a).run x = FIR.tapOutput a x := rfl

/-- First p, then q. Different pairs can have the same total delay. -/
def series : Stage where
  count := q.count * p.count
  coeff k := let ij : Fin q.count × Fin p.count := finProdFinEquiv.symm k
             q.coeff ij.1 * p.coeff ij.2
  lag k := let ij : Fin q.count × Fin p.count := finProdFinEquiv.symm k
           q.lag ij.1 + p.lag ij.2

private theorem delay_run (x : ℕ → ℝ) (d n : ℕ) :
    delay d (p.run x) n =
      ∑ i, p.coeff i * delay (d + p.lag i) x n := by
  by_cases h : d ≤ n
  · rw [delay, ite_eq_left h, run, multipathChannel]
    refine sum_congr rfl fun i _ => ?_
    have e : p.lag i ≤ n - d ↔ d + p.lag i ≤ n := by omega
    simp only [delay, e, Nat.sub_sub]
  · rw [delay, ite_eq_right h]
    symm
    refine sum_eq_zero fun i _ => ?_
    have hi : ¬d + p.lag i ≤ n := by omega
    simp [delay, hi]

/-- A series connection expands into product paths even during startup. -/
theorem run_series (x : ℕ → ℝ) :
    (p.series q).run x = q.run (p.run x) := by
  funext n
  change (∑ k : Fin (q.count * p.count), (p.series q).coeff k *
    delay ((p.series q).lag k) x n) = ∑ i, q.coeff i * delay (q.lag i) (p.run x) n
  let e : Fin q.count × Fin p.count ≃ Fin (q.count * p.count) := finProdFinEquiv
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [delay_run, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [series, e, Equiv.symm_apply_apply, mul_assoc]

/-- Output-side interference is added after the signed master gain. -/
def output (g : ℝ) (x noise : ℕ → ℝ) := additiveChannel g (p.run x) noise

/-- Group the complete paths by total delay before taking magnitudes. -/
def peak (g B M : ℝ) (n : ℕ) : ℝ :=
  noiseBudget g (multipathPeak p.coeff p.lag n * B) M

theorem output_le (g : ℝ) {B M : ℝ} {x noise : ℕ → ℝ}
    (hx : ∀ j, |x j| ≤ B) (hm : ∀ j, |noise j| ≤ M) (n : ℕ) :
    |p.output g x noise n| ≤ p.peak g B M n :=
  additiveChannel_peak (x := fun _ => p.run x n) g
    (fun _ => multipath_peak_le p.coeff p.lag hx n) hm n

/-- The input aligns the grouped taps. The disturbance aligns with the signed output. -/
theorem output_attains (g : ℝ) {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) (n : ℕ) :
    ∃ x noise : ℕ → ℝ, (∀ j, |x j| ≤ B) ∧ (∀ j, |noise j| ≤ M) ∧
      |p.output g x noise n| = p.peak g B M n := by
  obtain ⟨x, hx, he⟩ := multipath_attains p.coeff p.lag hB n
  have h : 0 ≤ multipathPeak p.coeff p.lag n * B := by
    apply mul_nonneg _ hB
    unfold multipathPeak
    exact sum_nonneg fun _ _ => by split <;> simp [abs_nonneg]
  rcases le_total 0 g with hg | hg
  · refine ⟨x, fun _ => M, hx, fun _ => (abs_of_nonneg hM).le, ?_⟩
    unfold output additiveChannel run peak noiseBudget
    rw [he, abs_of_nonneg (add_nonneg (mul_nonneg hg h) hM), abs_of_nonneg hg]
  · refine ⟨x, fun _ => -M, hx, fun _ => by rw [abs_neg, abs_of_nonneg hM], ?_⟩
    unfold output additiveChannel run peak noiseBudget
    rw [he, abs_of_nonpos (add_nonpos (mul_nonpos_of_nonpos_of_nonneg hg h)
      (neg_nonpos.mpr hM)), abs_of_nonpos hg, neg_mul, neg_add, neg_neg]

theorem safe_iff (g L : ℝ) {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) (n : ℕ) :
    (∀ x noise : ℕ → ℝ, (∀ j, |x j| ≤ B) → (∀ j, |noise j| ≤ M) →
      |p.output g x noise n| ≤ L) ↔ p.peak g B M n ≤ L := by
  constructor
  · intro h
    obtain ⟨x, z, hx, hz, he⟩ := p.output_attains g hB hM n
    exact he.symm.le.trans (h x z hx hz)
  · exact fun h _ _ hx hz => (p.output_le g hx hz n).trans h

/-- The last path arrival attains the sharp uniform limit, also for an empty stage. -/
theorem all_safe_iff (g L : ℝ) {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) :
    (∀ x noise : ℕ → ℝ, (∀ j, |x j| ≤ B) → (∀ j, |noise j| ≤ M) →
      ∀ n, |p.output g x noise n| ≤ L) ↔ p.peak g B M (univ.sup p.lag) ≤ L := by
  constructor
  · exact fun h => (p.safe_iff g L hB hM _).mp fun x z hx hz => h x z hx hz _
  · intro h x z hx hz n
    refine (p.output_le g hx hz n).trans (le_trans ?_ h)
    unfold peak noiseBudget
    refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hB) (abs_nonneg g)) le_rfl
    unfold multipathPeak
    refine sum_le_sum fun d hd => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
    rw [ite_eq_left (le_sup hi : p.lag i ≤ univ.sup p.lag)]
    split <;> simp [abs_nonneg]

/-- Native two-filter chain with an arbitrary echo bank, master gain and final noise. -/
theorem fir_echo_iff {r s t : ℕ} (a : Fin r → ℝ) (b : Fin s → ℝ)
    (c : Fin t → ℝ) (d : Fin t → ℕ) (g L : ℝ) {B M : ℝ}
    (hB : 0 ≤ B) (hM : 0 ≤ M) (n : ℕ) :
    (∀ x noise : ℕ → ℝ, (∀ j, |x j| ≤ B) → (∀ j, |noise j| ≤ M) →
      |additiveChannel g (multipathChannel c d (FIR.tapOutput b (FIR.tapOutput a x)))
        noise n| ≤ L) ↔
      (((fir a).series (fir b)).series ⟨t, c, d⟩).peak g B M n ≤ L := by
  rw [← safe_iff _ g L hB hM n]
  simp only [output, run_series, run_fir]
  rfl

/-- The middle terms of [1,1] followed by [1,-1] cancel at sample two. -/
theorem middle_cancel (x : ℕ → ℝ) :
    FIR.tapOutput ![(1 : ℝ), -1] (FIR.tapOutput ![(1 : ℝ), 1] x) 2 = x 2 - x 0 := by
  norm_num [FIR.tapOutput, Fin.sum_univ_two, delay]
  ring

end Stage
end WaveLib.Cascade
