-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.Seed.Verification
public import WaveLib.InternalRails
public import WaveLib.RailChannel

/-! # Perturbation and safety contracts for a quantized feedforward chain -/

public section
namespace WaveLib.Verification
open WaveLib.Cascade WaveLib.Channels WaveLib.Quantization

variable {A A' T : (ℕ → ℝ) → ℕ → ℝ} {ε g B L : ℝ}

/-- W099. Error is transported by a bound on differences. -/
theorem error_after (ha : errorContract A A' ε) (ht : lipschitzContract T g)
    (he : 0 ≤ ε) :
    errorContract (fun x => T (A x)) (fun x => T (A' x)) (g * ε) :=
  fun x => ht (A' x) (A x) ε he (ha x)

/-- W100. A possibly conservative gain certificate suffices. -/
theorem pipeline_of_gain {stages : List ((ℕ → ℝ) → ℕ → ℝ)}
    (hb : 0 ≤ B) (hg : gainContract (cascade stages) g) (hl : g * B ≤ L) :
    safePipeline stages B L :=
  fun x hx n => (hg x B hb hx n).trans hl

theorem scalar_lipschitz (a : ℝ) :
    lipschitzContract (fun x n => a * x n) |a| := by
  intro x y d _ h n
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h n) (abs_nonneg a)

theorem zero_gain (ha : errorContract A A' ε) (he : 0 ≤ ε) :
    errorContract (fun x n => 0 * A x n) (fun x n => 0 * A' x n) 0 := by
  simpa only [abs_zero, zero_mul] using error_after ha (scalar_lipschitz 0) he

theorem negative_error_impossible (he : ε < 0) : ¬errorContract A A' ε :=
  fun h => (not_le.mpr he) ((abs_nonneg _).trans (h (fun _ => 0) 0))

/-- Includes full-scale zero and equality at the boundary. -/
theorem identity_boundary (hb : 0 ≤ B) : safePipeline [] B L ↔ B ≤ L := by
  constructor
  · intro h
    have a : |B| ≤ L := h (fun _ => B) (fun _ => (abs_of_nonneg hb).le) 0
    exact (le_abs_self _).trans a
  · exact fun h _ hx n => (hx n).trans h

/-- A peak gain bound cannot replace a Lipschitz bound. -/
theorem gain_not_lipschitz :
    ¬lipschitzContract (fun x n => if 1 ≤ x n then x n else 0) 1 ∧
    gainContract (fun x n => if 1 ≤ x n then x n else 0) 1 := by
  constructor
  · intro h
    have a := h (fun _ => 1) (fun _ => 1/2) (1/2) (by norm_num) (by intro; norm_num) 0
    norm_num at a
  · intro x b hb hx n
    rw [one_mul]
    change |if 1 ≤ x n then x n else 0| ≤ b
    split
    · exact hx n
    · rw [abs_zero]; exact hb

/-- A linear prefix, symmetric clipping, upward-tie rounding, signed gain and noise.
The quantizer receives the reachable rail, which can be smaller than L. -/
theorem chain_safe_iff (p : Stage) (g C : ℝ) {s M : ℝ}
    (hb : 0 ≤ B) (hl : 0 ≤ L) (hs : 0 < s) (hm : 0 ≤ M) :
    (∀ z : ℕ → ℝ, (∀ j, |z j| ≤ M) →
      safePipeline [p.run, fun y j => clippedQuantizer s L (y j),
        fun y => additiveChannel g y z] B C) ↔
    noiseBudget g (quantizedValue s (min L (Rail.demand p B))) M ≤ C := by
  let D := Rail.demand p B
  let R := min L D
  have hd : 0 ≤ D := Rail.demand_nonneg p hb
  have hr : 0 ≤ R := le_min hl hd
  have cap : ∀ y : ℝ, |y| ≤ D → clippedQuantizer s L y = clippedQuantizer s R y := by
    intro y hy
    obtain ⟨lo, hi⟩ := abs_le.mp hy
    unfold clippedQuantizer
    congr 1
    unfold saturatingClip
    unfold R
    grind
  change (∀ z : ℕ → ℝ, (∀ j, |z j| ≤ M) → ∀ x : ℕ → ℝ, (∀ j, |x j| ≤ B) →
    ∀ n, |additiveChannel g (fun i => clippedQuantizer s L (p.run x i)) z n| ≤ C) ↔
    noiseBudget g (quantizedValue s R) M ≤ C
  constructor
  · intro h
    obtain ⟨x, hx, he⟩ := multipath_attains p.coeff p.lag hb (Finset.univ.sup p.lag)
    have e : p.run x (Finset.univ.sup p.lag) = D := he
    obtain ⟨z, hz, ez⟩ := clippedChannel_attains g hs hr hm
    have a := h z hz x hx (Finset.univ.sup p.lag)
    have eq : clippedQuantizer s L D = clippedQuantizer s R R := by
      unfold clippedQuantizer
      rw [clip_fixed (abs_of_nonneg hr).le, saturatingClip,
        max_eq_right (show -L ≤ min L D from le_trans (neg_nonpos.mpr hl) hr)]
    rw [additiveChannel, e, eq] at a
    exact (ez (Finset.univ.sup p.lag)).symm.le.trans a
  · intro h z hz x hx n
    have bound : 1 * Rail.demand p B ≤ D := (one_mul _).le
    have a := (Rail.prefix_iff p hb (show (0 : ℝ) ≤ 1 by norm_num) D).mpr
      bound x hx n
    have unit : Rail.drive 1 x = x := by
      funext j
      exact one_mul (x j)
    rw [unit] at a
    have b : |p.run x n| ≤ D := a
    have c := (clippedChannel_safe_iff g C hs hr hm).mpr h (p.run x) z hz n
    rw [additiveChannel, cap _ b]
    exact c

/-- Two stages of gain two can have only half the product peak at sample two. -/
theorem cancellation_boundary (x : ℕ → ℝ) (hx : ∀ n, |x n| ≤ 1) :
    |WaveLib.FIR.tapOutput ![(1 : ℝ), -1]
      (WaveLib.FIR.tapOutput ![(1 : ℝ), 1] x) 2| ≤ 2 := by
  rw [Stage.middle_cancel]
  have a := abs_le.mp (hx 2)
  have b := abs_le.mp (hx 0)
  rw [abs_le]
  constructor <;> linarith

end WaveLib.Verification
