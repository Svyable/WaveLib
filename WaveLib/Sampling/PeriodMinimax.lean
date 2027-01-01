-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.Sampling.PeriodCollision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact sample and error thresholds for a bounded unknown period -/

@[expose] public noncomputable section
namespace WaveLib.Period
open Finset

/-- Constant drift plus a periodic first difference gives constant block means.
For log-duration ratios, f is the periodic part of the log duration. -/
theorem fits_echo {z f : ℕ → ℝ} {N p : ℕ} {a ε : ℝ}
    (hf : ∀ j, f (j + p) = f j)
    (hz : ∀ i, i < N → |z i - (a + (f i - f (i+1)))| ≤ ε) :
    Fits z N p a ε := by
  refine ⟨fun i => a + (f i - f (i+1)), hz, fun j _ => ?_⟩
  have htel : (∑ i ∈ range p, (f (j+i) - f (j+i+1))) = 0 := by
    simpa only [Nat.add_assoc, Nat.add_zero, hf, sub_self] using
      (sum_range_sub' (fun i => f (j+i)) p)
  rw [sum_add_distrib, htel, add_zero, sum_const, card_range, nsmul_eq_mul]

/-- Zero extension keeps all reads inside the finite observation interface. -/
def finiteRecover (k : ℕ) {N : ℕ} (z : Fin N → ℝ) : ℝ :=
  recover k (fun i => if hi : i < N then z ⟨i, hi⟩ else 0)

/-- A decoder has only the N observed readings available. -/
def Guarantees (k N : ℕ) (ε R : ℝ) (d : (Fin N → ℝ) → ℝ) : Prop :=
  ∀ (z : ℕ → ℝ) (p : ℕ) (a : ℝ), p ∈ periods k → Fits z N p a ε →
    |d (fun i => z i.val) - a| ≤ R

theorem finiteRecover_guarantees {k N : ℕ} (ε : ℝ) (hN : 2*k+2 ≤ N) :
    Guarantees k N ε ε (finiteRecover k) := by
  intro z p a hp h
  obtain ⟨x, hx, hs⟩ := h
  unfold finiteRecover
  refine Fits.recover_bound ?_ hp hN
  refine ⟨x, ?_, hs⟩
  intro i hi
  simpa only [dite_eq_left hi] using hx i hi

/-- No amount of sampling removes an adversarial constant bias. -/
theorem Guarantees.noise_floor {k N : ℕ} {ε R : ℝ} (hε : 0 ≤ ε)
    {d : (Fin N → ℝ) → ℝ} (hd : Guarantees k N ε R d) : ε ≤ R := by
  have h (a : ℝ) (ha : |a| ≤ ε) : |d (fun _ => 0) - a| ≤ R := by
    refine hd (fun _ => 0) 1 a (mem_Icc.mpr ⟨le_rfl, by omega⟩) ?_
    exact ⟨fun _ => a, fun _ _ => by simpa using ha, fun _ _ => by simp⟩
  have h₁ := (abs_le.mp (h ε (abs_of_nonneg hε).le)).1
  have h₂ := (abs_le.mp (h (-ε) (by rw [abs_neg, abs_of_nonneg hε]))).2
  linarith

/-- For K = k+2, a finite uniform guarantee exists exactly at sample counts
N ≥ 2K−2 and error budgets R ≥ ε. There is no amplitude bound. -/
theorem recovery_iff (k N : ℕ) {ε R : ℝ} (hε : 0 ≤ ε) :
    (∃ d, Guarantees k N ε R d) ↔ 2*k+2 ≤ N ∧ ε ≤ R := by
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨?_, hd.noise_floor hε⟩
    by_contra hN
    obtain ⟨z, p, a, hp, hk, h, hbad⟩ := short_record_impossible k
      (N := N) (by omega) hε (fun z => d (fun i => z i.val)) R
    exact hbad.not_ge (hd z p a (mem_Icc.mpr ⟨hp, hk⟩) h)
  · rintro ⟨hN, hR⟩
    exact ⟨finiteRecover k, fun z p a hp h =>
      (finiteRecover_guarantees ε hN z p a hp h).trans hR⟩

end WaveLib.Period
