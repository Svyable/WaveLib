/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: 0BSD
Authors: Sven Hardy Benson
-/
module

public import WaveLib.Seed.FIR

/-!
# Exact overlap-save partition alignment

Inspired by Michael Jancsy's ConjureDSPLib, pinned at
`88f8ac18fc9c5294af2eb39686f107ade7515f47`, particularly its exact
`circular_real_partition` and `filterOut_real_eq_convolution` results in
`proofs/ConjureDSPLib/Convolution/Exact.lean`. The present independent
finite-index argument uses WaveLib's existing causal delay and FIR model.
It applies to every positive block width (not only powers of two), provides
an exact arbitrary-partition assembly, and a conditional additive error
ledger for the retained output sample. No ConjureDSPLib source is copied.

The block is a mathematical circular convolution of a 2B input frame and
B nonzero tap positions, equivalent to zero-padding the taps to 2B. Only
its second half is retained. An FFT implementation must independently
certify its normalization, transform, bin products and rounding error;
this module makes no Rust, IEEE-754, latency scheduling or hardware claim.
-/

@[expose] public section
noncomputable section

open Finset
open scoped BigOperators

namespace WaveLib.FIR.OverlapSave

/-- Circular source index for one of the first B taps in a 2B-sample frame. -/
def wrappedIndex {B : ℕ} (k : Fin (2 * B)) (m : Fin B) : Fin (2 * B) :=
  ⟨(k.val + 2 * B - m.val) % (2 * B), Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩

/-- The retained second-half sample of a circular convolution block. -/
def retainedIndex {B : ℕ} (i : Fin B) : Fin (2 * B) :=
  ⟨B + i.val, by have hi := i.isLt; omega⟩

/-- Previous and current input blocks in one frame, zero-padded before time zero. -/
def inputFrame {B : ℕ} (x : ℕ → ℝ) (j : ℕ) (r : Fin (2 * B)) : ℝ :=
  WaveLib.Sampling.delay B x (j * B + r.val)

/-- Direct circular convolution against the zero-padded B-tap partition. -/
def circularBlock {B : ℕ} (h : Fin B → ℝ) (frame : Fin (2 * B) → ℝ)
    (k : Fin (2 * B)) : ℝ :=
  ∑ m, h m * frame (wrappedIndex k m)

/-- No circular wrap occurs at a retained sample. -/
theorem wrapped_retained {B : ℕ} (i m : Fin B) :
    (wrappedIndex (retainedIndex i) m).val = B + i.val - m.val := by
  change (B + i.val + 2 * B - m.val) % (2 * B) = B + i.val - m.val
  have hi := i.isLt
  have hm := m.isLt
  have h : B + i.val + 2 * B - m.val = (B + i.val - m.val) + 2 * B := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Each retained circular output equals the native causal FIR sample,
including the first block's startup zero padding. No transform is assumed. -/
theorem retained_exact {B : ℕ} (h : Fin B → ℝ) (x : ℕ → ℝ) (j : ℕ) (i : Fin B) :
    circularBlock h (inputFrame x j) (retainedIndex i) =
      tapOutput h x (j * B + i.val) := by
  unfold circularBlock tapOutput
  refine sum_congr rfl fun m _ => ?_
  rw [inputFrame, wrapped_retained]
  have hi := i.isLt
  have hm := m.isLt
  by_cases hs : m.val ≤ j * B + i.val
  · have ht : B ≤ j * B + (B + i.val - m.val) := by omega
    rw [WaveLib.Sampling.delay, ite_eq_left ht, WaveLib.Sampling.delay, ite_eq_left hs,
      show j * B + (B + i.val - m.val) - B = j * B + i.val - m.val by omega]
  · have ht : ¬ B ≤ j * B + (B + i.val - m.val) := by omega
    simp [WaveLib.Sampling.delay, ht, hs]

/-- The p-th consecutive B-tap partition contributes at output block j.
Partitions still beyond the observed time are silent. -/
def partitionOutput {B : ℕ} (h x : ℕ → ℝ) (j p : ℕ) (i : Fin B) : ℝ :=
  if p ≤ j then
    circularBlock (fun m => h (p * B + m.val)) (inputFrame x (j - p)) (retainedIndex i)
  else 0

/-- A partition output is exactly its contribution at the original causal
tap delays, including the future-partition zero branch. -/
theorem partition_exact {B : ℕ} (h x : ℕ → ℝ) (j p : ℕ) (i : Fin B) :
    partitionOutput h x j p i =
      ∑ m : Fin B, h (p * B + m.val) *
        WaveLib.Sampling.delay (p * B + m.val) x (j * B + i.val) := by
  unfold partitionOutput
  by_cases hp : p ≤ j
  · rw [ite_eq_left hp, retained_exact, tapOutput]
    have hj : j * B = (j - p) * B + p * B := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hp]
    refine sum_congr rfl fun m _ => ?_
    rw [hj]
    by_cases hm : m.val ≤ (j - p) * B + i.val
    · have hh : p * B + m.val ≤ (j - p) * B + p * B + i.val := by omega
      rw [WaveLib.Sampling.delay, ite_eq_left hm, WaveLib.Sampling.delay, ite_eq_left hh,
        show (j - p) * B + p * B + i.val - (p * B + m.val) =
          (j - p) * B + i.val - m.val by omega]
    · have hh : ¬ p * B + m.val ≤ (j - p) * B + p * B + i.val := by omega
      simp [WaveLib.Sampling.delay, hm, hh]
  · rw [ite_eq_right hp]
    symm
    refine sum_eq_zero fun m _ => ?_
    have hj := Nat.mul_le_mul_right B (show j + 1 ≤ p by omega)
    rw [Nat.succ_mul] at hj
    have hi := i.isLt
    have hn : ¬ p * B + m.val ≤ j * B + i.val := by omega
    simp [WaveLib.Sampling.delay, hn]

private theorem sum_equal_blocks (B P : ℕ) (g : ℕ → ℝ) :
    (∑ p ∈ range P, ∑ m ∈ range B, g (p * B + m)) =
      ∑ k ∈ range (P * B), g k := by
  induction P with
  | zero => simp
  | succ P ih =>
    calc
      _ = (∑ p ∈ range P, ∑ m ∈ range B, g (p * B + m)) +
          ∑ m ∈ range B, g (P * B + m) := sum_range_succ _ _
      _ = (∑ k ∈ range (P * B), g k) + ∑ m ∈ range B, g (P * B + m) := by rw [ih]
      _ = ∑ k ∈ range (P * B + B), g k := (sum_range_add g _ _).symm
      _ = _ := by rw [Nat.succ_mul]

/-- Summing P overlap-save partitions gives exactly the existing P*B-tap FIR
at the original output time, without added sample latency. -/
theorem all_partitions_exact {B : ℕ} (P : ℕ) (h x : ℕ → ℝ) (j : ℕ) (i : Fin B) :
    (∑ p ∈ range P, partitionOutput h x j p i) =
      tapOutput (fun k : Fin (P * B) => h k.val) x (j * B + i.val) := by
  rw [tapOutput]
  simp_rw [partition_exact]
  calc
    _ = ∑ p ∈ range P, ∑ m ∈ range B, h (p * B + m) *
        WaveLib.Sampling.delay (p * B + m) x (j * B + i.val) := by
      refine sum_congr rfl fun p _ => ?_
      exact Fin.sum_univ_eq_sum_range (fun m => h (p * B + m) *
        WaveLib.Sampling.delay (p * B + m) x (j * B + i.val)) B
    _ = ∑ k ∈ range (P * B), h k * WaveLib.Sampling.delay k x (j * B + i.val) :=
      sum_equal_blocks B P (fun k => h k * WaveLib.Sampling.delay k x (j * B + i.val))
    _ = _ := (Fin.sum_univ_eq_sum_range
      (fun k => h k * WaveLib.Sampling.delay k x (j * B + i.val)) (P * B)).symm

/-- Conditional implementation-error ledger. The caller supplies a bound
for each active circular block; future partitions are forced to zero
and consume no error budget. Summation is exact in the real model,
so a rounded final accumulation needs its own separate error allowance. -/
theorem partition_error_budget {B : ℕ} (P : ℕ) (h x : ℕ → ℝ) (j : ℕ) (i : Fin B)
    (approx ε : ℕ → ℝ)
    (herr : ∀ p < P, p ≤ j → |approx p - circularBlock (fun m : Fin B => h (p * B + m.val))
      (inputFrame x (j - p)) (retainedIndex i)| ≤ ε p) :
    |(∑ p ∈ range P, if p ≤ j then approx p else 0) -
      tapOutput (fun k : Fin (P * B) => h k.val) x (j * B + i.val)| ≤
      ∑ p ∈ range P, if p ≤ j then ε p else 0 := by
  rw [← all_partitions_exact P h x j i, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
  by_cases ha : p ≤ j
  · simpa only [partitionOutput, ite_eq_left ha] using herr p (mem_range.mp hp) ha
  · simp [partitionOutput, ha]

/-- An error in the final accumulator can be added separately to the active
partition budget. The result does not assume exact machine summation. -/
theorem partition_accumulator_error {B : ℕ} (P : ℕ) (h x : ℕ → ℝ) (j : ℕ) (i : Fin B)
    (approx ε : ℕ → ℝ) (actual accError : ℝ)
    (herr : ∀ p < P, p ≤ j → |approx p - circularBlock (fun m : Fin B => h (p * B + m.val))
      (inputFrame x (j - p)) (retainedIndex i)| ≤ ε p)
    (hacc : |actual - ∑ p ∈ range P, if p ≤ j then approx p else 0| ≤ accError) :
    |actual - tapOutput (fun k : Fin (P * B) => h k.val) x (j * B + i.val)| ≤
      accError + ∑ p ∈ range P, if p ≤ j then ε p else 0 :=
  (abs_sub_le _ _ _).trans (add_le_add hacc (partition_error_budget P h x j i approx ε herr))

/-- Startup: the unretained first half can wrap a future sample into what
would otherwise be silent time. This demonstrates why it must be discarded. -/
theorem first_half_wrap_falsifier :
    circularBlock (![0, 1] : Fin 2 → ℝ)
      (inputFrame (fun n => if n = 1 then 1 else 0) 0) (0 : Fin 4) = 1 ∧
    tapOutput (![0, 1] : Fin 2 → ℝ) (fun n => if n = 1 then 1 else 0) 0 = 0 := by
  norm_num [circularBlock, wrappedIndex, inputFrame, tapOutput,
    WaveLib.Sampling.delay, Fin.sum_univ_two]

/-- A four-tap impulse response, split into two two-sample blocks, preserves
the first sample of the second block exactly at time two. -/
theorem two_partition_impulse :
    (∑ p ∈ range 2, partitionOutput (fun n => (n : ℝ) + 1)
      (fun n => if n = 0 then 1 else 0) 1 p (0 : Fin 2)) = 3 := by
  rw [all_partitions_exact]
  norm_num [tapOutput, WaveLib.Sampling.delay, Fin.sum_univ_succ]

end WaveLib.FIR.OverlapSave
