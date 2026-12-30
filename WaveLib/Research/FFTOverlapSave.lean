-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.Research.FFTFilter
public import WaveLib.FIR.OverlapSave
import Mathlib.Tactic

/-!
# Certified fixed-point overlap-save samples

Compose the verified native finite circular FFT filter with the existing
WaveLib real overlap-save model. A zero-padded B-tap kernel and a 2B-sample
frame agree exactly with the existing circular block. On its retained suffix,
this is the native causal FIR at the original output time. At power-of-two
sizes the executable integer bin-product/inverse FFT error transfers to the
actual retained samples, including the real part of a computed complex result.

All forward-spectrum approximations and twiddle errors are explicit premises.
No IEEE-754, word-size overflow, scheduling, or hardware guarantee is implied.
The first-half falsifier uses the existing exact overlap-save counterexample.
-/

@[expose] public section
open scoped BigOperators
open Finset
namespace WaveLib.FFTOverlapSave

open WaveLib.FFTFilter WaveLib.FixedFFT WaveLib.Spectrum
open WaveLib.FIR WaveLib.FIR.OverlapSave

/-- Embed a real frame as an exact complex frame. -/
noncomputable def complexFrame {N : ℕ} (frame : Fin N → ℝ) (r : Fin N) : ℂ :=
  (frame r : ℂ)

/-- Zero-extend the original B real taps to the full 2B circular frame. -/
noncomputable def paddedKernel {B : ℕ} (h : Fin B → ℝ) (r : Fin (2*B)) : ℂ :=
  if hr : r.val < B then (h ⟨r.val, hr⟩ : ℂ) else 0

private theorem finEquiv_cast {N : ℕ} [NeZero N] (i : Fin N) :
    ZMod.finEquiv N i = (i.val : ZMod N) := by
  apply ZMod.val_injective N
  rw [ZMod.val_natCast_of_lt i.isLt]
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

/-- The group-index subtraction in the native FFT's circular convolution
is exactly the existing overlap-save wrap formula for every tap. -/
theorem cyclic_index_eq_wrapped {B : ℕ} [NeZero (2*B)]
    (k : Fin (2*B)) (m : Fin B) :
    (ZMod.finEquiv (2*B)).symm
      (ZMod.finEquiv (2*B) k -
       ZMod.finEquiv (2*B) (Fin.castLE (show B ≤ 2*B by omega) m)) =
      wrappedIndex k m := by
  apply (ZMod.finEquiv (2*B)).injective
  rw [RingEquiv.apply_symm_apply, finEquiv_cast, finEquiv_cast, finEquiv_cast]
  change (k.val : ZMod (2*B)) - (m.val : ZMod (2*B)) =
    (((k.val + 2*B - m.val) % (2*B) : ℕ) : ZMod (2*B))
  have hm := m.isLt
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]

/-- The zero-padded complex FFT target equals the existing real circular block
at every index, not only at the retained suffix. -/
theorem padded_cyclic_eq {B : ℕ} [NeZero (2*B)]
    (h : Fin B → ℝ) (frame : Fin (2*B) → ℝ) (k : Fin (2*B)) :
    cyclicConvolution (paddedKernel h) (complexFrame frame) k =
      (circularBlock h frame k : ℂ) := by
  let g : ℕ → ℂ := fun a =>
    if ha : a < B then (h ⟨a, ha⟩ : ℂ) * (frame (wrappedIndex k ⟨a, ha⟩) : ℂ) else 0
  calc
    _ = ∑ a : Fin (2*B), g a.val := by
      unfold cyclicConvolution
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : a.val < B
      · have hi : Fin.castLE (show B ≤ 2*B by omega) (⟨a.val, ha⟩ : Fin B) = a := Fin.ext rfl
        have hr := cyclic_index_eq_wrapped k (⟨a.val, ha⟩ : Fin B)
        rw [hi] at hr
        rw [paddedKernel, dite_eq_left ha, hr]
        simp [complexFrame, g, ha]
      · simp [paddedKernel, g, ha]
    _ = ∑ a ∈ Finset.range (2*B), g a := Fin.sum_univ_eq_sum_range g _
    _ = ∑ a ∈ Finset.range B, g a := by
      rw [show 2*B = B+B by omega, Finset.sum_range_add]
      have hz : (∑ a ∈ Finset.range B, g (B+a)) = 0 := by
        apply Finset.sum_eq_zero
        intro a _
        have ha : ¬ B+a < B := by omega
        simp [g, ha]
      rw [hz, add_zero]
    _ = ∑ m : Fin B, g m.val := (Fin.sum_univ_eq_sum_range g _).symm
    _ = _ := by
      unfold circularBlock
      push_cast
      apply Finset.sum_congr rfl
      intro m _
      simp [g, m.isLt]

/-- The native exact frequency-domain output implements circular convolution
using the same padded kernel and frame, including first-half circular alias. -/
theorem padded_inverse_eq_circular {B : ℕ} [NeZero (2*B)]
    (h : Fin B → ℝ) (frame : Fin (2*B) → ℝ) (k : Fin (2*B)) :
    idftBin (fun r => dftBin (paddedKernel h) r * dftBin (complexFrame frame) r) k =
      (circularBlock h frame k : ℂ) := by
  rw [idft_product_eq_cyclic, padded_cyclic_eq]

/-- The circular convolution adapter is invariant under a change of the
definition of its finite length, without changing any sample values. -/
theorem cyclic_cast {N M : ℕ} [NeZero N] [NeZero M] (hNM : N = M)
    (h x : Fin N → ℂ) (k : Fin N) :
    cyclicConvolution (fun i : Fin M => h (Fin.cast hNM.symm i))
      (fun i : Fin M => x (Fin.cast hNM.symm i)) (Fin.cast hNM k) =
      cyclicConvolution h x k := by
  subst M
  rfl

/-- Matching the existing B+ B frame width to a radix-two length. -/
theorem power_width (d : ℕ) : 2 * 2^d = 2^(d+1) := by
  rw [pow_succ, Nat.mul_comm]

/-- Power-of-two zero-padded native tap vector. -/
noncomputable def powerKernel (d : ℕ) (h : Fin (2^d) → ℝ)
    (r : Fin (2^(d+1))) : ℂ :=
  paddedKernel h (Fin.cast (power_width d).symm r)

/-- Power-of-two frame, with the existing zero-padding before time zero. -/
noncomputable def powerFrame (d : ℕ) (x : ℕ → ℝ) (j : ℕ)
    (r : Fin (2^(d+1))) : ℂ :=
  complexFrame (inputFrame (B := 2^d) x j) (Fin.cast (power_width d).symm r)

/-- Power-of-two index of a retained output sample. -/
def powerRetained (d : ℕ) (i : Fin (2^d)) : Fin (2^(d+1)) :=
  Fin.cast (power_width d) (retainedIndex i)

/-- The exact retained output time and original causal FIR agree. -/
theorem retained_power_exact (d : ℕ) [NeZero (2^(d+1))]
    (h : Fin (2^d) → ℝ) (x : ℕ → ℝ) (j : ℕ) (i : Fin (2^d)) :
    cyclicConvolution (powerKernel d h) (powerFrame d x j) (powerRetained d i) =
      (tapOutput h x (j * 2^d + i.val) : ℂ) := by
  let _ : NeZero (2 * 2^d) := ⟨by positivity⟩
  unfold powerKernel powerFrame powerRetained
  rw [cyclic_cast, padded_cyclic_eq, retained_exact]

/-- A native retained overlap-save sample is certified against the executable
product-plus-inverse FFT, after the exact 1/N normalization. Forward
spectral errors refer to the actual padded taps and actual delayed frame. -/
theorem retained_fft_complex_error {s : ℕ} (hs : 0 < s)
    (twiddle : ℕ → ℕ → Fixed) (d : ℕ) [NeZero (2^(d+1))]
    (h : Fin (2^d) → ℝ) (x : ℕ → ℝ) (j : ℕ) (i : Fin (2^d))
    (A B : ℕ → Fixed) {ea eb et MA MB : ℝ}
    (hTw : ∀ l < d+1, ∀ r < 2^l, ‖root (l+1)^r - (twiddle l r).value s‖ ≤ et)
    (ha : ∀ r : Fin (2^(d+1)), ‖dftBin (powerKernel d h) r - (A r.val).value s‖ ≤ ea)
    (hb : ∀ r : Fin (2^(d+1)), ‖dftBin (powerFrame d x j) r - (B r.val).value s‖ ≤ eb)
    (hA : ∀ r : Fin (2^(d+1)), ‖dftBin (powerKernel d h) r‖ ≤ MA)
    (hB : ∀ r : Fin (2^(d+1)), ‖dftBin (powerFrame d x j) r‖ ≤ MB) :
    ‖(tapOutput h x (j*2^d+i.val) : ℂ) -
      ((fft s twiddle (d+1) (productInput s A B)).getD (powerRetained d i).val default).value s /
        ((2^(d+1) : ℕ) : ℂ)‖
      ≤ error s (productAllowance s ea eb MA MB) et (MA * MB) (d+1) /
        ((2^(d+1) : ℕ) : ℝ) := by
  rw [← retained_power_exact d h x j i]
  exact circular_filter_error hs twiddle (d+1) (powerKernel d h) (powerFrame d x j)
    A B hTw ha hb hA hB (powerRetained d i)

/-- Reading the real part of the executable output preserves the same
error certificate against the original real causal FIR sample. -/
theorem retained_fft_real_error {s : ℕ} (hs : 0 < s)
    (twiddle : ℕ → ℕ → Fixed) (d : ℕ) [NeZero (2^(d+1))]
    (h : Fin (2^d) → ℝ) (x : ℕ → ℝ) (j : ℕ) (i : Fin (2^d))
    (A B : ℕ → Fixed) {ea eb et MA MB : ℝ}
    (hTw : ∀ l < d+1, ∀ r < 2^l, ‖root (l+1)^r - (twiddle l r).value s‖ ≤ et)
    (ha : ∀ r : Fin (2^(d+1)), ‖dftBin (powerKernel d h) r - (A r.val).value s‖ ≤ ea)
    (hb : ∀ r : Fin (2^(d+1)), ‖dftBin (powerFrame d x j) r - (B r.val).value s‖ ≤ eb)
    (hA : ∀ r : Fin (2^(d+1)), ‖dftBin (powerKernel d h) r‖ ≤ MA)
    (hB : ∀ r : Fin (2^(d+1)), ‖dftBin (powerFrame d x j) r‖ ≤ MB) :
    |tapOutput h x (j*2^d+i.val) -
      (((fft s twiddle (d+1) (productInput s A B)).getD (powerRetained d i).val default).value s /
        ((2^(d+1) : ℕ) : ℂ)).re|
      ≤ error s (productAllowance s ea eb MA MB) et (MA * MB) (d+1) /
        ((2^(d+1) : ℕ) : ℝ) := by
  let y := ((fft s twiddle (d+1) (productInput s A B)).getD
    (powerRetained d i).val default).value s / ((2^(d+1) : ℕ) : ℂ)
  change |tapOutput h x (j*2^d+i.val) - y.re| ≤ _
  have he := retained_fft_complex_error hs twiddle d h x j i A B hTw ha hb hA hB
  change ‖(tapOutput h x (j*2^d+i.val) : ℂ) - y‖ ≤ _ at he
  have hr : |tapOutput h x (j*2^d+i.val) - y.re| ≤
      ‖(tapOutput h x (j*2^d+i.val) : ℂ) - y‖ := by
    simpa only [Complex.sub_re, Complex.ofReal_re] using
      Complex.abs_re_le_norm ((tapOutput h x (j*2^d+i.val) : ℂ) - y)
  exact hr.trans he

/-- Concrete exact alias falsifier, now expressed in the native DFT:
zero padding alone does not make the first half causally valid. -/
theorem first_half_fft_alias :
    idftBin (fun r => dftBin (paddedKernel (![0, 1] : Fin 2 → ℝ)) r *
      dftBin (complexFrame (inputFrame (B := 2) (fun n => if n = 1 then 1 else 0) 0)) r)
      (0 : Fin 4) = 1 ∧
    tapOutput (![0, 1] : Fin 2 → ℝ) (fun n => if n = 1 then 1 else 0) 0 = 0 := by
  constructor
  · rw [padded_inverse_eq_circular]
    exact_mod_cast first_half_wrap_falsifier.1
  · exact first_half_wrap_falsifier.2

/-- Integer-array control for the opposite quarter-turn spectra that appear
in the preceding four-sample alias experiment. Every bin product is one;
the raw inverse array represents (4,0,0,0), prior to division by four. -/
theorem opposite_quarter_turn_control :
    fft 8 (fun _ r => if r = 1 then ⟨0, 8⟩ else ⟨8, 0⟩) 2
      (productInput 8
        (fun r => if r = 0 then ⟨8, 0⟩ else if r = 1 then ⟨0, -8⟩
          else if r = 2 then ⟨-8, 0⟩ else ⟨0, 8⟩)
        (fun r => if r = 0 then ⟨8, 0⟩ else if r = 1 then ⟨0, 8⟩
          else if r = 2 then ⟨-8, 0⟩ else ⟨0, -8⟩)) =
      #[⟨32, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩] := by decide

end WaveLib.FFTOverlapSave
