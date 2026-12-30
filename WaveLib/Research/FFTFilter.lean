-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.Research.MertensFixedFFT
import Mathlib.Tactic

/-!
# Fixed-point frequency-domain circular filtering

A native client of the separately Apache-2.0 licensed fixed FFT port
(`WaveLib.Research.MertensFixedFFT`, Hongxiang Lin, Mertens donor).
This independent client uses WaveLib's existing `dftBin` and `idftBin`
through their native Mathlib ZMod equivalences. It proves the exact circular
convolution law, verifies actual integer bin products and then the normalized
inverse FFT with separate deterministic input, multiplication, twiddle and
inverse-rounding allowances. Forward-spectrum approximation bounds are
explicit premises, not assumed zero. Arbitrary-precision integers only;
no finite-word overflow, floating point, streaming or hardware guarantee.
-/

@[expose] public section
open scoped BigOperators
open Finset AddChar
namespace WaveLib.FFTFilter

open WaveLib.FixedFFT WaveLib.Spectrum

/-- Direct circular convolution on the native finite cyclic group. -/
noncomputable def cyclicZMod {N : ℕ} [NeZero N] (h x : ZMod N → ℂ) (k : ZMod N) : ℂ :=
  ∑ a, h a * x (k-a)

/-- Exact convolution law, using Mathlib's existing native transform. -/
theorem dft_cyclicZMod {N : ℕ} [NeZero N] (h x : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (cyclicZMod h x) k = ZMod.dft h k * ZMod.dft x k := by
  simp only [ZMod.dft_apply, cyclicZMod, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Fintype.sum_equiv (Equiv.addRight (-a)) _ _ ?_
  intro j
  change ZMod.stdAddChar (-(j*k)) * (h a * x (j-a)) =
    (ZMod.stdAddChar (-(a*k)) * h a) *
      (ZMod.stdAddChar (-((j + -a)*k)) * x (j + -a))
  rw [show -(j*k) = -(a*k) + -((j + -a)*k) by ring, map_add_eq_mul, sub_eq_add_neg]
  ring

/-- The existing inverse convention exactly recovers circular convolution. -/
theorem native_inverse_product {N : ℕ} [NeZero N] (h x : ZMod N → ℂ) :
    ZMod.dft.symm (fun k => ZMod.dft h k * ZMod.dft x k) = cyclicZMod h x := by
  have he : (fun k => ZMod.dft h k * ZMod.dft x k) = ZMod.dft (cyclicZMod h x) := by
    funext k
    exact (dft_cyclicZMod h x k).symm
  rw [he, LinearEquiv.symm_apply_apply]

/-- Direct circular convolution indexed by WaveLib's existing finite samples. -/
noncomputable def cyclicConvolution {N : ℕ} [NeZero N]
    (h x : Fin N → ℂ) (k : Fin N) : ℂ :=
  ∑ a : Fin N, h a * x ((ZMod.finEquiv N).symm (ZMod.finEquiv N k - ZMod.finEquiv N a))

/-- Native Fin-indexed spectrum multiplication implements direct circular convolution. -/
theorem idft_product_eq_cyclic {N : ℕ} [NeZero N]
    (h x : Fin N → ℂ) (k : Fin N) :
    idftBin (fun j => dftBin h j * dftBin x j) k = cyclicConvolution h x k := by
  let e := ZMod.finEquiv N
  rw [idftBin_eq_native]
  have hprod : (fun j : ZMod N => dftBin h (e.symm j) * dftBin x (e.symm j)) =
      fun j => ZMod.dft (fun a => h (e.symm a)) j *
        ZMod.dft (fun a => x (e.symm a)) j := by
    funext j
    rw [dftBin_eq_native, dftBin_eq_native, RingEquiv.apply_symm_apply]
  rw [hprod, native_inverse_product]
  unfold cyclicZMod cyclicConvolution
  symm
  refine Fintype.sum_equiv e.toEquiv _ _ ?_
  intro a
  change h a * x (e.symm (e k - e a)) =
    h (e.symm (e a)) * x (e.symm (e k - e a))
  rw [RingEquiv.symm_apply_apply]

/-- Executable fixed-point bin multiplication at scale s. -/
def productInput (s : ℕ) (A B : ℕ → Fixed) (i : ℕ) : Fixed :=
  (A i).mul s (B i)

/-- Uniform input/spectrum and rounded-product allowance. -/
noncomputable def productAllowance (s : ℕ) (ea eb MA MB : ℝ) : ℝ :=
  MA * eb + ea * (MB + eb) + 2 / (s : ℝ)

/-- Complex bin-product error with both approximate operands and Euclidean
division rounding, not just the inverse FFT's own rounding budget. -/
theorem fixed_product_error {s : ℕ} (hs : 0 < s) (A B : Fixed)
    {a b : ℂ} {ea eb MA MB : ℝ}
    (ha : ‖a - A.value s‖ ≤ ea) (hb : ‖b - B.value s‖ ≤ eb)
    (hA : ‖a‖ ≤ MA) (hB : ‖b‖ ≤ MB) :
    ‖a * b - (A.mul s B).value s‖ ≤ productAllowance s ea eb MA MB := by
  have hea : 0 ≤ ea := (norm_nonneg _).trans ha
  have hMA : 0 ≤ MA := (norm_nonneg _).trans hA
  have hbVal : ‖B.value s‖ ≤ MB + eb := by
    have hh := norm_add_le b (B.value s - b)
    rw [show b + (B.value s - b) = B.value s by ring, norm_sub_rev] at hh
    linarith only [hh, hB, hb]
  have hp : ‖a * b - A.value s * B.value s‖ ≤ MA * eb + ea * (MB + eb) := by
    rw [show a*b-A.value s*B.value s =
      a*(b-B.value s)+(a-A.value s)*B.value s by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul hA hb (norm_nonneg _) hMA)
      (mul_le_mul ha hbVal (norm_nonneg _) hea)
  unfold productAllowance
  calc
    _ ≤ ‖a*b-A.value s*B.value s‖ + ‖A.value s*B.value s-(A.mul s B).value s‖ := by
      simpa only [dist_eq_norm] using dist_triangle (a*b) (A.value s*B.value s) ((A.mul s B).value s)
    _ ≤ _ := add_le_add hp (Fixed.value_mul_error hs A B)

/-- Every normalized executable inverse-bin output has a deterministic error
bound after fixed-point spectral filtering, including product rounding. -/
theorem inverse_product_error {s : ℕ} (hs : 0 < s) (twiddle : ℕ → ℕ → Fixed)
    (d : ℕ) (X Y : Fin (2^d) → ℂ) (A B : ℕ → Fixed) {ea eb et MA MB : ℝ}
    (hTw : ∀ l < d, ∀ j < 2^l, ‖root (l+1)^j - (twiddle l j).value s‖ ≤ et)
    (ha : ∀ i : Fin (2^d), ‖X i - (A i.val).value s‖ ≤ ea)
    (hb : ∀ i : Fin (2^d), ‖Y i - (B i.val).value s‖ ≤ eb)
    (hA : ∀ i : Fin (2^d), ‖X i‖ ≤ MA)
    (hB : ∀ i : Fin (2^d), ‖Y i‖ ≤ MB)
    (k : Fin (2^d)) :
    ‖idftBin (fun i => X i * Y i) k -
      ((fft s twiddle d (productInput s A B)).getD k.val default).value s / ((2^d : ℕ) : ℂ)‖
      ≤ error s (productAllowance s ea eb MA MB) et (MA * MB) d / ((2^d : ℕ) : ℝ) := by
  apply inverse_error hs twiddle d (fun i => X i * Y i) (productInput s A B) hTw _ _ k
  · intro i
    exact fixed_product_error hs (A i.val) (B i.val) (ha i) (hb i) (hA i) (hB i)
  · intro i
    rw [norm_mul]
    exact mul_le_mul (hA i) (hB i) (norm_nonneg _) ((norm_nonneg _).trans (hA i))

/-- Native time-domain circular filtering, with certified forward spectral
approximations as premises and actual integer inverse-transform execution.
No unknown forward approximation is silently replaced by exact data. -/
theorem circular_filter_error {s : ℕ} (hs : 0 < s) (twiddle : ℕ → ℕ → Fixed)
    (d : ℕ) [NeZero (2^d)] (h x : Fin (2^d) → ℂ) (A B : ℕ → Fixed)
    {ea eb et MA MB : ℝ}
    (hTw : ∀ l < d, ∀ j < 2^l, ‖root (l+1)^j - (twiddle l j).value s‖ ≤ et)
    (ha : ∀ i : Fin (2^d), ‖dftBin h i - (A i.val).value s‖ ≤ ea)
    (hb : ∀ i : Fin (2^d), ‖dftBin x i - (B i.val).value s‖ ≤ eb)
    (hA : ∀ i : Fin (2^d), ‖dftBin h i‖ ≤ MA)
    (hB : ∀ i : Fin (2^d), ‖dftBin x i‖ ≤ MB)
    (k : Fin (2^d)) :
    ‖cyclicConvolution h x k -
      ((fft s twiddle d (productInput s A B)).getD k.val default).value s / ((2^d : ℕ) : ℂ)‖
      ≤ error s (productAllowance s ea eb MA MB) et (MA * MB) d / ((2^d : ℕ) : ℝ) := by
  rw [← idft_product_eq_cyclic]
  exact inverse_product_error hs twiddle d (dftBin h) (dftBin x) A B hTw ha hb hA hB k

/-- Actual length-two product + inverse transform of bins (1,1) and (3,-1).
Raw integer results represent the unnormalized values (2,4) at scale eight. -/
theorem two_bin_filter_control :
    fft 8 (fun _ _ => ⟨8, 0⟩) 1
      (productInput 8 (fun _ => ⟨8, 0⟩)
        (fun i => if i = 0 then ⟨24, 0⟩ else ⟨-8, 0⟩)) =
      #[⟨16, 0⟩, ⟨32, 0⟩] := by decide

/-- Omitting product rounding is unsound: exact scale-two half-unit bins
multiply to 1/4, which is rounded to zero before the inverse butterfly.
The exact inverse sample at zero is 1/4, even with exact input bins and
exact length-two twiddle. The normalized computed array is identically zero. -/
theorem product_rounding_counterexample :
    fft 2 (fun _ _ => ⟨2, 0⟩) 1
      (productInput 2 (fun _ => ⟨1, 0⟩) (fun _ => ⟨1, 0⟩)) =
      #[⟨0, 0⟩, ⟨0, 0⟩] ∧
    idftBin (fun _ : Fin 2 => (1/2:ℂ) * (1/2:ℂ)) 0 = 1/4 := by
  constructor
  · decide
  · norm_num [idftBin, WaveLib.Frequency.phasor, Fin.sum_univ_two]

end WaveLib.FFTFilter
