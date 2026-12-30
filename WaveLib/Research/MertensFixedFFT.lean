/-
Source author: Hongxiang Lin (2026).
SPDX-License-Identifier: Apache-2.0

Adapted from Hongxiang Lin's mertens-lean-rh, exact commit
71e0416635c3283161fa99436a2a89f5350acd92, Apache-2.0.
Original source paths:
  inputs/runs/mertens-adaptive-20261130/fft/FixedComplex.lean
    blob c5f6ad1332c77873f35f6a27bdd2f287325bfe1b
  inputs/runs/mertens-adaptive-20261130/fft/FixedRadix.lean
    blob f782ce322a5d5870901c3e535393291f4db961ae
  inputs/runs/mertens-kernel-20261130/phases/MertensFourierTaylor.lean
    blob 1c19adf23339cb046941841be2c7d0761bf3fb70

Changes: extracted only fixed-point arithmetic, phase, radix and butterfly
lemmas, adapted imports, namespace and module exposure to WaveLib, and added
the native inverse-spectrum adapter and integer control examples. No
Mertens numerical certificates or RH-dependent theorem copied here.
See licenses/MertensFFT-Apache-2.0.txt and source attribution.
-/
module

public import WaveLib.Seed.NativeFourier
import Mathlib.Tactic

/-!
# Fixed-point radix-two inverse spectrum

The supplied positive-sign twiddle table is evaluated using exact integer
arithmetic with Euclidean division. Every output bin has a deterministic
conditional error bound in terms of input, twiddle and rounding allowances.
The adapter consumes the existing WaveLib inverse DFT, including its 1/N
normalization. This is arbitrary-precision integer code, not a guarantee for
hardware overflow, floating point, certificate-table generation or full
the donor's number-theoretic proof. The twiddle bound is a hypothesis.
-/

@[expose] public section
open scoped BigOperators
open Complex

namespace WaveLib.FixedFFT

noncomputable def unitPhase (s : ℝ) : ℂ := Complex.exp ((s : ℂ) * Complex.I)

@[simp] theorem norm_unitPhase (s : ℝ) : ‖unitPhase s‖ = 1 := by
  simp [unitPhase, Complex.norm_exp]

theorem unitPhase_add (a b : ℝ) : unitPhase (a+b) = unitPhase a * unitPhase b := by
  simp [unitPhase, Complex.ofReal_add, add_mul, Complex.exp_add]

/-- Propagate input, twiddle, and rounding errors across a radix-two butterfly. -/
theorem butterfly_error {a b A B w W x y : ℂ} {ea eb ew rounding : ℝ}
    (hw : ‖w‖ = 1) (ha : ‖a-A‖ ≤ ea) (hb : ‖b-B‖ ≤ eb) (hW : ‖w-W‖ ≤ ew)
    (hx : ‖(A+W*B)-x‖ ≤ rounding) (hy : ‖(A-W*B)-y‖ ≤ rounding) :
    ‖(a+w*b)-x‖ ≤ ea + eb + ew * ‖B‖ + rounding ∧
    ‖(a-w*b)-y‖ ≤ ea + eb + ew * ‖B‖ + rounding := by
  have hprod : ‖w*b-W*B‖ ≤ eb + ew * ‖B‖ := by
    rw [show w*b-W*B = w*(b-B)+(w-W)*B by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hw, one_mul]
    exact add_le_add hb (mul_le_mul_of_nonneg_right hW (norm_nonneg _))
  have hadd : ‖(a+w*b)-(A+W*B)‖ ≤ ea + (eb + ew*‖B‖) := by
    rw [show (a+w*b)-(A+W*B) = (a-A)+(w*b-W*B) by ring]
    exact (norm_add_le _ _).trans (add_le_add ha hprod)
  have hsub : ‖(a-w*b)-(A-W*B)‖ ≤ ea + (eb + ew*‖B‖) := by
    rw [show (a-w*b)-(A-W*B) = (a-A)-(w*b-W*B) by ring]
    exact (norm_sub_le _ _).trans (add_le_add ha hprod)
  have hp := dist_triangle (a+w*b) (A+W*B) x
  have hn := dist_triangle (a-w*b) (A-W*B) y
  simp only [dist_eq_norm] at hp hn
  constructor <;> linarith only [hp, hn, hadd, hsub, hx, hy]

/-- The positive-sign discrete transform, with the primitive phase supplied explicitly. -/
noncomputable def radixDFT (n : ℕ) (w : ℂ) (f : ℕ → ℂ) (j : ℕ) : ℂ :=
  ∑ a ∈ Finset.range n, f a * w^(a*j)

private lemma sum_range_even_odd {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    (∑ a ∈ Finset.range (2*n), f a) = ∑ a ∈ Finset.range n, (f (2*a) + f (2*a+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    rw [Finset.sum_range_succ]
    exact add_assoc ..

/-- Decimation in time for the exact discrete transform. -/
theorem radixDFT_split (n j : ℕ) (w : ℂ) (f : ℕ → ℂ) :
    radixDFT (2*n) w f j = radixDFT n (w^2) (fun a => f (2*a)) j +
      w^j * radixDFT n (w^2) (fun a => f (2*a+1)) j := by
  unfold radixDFT
  rw [sum_range_even_odd, Finset.sum_add_distrib, Finset.mul_sum]
  have he (a : ℕ) : w^(2*a*j) = (w^2)^(a*j) := by
    rw [show 2*a*j = 2*(a*j) by ring, pow_mul]
  have ho (a : ℕ) : w^((2*a+1)*j) = (w^2)^(a*j)*w^j := by
    rw [show (2*a+1)*j = 2*a*j+j by ring, pow_add, he]
  simp only [he, ho]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- The two transforms of half length yield the two output bins of a radix-two butterfly. -/
theorem radixDFT_butterfly (n j : ℕ) (w : ℂ) (f : ℕ → ℂ) (hw : w^n = -1) :
    let a := radixDFT n (w^2) (fun i => f (2*i)) j
    let b := radixDFT n (w^2) (fun i => f (2*i+1)) j
    radixDFT (2*n) w f j = a+w^j*b ∧ radixDFT (2*n) w f (j+n) = a-w^j*b := by
  dsimp only
  have h2 : (w^2)^n = 1 := by rw [← pow_mul, Nat.mul_comm 2 n, pow_mul, hw]; norm_num
  have hperiod (g : ℕ → ℂ) : radixDFT n (w^2) g (j+n) = radixDFT n (w^2) g j := by
    unfold radixDFT
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Nat.mul_add, pow_add, Nat.mul_comm a n, pow_mul (w^2) n a, h2, one_pow, mul_one]
  refine ⟨radixDFT_split n j w f, ?_⟩
  rw [radixDFT_split, hperiod, hperiod, pow_add, hw]
  ring

/-- A positive-sign primitive angle supplies the half-period hypothesis. -/
theorem unitPhase_half_period {n : ℕ} (hn : 0 < n) :
    unitPhase (Real.pi/(n:ℝ))^n = -1 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have he (s : ℝ) : unitPhase ((n:ℝ)*s) = unitPhase s ^ n := by
    unfold unitPhase
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc, Complex.exp_nat_mul]
  rw [← he, show (n:ℝ)*(Real.pi/(n:ℝ)) = Real.pi by field_simp [hn']]
  exact Complex.exp_pi_mul_I

/-- Two numerators at a common positive integer denominator. -/
structure Fixed where
  re : ℤ
  im : ℤ
  deriving Inhabited, Repr, DecidableEq

namespace Fixed

noncomputable def value (scale : ℕ) (a : Fixed) : ℂ :=
  ⟨(a.re : ℝ) / scale, (a.im : ℝ) / scale⟩

def add (a b : Fixed) : Fixed := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : Fixed) : Fixed := ⟨a.re - b.re, a.im - b.im⟩

def mul (scale : ℕ) (a b : Fixed) : Fixed :=
  ⟨(a.re * b.re - a.im * b.im) / scale,
    (a.re * b.im + a.im * b.re) / scale⟩

@[simp] theorem value_add (scale : ℕ) (a b : Fixed) :
    value scale (a.add b) = value scale a + value scale b := by
  apply Complex.ext <;> simp [value, add, add_div]

@[simp] theorem value_sub (scale : ℕ) (a b : Fixed) :
    value scale (a.sub b) = value scale a - value scale b := by
  apply Complex.ext <;> simp [value, sub, sub_div]

private theorem floor_error (s : ℕ) (hs : 0 < s) (a : ℤ) :
    |(a : ℝ) / (s : ℝ)^2 - ((a / (s : ℤ) : ℤ) : ℝ) / s| ≤ 1 / s := by
  have hsi : (0 : ℤ) < s := by exact_mod_cast hs
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  have ha : ((a % (s : ℤ) : ℤ) : ℝ) + (s : ℝ) * ((a / (s : ℤ) : ℤ) : ℝ) = (a : ℝ) := by
    exact_mod_cast Int.emod_add_mul_ediv a s
  have hlo : (0 : ℝ) ≤ ((a % (s : ℤ) : ℤ) : ℝ) := by exact_mod_cast Int.emod_nonneg a hsi.ne'
  have hhi : ((a % (s : ℤ) : ℤ) : ℝ) < (s : ℝ) := by exact_mod_cast Int.emod_lt_of_pos a hsi
  have he : (a : ℝ) / (s : ℝ)^2 - ((a / (s : ℤ) : ℤ) : ℝ) / s =
      ((a % (s : ℤ) : ℤ) : ℝ) / (s : ℝ)^2 := by
    field_simp
    linarith only [ha]
  rw [he, abs_of_nonneg (div_nonneg hlo (sq_nonneg _))]
  calc
    _ ≤ (s : ℝ) / (s : ℝ)^2 := div_le_div_of_nonneg_right hhi.le (sq_nonneg _)
    _ = _ := by field_simp

/-- The two Euclidean divisions in fixed-point multiplication contribute at most
two ulps to the complex norm. -/
theorem value_mul_error {s : ℕ} (hs : 0 < s) (a b : Fixed) :
    ‖value s a * value s b - value s (a.mul s b)‖ ≤ 2 / (s : ℝ) := by
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  have hre : (value s a * value s b - value s (a.mul s b)).re =
      ((a.re * b.re - a.im * b.im : ℤ) : ℝ) / (s : ℝ)^2 -
        (((a.re * b.re - a.im * b.im) / (s : ℤ) : ℤ) : ℝ) / s := by
    simp only [value, mul, Complex.sub_re, Complex.mul_re, Int.cast_sub, Int.cast_mul]
    field_simp
  have him : (value s a * value s b - value s (a.mul s b)).im =
      ((a.re * b.im + a.im * b.re : ℤ) : ℝ) / (s : ℝ)^2 -
        (((a.re * b.im + a.im * b.re) / (s : ℤ) : ℤ) : ℝ) / s := by
    simp only [value, mul, Complex.sub_im, Complex.mul_im, Int.cast_add, Int.cast_mul]
    field_simp
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [hre, him]
  refine (add_le_add (floor_error s hs _) (floor_error s hs _)).trans_eq ?_
  ring

end Fixed

/-- Array-based decimation in time. Each recursive call computes the entire
half-transform before the parent combines them. -/
def fft (s : ℕ) (twiddle : ℕ → ℕ → Fixed) : ℕ → (ℕ → Fixed) → Array Fixed
  | 0, input => #[input 0]
  | d+1, input =>
    let n := 2^d
    let even := fft s twiddle d (fun i => input (2*i))
    let odd := fft s twiddle d (fun i => input (2*i+1))
    Array.ofFn (n := 2^(d+1)) fun i =>
      if i.val < n then
        (even.getD i default).add ((twiddle d i).mul s (odd.getD i default))
      else
        let j := i.val - n
        (even.getD j default).sub ((twiddle d j).mul s (odd.getD j default))

noncomputable def root (d : ℕ) : ℂ := unitPhase (2 * Real.pi / (2 : ℝ)^d)

@[simp] theorem root_norm (d : ℕ) : ‖root d‖ = 1 := norm_unitPhase _

theorem root_squared (d : ℕ) : root (d+1)^2 = root d := by
  rw [pow_two, root, ← unitPhase_add]
  unfold root
  congr 1
  rw [pow_succ]
  ring

theorem root_half (d : ℕ) : root (d+1)^(2^d : ℕ) = -1 := by
  have h : root (d+1) = unitPhase (Real.pi / ((2^d : ℕ) : ℝ)) := by
    unfold root
    congr 1
    push_cast
    rw [pow_succ]
    ring
  rw [h]
  exact unitPhase_half_period (by positivity)

private theorem dft_norm {n j : ℕ} {f : ℕ → ℂ} {M : ℝ} {w : ℂ}
    (hw : ‖w‖ = 1) (hf : ∀ i < n, ‖f i‖ ≤ M) :
    ‖radixDFT n w f j‖ ≤ (n : ℝ) * M := by
  unfold radixDFT
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ Finset.range n, M := Finset.sum_le_sum (fun i hi => by
      simpa [norm_mul, norm_pow, hw] using hf i (Finset.mem_range.mp hi))
    _ = _ := by simp [nsmul_eq_mul]

/-- Uniform propagated error for a transform of length `2^d`. M bounds the
norm of each exact input, and tw bounds the norm error of every twiddle. -/
noncomputable def error (s : ℕ) (inputError tw M : ℝ) : ℕ → ℝ
  | 0 => inputError
  | d+1 =>
    let e := error s inputError tw M d
    e + e + tw * ((2 : ℝ)^d * M + e) + 2 / (s : ℝ)

theorem ofFn_getD {α : Type*} {n i : ℕ} (f : Fin n → α) (x : α) (hi : i < n) :
    (Array.ofFn f).getD i x = f ⟨i, hi⟩ := by
  have h : i < (Array.ofFn f).size := by simpa using hi
  rw [← Array.getElem_eq_getD (h := h) x]
  simp

@[simp] theorem fft_size (s : ℕ) (tw : ℕ → ℕ → Fixed) (d : ℕ) (f : ℕ → Fixed) :
    (fft s tw d f).size = 2^d := by
  cases d <;> simp [fft]

private theorem butterfly {s : ℕ} (hs : 0 < s) (A B W : Fixed)
    {a b w : ℂ} {e tw M : ℝ} (hw : ‖w‖ = 1)
    (ha : ‖a - A.value s‖ ≤ e) (hb : ‖b - B.value s‖ ≤ e)
    (hW : ‖w - W.value s‖ ≤ tw) (hB : ‖b‖ ≤ M) :
    ‖a + w*b - (A.add (W.mul s B)).value s‖ ≤ e + e + tw * (M+e) + 2 / (s : ℝ) ∧
    ‖a - w*b - (A.sub (W.mul s B)).value s‖ ≤ e + e + tw * (M+e) + 2 / (s : ℝ) := by
  have ht : 0 ≤ tw := (norm_nonneg _).trans hW
  have hB' : ‖B.value s‖ ≤ M + e := by
    have hh := norm_add_le b (B.value s - b)
    rw [show b + (B.value s - b) = B.value s by ring, norm_sub_rev] at hh
    linarith only [hh, hB, hb]
  have hrounded := Fixed.value_mul_error hs W B
  have hplus : ‖(A.value s + W.value s * B.value s) -
      (A.add (W.mul s B)).value s‖ ≤ 2 / (s : ℝ) := by
    rw [Fixed.value_add, show (A.value s + W.value s * B.value s) -
      (A.value s + (W.mul s B).value s) = W.value s * B.value s - (W.mul s B).value s by ring]
    exact hrounded
  have hminus : ‖(A.value s - W.value s * B.value s) -
      (A.sub (W.mul s B)).value s‖ ≤ 2 / (s : ℝ) := by
    rw [Fixed.value_sub, show (A.value s - W.value s * B.value s) -
      (A.value s - (W.mul s B).value s) = (W.mul s B).value s - W.value s * B.value s by ring,
      norm_sub_rev]
    exact hrounded
  obtain ⟨hp, hm⟩ := butterfly_error hw ha hb hW hplus hminus
  have herr := mul_le_mul_of_nonneg_left hB' ht
  constructor <;> linarith only [hp, hm, herr]

/-- Kernel-checked error bound for all outputs of the integer radix-two implementation. -/
theorem fft_error {s : ℕ} (hs : 0 < s) (twiddle : ℕ → ℕ → Fixed)
    (d : ℕ) (f : ℕ → ℂ) (input : ℕ → Fixed) {ei et M : ℝ}
    (hTw : ∀ l < d, ∀ j < 2^l, ‖root (l+1)^j - (twiddle l j).value s‖ ≤ et)
    (hin : ∀ j < 2^d, ‖f j - (input j).value s‖ ≤ ei)
    (hM : ∀ j < 2^d, ‖f j‖ ≤ M) :
    ∀ j < 2^d, ‖radixDFT (2^d) (root d) f j -
      ((fft s twiddle d input).getD j default).value s‖ ≤ error s ei et M d := by
  induction d generalizing f input with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by simpa using hj
    subst j
    simpa [fft, radixDFT, error] using hin 0 (by simp)
  | succ d ih =>
    let n : ℕ := 2^d
    have hN : 2^(d+1) = 2*n := by simp [n, pow_succ, Nat.mul_comm]
    let A := fft s twiddle d (fun i => input (2*i))
    let B := fft s twiddle d (fun i => input (2*i+1))
    let fa := fun i => f (2*i)
    let fb := fun i => f (2*i+1)
    have haPos (i : ℕ) (hi : i < n) : 2*i < 2^(d+1) := by omega
    have hbPos (i : ℕ) (hi : i < n) : 2*i+1 < 2^(d+1) := by omega
    have h_old (l : ℕ) (hl : l < d) := hTw l (by omega)
    have hA (j : ℕ) (hj : j < n) :
        ‖radixDFT n (root d) fa j - (A.getD j default).value s‖ ≤ error s ei et M d :=
      ih fa (fun i => input (2*i)) h_old (fun i hi => hin _ (haPos i hi))
        (fun i hi => hM _ (haPos i hi)) j hj
    have hB (j : ℕ) (hj : j < n) :
        ‖radixDFT n (root d) fb j - (B.getD j default).value s‖ ≤ error s ei et M d :=
      ih fb (fun i => input (2*i+1)) h_old (fun i hi => hin _ (hbPos i hi))
        (fun i hi => hM _ (hbPos i hi)) j hj
    have hc (j : ℕ) (hj : j < n) := butterfly hs (A.getD j default) (B.getD j default) (twiddle d j)
      (show ‖root (d+1)^j‖ = 1 by rw [norm_pow, root_norm, one_pow])
      (hA j hj) (hB j hj) (hTw d (by omega) j hj)
      (dft_norm (root_norm d) (fun i hi => hM _ (hbPos i hi)))
    have hexact (j : ℕ) :
        radixDFT (2*n) (root (d+1)) f j = radixDFT n (root d) fa j +
          root (d+1)^j * radixDFT n (root d) fb j ∧
        radixDFT (2*n) (root (d+1)) f (j+n) = radixDFT n (root d) fa j -
          root (d+1)^j * radixDFT n (root d) fb j := by
      simpa only [root_squared] using radixDFT_butterfly n j (root (d+1)) f (root_half d)
    intro j hj
    rw [fft, ofFn_getD _ _ hj]
    by_cases hj' : j < n
    · rw [ite_eq_left hj']
      change ‖radixDFT (2^(d+1)) (root (d+1)) f j -
        ((A.getD j default).add ((twiddle d j).mul s (B.getD j default))).value s‖ ≤ _
      rw [hN, (hexact j).1]
      simpa only [error, Nat.cast_pow, Nat.cast_ofNat, n] using (hc j hj').1
    · have hn : j-n < n := by omega
      have he : j-n+n = j := by omega
      rw [ite_eq_right hj']
      change ‖radixDFT (2^(d+1)) (root (d+1)) f j -
        ((A.getD (j-n) default).sub ((twiddle d (j-n)).mul s (B.getD (j-n) default))).value s‖ ≤ _
      rw [hN, show radixDFT (2*n) (root (d+1)) f j =
        radixDFT n (root d) fa (j-n) - root (d+1)^(j-n) * radixDFT n (root d) fb (j-n) by
        simpa only [he] using (hexact (j-n)).2]
      simpa only [error, Nat.cast_pow, Nat.cast_ofNat, n] using (hc (j-n) hn).2

/-- Extend a finite spectrum by zero outside its native domain. -/
noncomputable def extend {N : ℕ} (X : Fin N → ℂ) (i : ℕ) : ℂ :=
  if h : i < N then X ⟨i, h⟩ else 0

/-- A positive-sign root power agrees with the native WaveLib phasor. -/
theorem root_pow_eq_phasor (d a j : ℕ) :
    root d ^ (a * j) =
      WaveLib.Frequency.phasor (2 * Real.pi * (j : ℝ) / ((2 : ℕ)^d : ℝ)) a := by
  unfold root unitPhase WaveLib.Frequency.phasor
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The donor's positive-sign transform is precisely the numerator of
the native inverse spectrum, not the negative-sign forward transform. -/
theorem radixDFT_div_eq_idftBin (d : ℕ) (X : Fin (2^d) → ℂ) (k : Fin (2^d)) :
    radixDFT (2^d) (root d) (extend X) k.val / ((2^d : ℕ) : ℂ) =
      WaveLib.Spectrum.idftBin X k := by
  unfold radixDFT WaveLib.Spectrum.idftBin
  congr 1
  calc
    _ = ∑ i : Fin (2^d), extend X i.val * root d ^ (i.val * k.val) :=
      (Fin.sum_univ_eq_sum_range (fun i => extend X i * root d ^ (i * k.val)) _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [extend, dite_eq_left i.isLt, Nat.mul_comm i.val k.val]
      simpa only [Nat.cast_pow] using
        congrArg (fun z => X i * z) (root_pow_eq_phasor d k.val i.val)

/-- Error-certified normalized inverse DFT of the existing WaveLib
spectrum. Actual executable `fft` is used on the right-hand side. -/
theorem inverse_error {s : ℕ} (hs : 0 < s) (twiddle : ℕ → ℕ → Fixed)
    (d : ℕ) (X : Fin (2^d) → ℂ) (input : ℕ → Fixed) {ei et M : ℝ}
    (hTw : ∀ l < d, ∀ j < 2^l, ‖root (l+1)^j - (twiddle l j).value s‖ ≤ et)
    (hin : ∀ i : Fin (2^d), ‖X i - (input i.val).value s‖ ≤ ei)
    (hM : ∀ i : Fin (2^d), ‖X i‖ ≤ M)
    (k : Fin (2^d)) :
    ‖WaveLib.Spectrum.idftBin X k -
      ((fft s twiddle d input).getD k.val default).value s / ((2^d : ℕ) : ℂ)‖
      ≤ error s ei et M d / ((2^d : ℕ) : ℝ) := by
  rw [← radixDFT_div_eq_idftBin, ← sub_div, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply fft_error hs twiddle d (extend X) input hTw _ _ k.val k.isLt
  · intro j hj
    simpa only [extend, dite_eq_left hj] using hin ⟨j, hj⟩
  · intro j hj
    simpa only [extend, dite_eq_left hj] using hM ⟨j, hj⟩

/-- Integer execution, with exact scale-eight twiddle at length two. -/
theorem fft_two_control :
    fft 8 (fun _ _ => ⟨8, 0⟩) 1
      (fun i => if i = 0 then ⟨8, 0⟩ else ⟨16, 0⟩) =
      #[⟨24, 0⟩, ⟨-8, 0⟩] := by decide

/-- A unit index-one impulse at length four exhibits the positive sign;
the forward transform would reverse the imaginary signs. -/
theorem fft_four_orientation :
    fft 8 (fun _ j => if j = 1 then ⟨0, 8⟩ else ⟨8, 0⟩) 2
      (fun i => if i = 1 then ⟨8, 0⟩ else ⟨0, 0⟩) =
      #[⟨8, 0⟩, ⟨0, 8⟩, ⟨-8, 0⟩, ⟨0, -8⟩] := by decide

end WaveLib.FixedFFT
