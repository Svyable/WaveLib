-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.Seed.SpectralBounds

/-!
# Sharp recovery from noisy or missing Fourier bins

The spectrum lies in a product of closed complex discs of radii A. Each
selected bin has an absolute error budget E in the unnormalized DFT
convention. All combinations of phases and errors in these discs are allowed.
The loss is the sum of squared sample errors.
-/

@[expose] public noncomputable section
namespace WaveLib.Spectrum.Recovery

variable {N : ℕ}

/-- Total squared discrepancy, in the domain of the two input arrays. -/
def loss (x z : Fin N → ℂ) : ℝ := ∑ i, binEnergy (x i - z i)

theorem loss_nonneg (x z : Fin N → ℂ) : 0 ≤ loss x z :=
  Finset.sum_nonneg fun _ _ => binEnergy_nonneg _

theorem loss_eq_zero_iff (x z : Fin N → ℂ) : loss x z = 0 ↔ x = z := by
  constructor
  · intro h
    funext i
    unfold loss at h
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => binEnergy_nonneg _)] at h
    exact sub_eq_zero.mp ((binEnergy_eq_zero_iff _).mp (h i (Finset.mem_univ i)))
  · rintro rfl
    simp [loss, binEnergy]

theorem loss_parseval [NeZero N] (x z : Fin N → ℂ) :
    loss (dftBin x) (dftBin z) = (N : ℝ) * loss x z := by
  simpa only [loss, dftBin_sub] using dftBin_energy (fun i => x i - z i)

/-- The exact sample-domain projection onto a set of Fourier bins. -/
def project (s : Finset (Fin N)) (x : Fin N → ℂ) : Fin N → ℂ :=
  idftBin (fun k => if k ∈ s then dftBin x k else 0)

theorem project_bin [NeZero N] (s : Finset (Fin N)) (x : Fin N → ℂ) (k : Fin N) :
    dftBin (project s x) k = if k ∈ s then dftBin x k else 0 :=
  dftBin_idftBin _ _

theorem projection_error [NeZero N] (s : Finset (Fin N)) (x : Fin N → ℂ) :
    (N : ℝ) * loss x (project s x) =
      ∑ k, if k ∈ s then 0 else binEnergy (dftBin x k) := by
  rw [← loss_parseval]
  unfold loss
  apply Finset.sum_congr rfl
  intro k _
  rw [project_bin]
  by_cases h : k ∈ s <;> simp [h, binEnergy]

/-- Exact price of any other reconstruction supported on the mask. -/
theorem projection_split [NeZero N] (s : Finset (Fin N)) (x z : Fin N → ℂ)
    (hz : ∀ k, k ∉ s → dftBin z k = 0) :
    loss x z = loss x (project s x) + loss (project s x) z := by
  apply mul_left_cancel₀ (NeZero.ne (N : ℝ))
  rw [mul_add, ← loss_parseval, ← loss_parseval, ← loss_parseval]
  unfold loss
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [project_bin]
  by_cases h : k ∈ s
  · simp [h, binEnergy]
  · simp [h, hz k h, binEnergy]

theorem projection_unique [NeZero N] (s : Finset (Fin N)) (x z : Fin N → ℂ)
    (hz : ∀ k, k ∉ s → dftBin z k = 0) :
    loss x z ≤ loss x (project s x) ↔ z = project s x := by
  rw [projection_split s x z hz, add_le_iff_nonpos_right]
  constructor
  · intro h
    exact ((loss_eq_zero_iff _ _).mp (le_antisymm h (loss_nonneg _ _))).symm
  · rintro rfl
    exact ((loss_eq_zero_iff _ _).mpr rfl).le

/-- Per-bin error left after deciding whether the observation is useful. -/
def radius (A E : Fin N → ℝ) (s : Finset (Fin N)) (k : Fin N) : ℝ :=
  if k ∈ s then min (A k) (E k) else A k

/-- Exact worst-case sum of squared time-sample errors. -/
def risk (A E : Fin N → ℝ) (s : Finset (Fin N)) : ℝ :=
  (∑ k, radius A E s k ^ 2) / (N : ℝ)

def Admissible (A : Fin N → ℝ) (x : Fin N → ℂ) : Prop :=
  ∀ k, ‖dftBin x k‖ ≤ A k

def Observes (E : Fin N → ℝ) (s : Finset (Fin N)) (x y : Fin N → ℂ) : Prop :=
  ∀ k ∈ s, ‖dftBin x k - y k‖ ≤ E k

/-- Drop a bin if its measurement budget exceeds its signal bound. -/
def decode (A E : Fin N → ℝ) (s : Finset (Fin N)) (y : Fin N → ℂ) : Fin N → ℂ :=
  idftBin (fun k => if k ∈ s ∧ E k ≤ A k then y k else 0)

theorem decode_congr (A E : Fin N → ℝ) (s : Finset (Fin N)) {y y' : Fin N → ℂ}
    (h : ∀ k ∈ s, y k = y' k) : decode A E s y = decode A E s y' := by
  unfold decode
  congr 1
  funext k
  split_ifs with hk
  · exact h k hk.1
  · rfl

variable {A E : Fin N → ℝ} {s : Finset (Fin N)} {x y : Fin N → ℂ}

theorem decode_bin [NeZero N] (hx : Admissible A x) (hy : Observes E s x y)
    (k : Fin N) : ‖dftBin x k - dftBin (decode A E s y) k‖ ≤ radius A E s k := by
  rw [decode, dftBin_idftBin, radius]
  by_cases hk : k ∈ s
  · by_cases he : E k ≤ A k
    · simpa [hk, he, min_eq_right he] using hy k hk
    · simpa [hk, he, min_eq_left (le_of_not_ge he)] using hx k
  · simpa [hk] using hx k

theorem decode_le [NeZero N] (hx : Admissible A x) (hy : Observes E s x y) :
    loss x (decode A E s y) ≤ risk A E s := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  rw [risk, le_div_iff₀ hn, mul_comm, ← loss_parseval]
  unfold loss binEnergy
  exact Finset.sum_le_sum fun k _ =>
    pow_le_pow_left₀ (norm_nonneg _) (decode_bin hx hy k) 2

/-- Two spectra giving exactly the same all-zero replies. -/
def extremal (A E : Fin N → ℝ) (s : Finset (Fin N)) (sign : ℝ) : Fin N → ℂ :=
  idftBin (fun k => ((sign * radius A E s k : ℝ) : ℂ))

theorem extremal_feasible [NeZero N] (ha : ∀ k, 0 ≤ A k) (he : ∀ k, 0 ≤ E k)
    (s : Finset (Fin N)) {sign : ℝ} (hs : |sign| = 1) :
    Admissible A (extremal A E s sign) ∧
      Observes E s (extremal A E s sign) (fun _ => 0) := by
  have hnorm (k : Fin N) : ‖dftBin (extremal A E s sign) k‖ = radius A E s k := by
    have hpos : 0 ≤ radius A E s k := by
      unfold radius
      split
      · exact le_min (ha k) (he k)
      · exact ha k
    rw [extremal, dftBin_idftBin, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      hs, one_mul, abs_of_nonneg hpos]
  constructor
  · intro k
    rw [hnorm, radius]
    split
    · exact min_le_left _ _
    · exact le_rfl
  · intro k hk
    rw [sub_zero, hnorm, radius, ite_eq_left hk]
    exact min_le_right _ _

/-- The two indistinguishable errors average to the claimed risk plus
the energy that the decoder emits on an all-zero observation. -/
theorem pair_identity [NeZero N] (A E : Fin N → ℝ) (s : Finset (Fin N))
    (z : Fin N → ℂ) :
    loss (extremal A E s 1) z + loss (extremal A E s (-1)) z =
      2 * (risk A E s + loss z (fun _ => 0)) := by
  apply mul_left_cancel₀ (NeZero.ne (N : ℝ))
  rw [mul_add, mul_left_comm (N : ℝ) 2, mul_add (N : ℝ), ← loss_parseval,
    ← loss_parseval, ← loss_parseval, risk, mul_comm (N : ℝ) (_ / _),
    div_mul_cancel₀ _ (NeZero.ne (N : ℝ))]
  unfold loss
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have h0 : dftBin (fun _ : Fin N => (0 : ℂ)) k = 0 := by simp [dftBin]
  simp only [extremal, dftBin_idftBin, h0, sub_zero, one_mul, neg_one_mul,
    binEnergy, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem unavoidable [NeZero N] (A E : Fin N → ℝ) (s : Finset (Fin N))
    (z : Fin N → ℂ) :
    risk A E s + loss z (fun _ => 0) ≤
      max (loss (extremal A E s 1) z) (loss (extremal A E s (-1)) z) := by
  have h := pair_identity A E s z
  rcases le_total (loss (extremal A E s 1) z) (loss (extremal A E s (-1)) z) with hle|hle
  · rw [max_eq_right hle]
    linarith
  · rw [max_eq_left hle]
    linarith

/-- Arbitrary nonlinear decoders cannot improve on the computed risk. -/
theorem fixed_iff [NeZero N] (ha : ∀ k, 0 ≤ A k) (he : ∀ k, 0 ≤ E k)
    (s : Finset (Fin N)) (C : ℝ) :
    (∃ D : (Fin N → ℂ) → Fin N → ℂ,
      (∀ y y', (∀ k ∈ s, y k = y' k) → D y = D y') ∧
      ∀ x y, Admissible A x → Observes E s x y → loss x (D y) ≤ C) ↔ risk A E s ≤ C := by
  constructor
  · rintro ⟨D, _, h⟩
    let z := D (fun _ => 0)
    have h1 := extremal_feasible ha he s (sign := 1) (by simp)
    have h2 := extremal_feasible ha he s (sign := -1) (by simp)
    have both := (unavoidable A E s z).trans
      (max_le (h _ _ h1.1 h1.2) (h _ _ h2.1 h2.2))
    exact (le_add_of_nonneg_right (loss_nonneg _ _)).trans both
  · intro h
    exact ⟨decode A E s, fun _ _ => decode_congr A E s,
      fun _ _ hx hy => (decode_le hx hy).trans h⟩

end WaveLib.Spectrum.Recovery
