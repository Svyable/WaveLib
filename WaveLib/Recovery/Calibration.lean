/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: 0BSD
Authors: Sven Hardy Benson
-/
module

public import WaveLib.Recovery.SensorSpacing
public import Mathlib.Topology.UnitInterval

/-! # Calibrating an instrument whose response is not a straight line

An instrument answers an input `x` with `f x`. The response `f` is unknown, and all that is known is
that it rises by at least `m` and at most `M` per unit of input. It is calibrated with standards,
known inputs `s i` whose answers are read within `e`. Then the answer to one unknown input between
`0` and `T` is read within `d`, and the input is wanted within `C`. Up to `k` of the readings of
standards may be badly wrong, and nothing says which ones.

* `exists_calibratesWithin_iff`: for `e + d ≤ m * C` and `2 * C < T` this is possible if and only if
  every point of `[C, T - C]` has more than `2 * k` standards within the distance
  `((M + m) * C - 2 * (e + d)) / (M - m)`. Only the spacing of the standards counts.
* `not_calibratesWithin`: an error below `(e + d) / m` is out of reach with any standards.
* `isLeast_standards`: the fewest standards are `2 * k + 1` times
  `⌈(T - 2 * C) * (M - m) / (2 * ((M + m) * C - 2 * (e + d)))⌉₊`.
* `isLeast_calibration_error`: with `n` standards, which make `N = ⌊n / (2 * k + 1)⌋` groups, the
  best possible error is the larger of `(e + d) / m` and
  `((M - m) * T + 4 * N * (e + d)) / (2 * (M - m) + 2 * N * (M + m))`.

For exact readings and sequential questions, the best search for a root of a function with slopes
between `m` and `M` is due to S. Gal and W. L. Miranker, *Optimal sequential and parallel search for
finding a root*, J. Combin. Theory Ser. A 23 (1977). The statistical theory of calibration is due to
H. Scheffé, *A statistical theory of calibration*, Ann. Statist. 1 (1973); C. H. Spiegelman and
W. J. Studden, *Design aspects of Scheffé's calibration theory using linear splines*, J. Res. Natl.
Bur. Stand. 85 (1980), choose the standards there. Here the errors are bounded and not random. -/

@[expose] public section

namespace WaveLib.Recovery

open Finset WaveLib.Sampling

variable {ι : Type*} {s : ι → ℝ} {m M e d T C : ℝ} {k : ℕ} {f g : ℝ → ℝ}

/-- The response rises by at least `m` and at most `M` per unit of input. -/
def RisesWithin (m M : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ a b, a ≤ b → m * (b - a) ≤ f b - f a ∧ f b - f a ≤ M * (b - a)

/-- From the readings `y` of the standards and the reading `z` of an unknown input in `[0, T]`, the
rule `D` gives that input within `C`, although up to `k` readings of standards may be anything. -/
def CalibratesWithin (s : ι → ℝ) (m M e d : ℝ) (k : ℕ) (T C : ℝ) (D : (ι → ℝ) → ℝ → ℝ) : Prop :=
  ∀ f, RisesWithin m M f → ∀ (S : Finset ι) (y : ι → ℝ), #S ≤ k →
    (∀ i ∉ S, |y i - f (s i)| ≤ e) → ∀ x ∈ Set.Icc 0 T, ∀ z, |z - f x| ≤ d → |D y z - x| ≤ C

/-! ### Two inputs with the same readings -/

/-- If the values `u i` and `v i` are within `2 * e` of each other for `i` outside `A` and `B`, then
one list of readings fits `u` outside `A` and `v` outside `B`. -/
theorem exists_common_readings (he : 0 ≤ e) {u v : ι → ℝ} {A B : Finset ι}
    (h : ∀ i, i ∉ A → i ∉ B → |u i - v i| ≤ 2 * e) :
    ∃ y : ι → ℝ, (∀ i ∉ A, |y i - u i| ≤ e) ∧ ∀ i ∉ B, |y i - v i| ≤ e := by
  classical
  refine ⟨fun i => if i ∈ A then v i else if i ∈ B then u i else (u i + v i) / 2,
    fun i hi => ?_, fun i hi => ?_⟩
  · by_cases hiB : i ∈ B
    · simpa only [hi, hiB, ite_true, ite_false, sub_self, abs_zero] using he
    · have h1 := abs_le.mp (h i hi hiB)
      simp only [hi, hiB, ite_false]
      rw [abs_le]
      constructor <;> linarith
  · by_cases hiA : i ∈ A
    · simpa only [hiA, ite_true, sub_self, abs_zero] using he
    · have h1 := abs_le.mp (h i hiA hi)
      simp only [hi, hiA, ite_false]
      rw [abs_le]
      constructor <;> linarith

/-- A rule exists if and only if two inputs further than `2 * C` apart never give the same
readings. -/
theorem exists_calibratesWithin_iff_pairs (he : 0 ≤ e) :
    (∃ D, CalibratesWithin s m M e d k T C D) ↔
      ∀ f g, RisesWithin m M f → RisesWithin m M g → ∀ A B : Finset ι, #A ≤ k → #B ≤ k →
        (∀ i, i ∉ A → i ∉ B → |f (s i) - g (s i)| ≤ 2 * e) →
          ∀ x ∈ Set.Icc 0 T, ∀ x' ∈ Set.Icc 0 T, |f x - g x'| ≤ 2 * d → x - x' ≤ 2 * C := by
  let R : (ℝ → ℝ) × ℝ → (ι → ℝ) × ℝ → Prop := fun p r =>
    RisesWithin m M p.1 ∧ p.2 ∈ Set.Icc 0 T ∧ (∃ S : Finset ι, #S ≤ k ∧
      ∀ i ∉ S, |r.1 i - p.1 (s i)| ≤ e) ∧ |r.2 - p.1 p.2| ≤ d
  have hR : (∃ D, CalibratesWithin s m M e d k T C D) ↔
      ∃ D : (ι → ℝ) × ℝ → ℝ, ∀ p r, R p r → |D r - p.2| ≤ C := by
    constructor
    · rintro ⟨D, h⟩
      exact ⟨fun r => D r.1 r.2, fun p r ⟨hf, hx, ⟨S, hS, hy⟩, hz⟩ =>
        h p.1 hf S r.1 hS hy p.2 hx r.2 hz⟩
    · rintro ⟨D, h⟩
      exact ⟨fun y z => D (y, z), fun f hf S y hS hy x hx z hz =>
        h (f, x) (y, z) ⟨hf, hx, ⟨S, hS, hy⟩, hz⟩⟩
  rw [hR, exists_decoder_iff R fun p => p.2]
  constructor
  · intro h f g hf hg A B hA hB hfg x hx x' hx' hxx'
    obtain ⟨y, hy, hy'⟩ := exists_common_readings he hfg
    have hz := abs_le.mp hxx'
    exact h (f, x) (g, x') (y, (f x + g x') / 2)
      ⟨hf, hx, ⟨A, hA, hy⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      ⟨hg, hx', ⟨B, hB, hy'⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · rintro h ⟨f, x⟩ ⟨g, x'⟩ ⟨y, z⟩ ⟨hf, hx, ⟨A, hA, hy⟩, hz⟩ ⟨hg, hx', ⟨B, hB, hy'⟩, hz'⟩
    have key : ∀ {r u v c : ℝ}, |r - u| ≤ c → |r - v| ≤ c → |u - v| ≤ 2 * c := by
      intro r u v c h1 h2
      have h1 := abs_le.mp h1
      have h2 := abs_le.mp h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact h f g hf hg A B hA hB (fun i hi hi' => key (hy i hi) (hy' i hi')) x hx x' hx'
      (key hz hz')

/-- **One good standard near the middle of two inputs keeps their answers `2 * d` apart.** Near
means the same as in `exists_calibratesWithin_iff`, with half the distance of the inputs as `C`. -/
theorem two_mul_le_sub {a x x' : ℝ} (hmM : m ≤ M) (hxx' : x' ≤ x)
    (hC : e + d ≤ m * ((x - x') / 2)) (hf : RisesWithin m M f) (hg : RisesWithin m M g)
    (ha : |f a - g a| ≤ 2 * e)
    (hnear : (M - m) * |(x + x') / 2 - a| ≤ (M + m) * ((x - x') / 2) - 2 * (e + d)) :
    2 * d ≤ f x - g x' := by
  have ha := abs_le.mp ha
  have h0 := le_abs_self ((x + x') / 2 - a)
  have h1 := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hmM)
  have h2 := neg_abs_le ((x + x') / 2 - a)
  have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hmM)
  rcases le_total a x' with h4 | h4
  · have h5 := (hf a x (h4.trans hxx')).1
    have h6 := (hg a x' h4).2
    linarith
  · rcases le_total a x with h6 | h6
    · have h5 := (hf a x h6).1
      have h7 := (hg x' a h4).1
      linarith
    · have h5 := (hf x a h6).2
      have h7 := (hg x' a h4).1
      linarith

/-- **One good standard near the middle of two inputs tells them apart.** -/
theorem sub_le_of_standard_near {a x x' : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hC0 : 0 ≤ C)
    (hC : e + d ≤ m * C) (hf : RisesWithin m M f) (hg : RisesWithin m M g)
    (ha : |f a - g a| ≤ 2 * e) (hx : |f x - g x'| ≤ 2 * d)
    (hnear : (M - m) * |(x + x') / 2 - a| ≤ (M + m) * C - 2 * (e + d)) : x - x' ≤ 2 * C := by
  by_contra! h
  have h1 : 0 < m * ((x - x') / 2 - C) := mul_pos hm (by linarith)
  have h2 := mul_le_mul_of_nonneg_right hmM (show 0 ≤ (x - x') / 2 - C by linarith)
  have h3 := two_mul_le_sub (x := x) (x' := x') (d := d + m * ((x - x') / 2 - C)) hmM (by linarith)
    (by linarith) hf hg ha (by linarith)
  have h4 := (abs_le.mp hx).2
  linarith

/-! ### Two responses that hide a difference -/

/-- A ramp that starts at `a` and stops at height `h` rises by at most the distance. -/
theorem ramp_sub {a h u v : ℝ} (huv : u ≤ v) :
    0 ≤ max 0 (min (v - a) h) - max 0 (min (u - a) h) ∧
      max 0 (min (v - a) h) - max 0 (min (u - a) h) ≤ v - u := by
  constructor
  · exact sub_nonneg.mpr (max_le_max le_rfl (min_le_min (by linarith) le_rfl))
  · rw [sub_le_iff_le_add]
    refine max_le (by linarith [le_max_left 0 (min (u - a) h)]) ?_
    have h1 := le_max_right 0 (min (u - a) h)
    rcases le_total (u - a) h with h2 | h2
    · rw [min_eq_left h2] at h1 ⊢
      linarith [min_le_left (v - a) h]
    · rw [min_eq_right h2] at h1 ⊢
      linarith [min_le_right (v - a) h]

theorem risesWithin_ramp (hmM : m ≤ M) (a h t : ℝ) :
    RisesWithin m M fun z => m * z + (M - m) * max 0 (min (z - a) h) + t := by
  intro u v huv
  have h1 := ramp_sub (a := a) (h := h) huv
  have h2 := mul_nonneg (sub_nonneg.mpr hmM) h1.1
  have h3 := mul_le_mul_of_nonneg_left h1.2 (sub_nonneg.mpr hmM)
  constructor <;> linarith

/-- **Two responses that no standard away from `c` tells apart.** They give `c + h` and `c - h`
answers `2 * d` apart, and at every input far enough from `c` they differ by `2 * e`. -/
theorem exists_hiding_pair {h : ℝ} (hmM : m < M) (he : 0 ≤ e) (hd : 0 ≤ d)
    (hh : e + d ≤ m * h) (hh0 : 0 ≤ h) (c : ℝ) :
    ∃ f g, RisesWithin m M f ∧ RisesWithin m M g ∧ |f (c + h) - g (c - h)| ≤ 2 * d ∧
      ∀ a, (M + m) * h - 2 * (e + d) ≤ (M - m) * |c - a| → |f a - g a| ≤ 2 * e := by
  have hMm : 0 < M - m := sub_pos.mpr hmM
  set p := ((M + m) * h - 2 * (e + d)) / (M - m) with hp
  have hp' : (M - m) * p = (M + m) * h - 2 * (e + d) := by rw [hp]; field_simp
  have hhp : h ≤ p := by
    rw [hp, le_div_iff₀ hMm]
    linarith
  refine ⟨fun z => m * z + (M - m) * max 0 (min (z - (c + h)) (p - h)) + -(2 * e),
    fun z => m * z + (M - m) * max 0 (min (z - (c - p)) (p - h)) + 0,
    risesWithin_ramp hmM.le _ _ _, risesWithin_ramp hmM.le _ _ _, ?_, fun a ha => ?_⟩
  · have h1 : max 0 (min (c + h - (c + h)) (p - h)) = 0 := by
      rw [sub_self, min_eq_left (by linarith), max_self]
    have h2 : max 0 (min (c - h - (c - p)) (p - h)) = p - h := by
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    change |m * (c + h) + (M - m) * max 0 (min (c + h - (c + h)) (p - h)) + -(2 * e)
      - (m * (c - h) + (M - m) * max 0 (min (c - h - (c - p)) (p - h)) + 0)| ≤ 2 * d
    rw [h1, h2, abs_le]
    constructor <;> linarith
  · have ha' : p ≤ |c - a| := by
      refine le_of_mul_le_mul_left ?_ hMm
      rwa [hp']
    have h1 : max 0 (min (a - (c + h)) (p - h)) = max 0 (min (a - (c - p)) (p - h)) := by
      rcases le_abs.mp ha' with h2 | h2
      · rw [max_eq_left ((min_le_left _ _).trans (by linarith)),
          max_eq_left ((min_le_left _ _).trans (by linarith))]
      · rw [min_eq_right (by linarith), min_eq_right (by linarith)]
    change |m * a + (M - m) * max 0 (min (a - (c + h)) (p - h)) + -(2 * e)
      - (m * a + (M - m) * max 0 (min (a - (c - p)) (p - h)) + 0)| ≤ 2 * e
    rw [h1, abs_le]
    constructor <;> linarith

/-- **With at most `2 * k` standards near `c`, two inputs around `c` stay hidden**, although they
are more than `2 * C` apart. -/
theorem exists_hidden_inputs [Fintype ι] (hm : 0 < m) (hmM : m < M) (he : 0 ≤ e) (hd : 0 ≤ d)
    (hC0 : 0 ≤ C) (hC : e + d ≤ m * C) {c τ : ℝ} (hτ : 0 < τ)
    (hlt : #{i | (M - m) * |c - s i| ≤ (M + m) * C - 2 * (e + d)} < 2 * k + 1) :
    ∃ t, 0 < t ∧ t ≤ τ ∧ ∀ b, |b - c| ≤ t → ∃ f g, RisesWithin m M f ∧ RisesWithin m M g ∧
      |f (b + (C + t)) - g (b - (C + t))| ≤ 2 * d ∧ ∃ A B : Finset ι, #A ≤ k ∧ #B ≤ k ∧
        ∀ i, i ∉ A → i ∉ B → |f (s i) - g (s i)| ≤ 2 * e := by
  classical
  obtain ⟨A, B, hA, hB, hAB⟩ := exists_union_eq_of_card_le
    (S := ({i | (M - m) * |c - s i| ≤ (M + m) * C - 2 * (e + d)} : Finset ι)) (k := k) (by omega)
  obtain ⟨w, hw, hwN⟩ := exists_gt_forall_le
    (({i | (M - m) * |c - s i| ≤ (M + m) * C - 2 * (e + d)} : Finset ι)ᶜ)
    (g := fun i => (M - m) * |c - s i|) (C := (M + m) * C - 2 * (e + d))
    fun i hi => by simpa using hi
  have hM : 0 < 2 * M := by linarith
  have h1 := min_le_left τ ((w - ((M + m) * C - 2 * (e + d))) / (2 * M))
  have h2 := min_le_right τ ((w - ((M + m) * C - 2 * (e + d))) / (2 * M))
  rw [le_div_iff₀ hM] at h2
  have h0 : 0 < min τ ((w - ((M + m) * C - 2 * (e + d))) / (2 * M)) :=
    lt_min hτ (div_pos (by linarith) hM)
  generalize min τ ((w - ((M + m) * C - 2 * (e + d))) / (2 * M)) = t at h0 h1 h2
  refine ⟨t, h0, h1, fun b hb => ?_⟩
  have hmt := mul_pos hm h0
  obtain ⟨f, g, hf, hg, hfg, hfar⟩ := exists_hiding_pair (h := C + t) hmM he hd
    (by linarith) (by linarith) b
  refine ⟨f, g, hf, hg, hfg, A, B, hA, hB, fun i hiA hiB => hfar _ ?_⟩
  have hi : w ≤ (M - m) * |c - s i| :=
    hwN i (by rw [mem_compl, ← hAB, mem_union, not_or]; exact ⟨hiA, hiB⟩)
  have h3 : |c - s i| ≤ |b - s i| + t := by
    have h4 := abs_sub_le c b (s i)
    rw [abs_sub_comm c b] at h4
    linarith
  have h5 := mul_le_mul_of_nonneg_left h3 (sub_pos.mpr hmM).le
  linarith

/-- **No standards give an error below `(e + d) / m`.** -/
theorem not_calibratesWithin (hm : 0 < m) (hmM : m ≤ M) (he : 0 ≤ e) (hd : 0 ≤ d) (hT0 : 0 ≤ T)
    (hC : m * C < e + d) (hT : 2 * C < T) : ¬ ∃ D, CalibratesWithin s m M e d k T C D := by
  rw [exists_calibratesWithin_iff_pairs he]
  intro H
  obtain ⟨h, hh0, hCh, hhT, hh⟩ : ∃ h, 0 ≤ h ∧ C < h ∧ 2 * h ≤ T ∧ m * h ≤ e + d := by
    refine ⟨min (T / 2) ((e + d) / m), le_min (by linarith) (by positivity),
      lt_min (by linarith) ((lt_div_iff₀ hm).mpr (by linarith)),
      by linarith [min_le_left (T / 2) ((e + d) / m)], ?_⟩
    have := min_le_right (T / 2) ((e + d) / m)
    rw [le_div_iff₀ hm] at this
    linarith
  have hmh : 0 ≤ m * h := mul_nonneg hm.le hh0
  have hline : ∀ t, RisesWithin m M fun z => m * z + t := by
    intro t u v huv
    have := mul_le_mul_of_nonneg_right hmM (sub_nonneg.mpr huv)
    constructor <;> linarith
  have ha0 : 0 ≤ min e (m * h) := le_min he hmh
  have ha1 := min_le_left e (m * h)
  have ha2 := min_le_right e (m * h)
  have ha3 : m * h - d ≤ min e (m * h) := le_min (by linarith) (by linarith)
  have key := H _ _ (hline (-(2 * min e (m * h)))) (hline 0) ∅ ∅ (Nat.zero_le k) (Nat.zero_le k)
    (fun i _ _ => by
      rw [abs_le]
      constructor <;> linarith)
    (2 * h) ⟨by linarith, hhT⟩ 0 ⟨le_rfl, hT0⟩ (by
      rw [abs_le]
      constructor <;> linarith)
  linarith

/-! ### Which standards are enough -/

/-- **Every input needs more than `2 * k` standards near it**, and these are enough. Near means
within `((M + m) * C - 2 * (e + d)) / (M - m)`, and the inputs that matter are those at least `C`
from both ends of the range. -/
theorem exists_calibratesWithin_iff [Fintype ι] (hm : 0 < m) (hmM : m < M) (he : 0 ≤ e) (hd : 0 ≤ d)
    (hC : e + d ≤ m * C) (hT : 2 * C < T) :
    (∃ D, CalibratesWithin s m M e d k T C D) ↔ ∀ c ∈ Set.Icc C (T - C),
      2 * k + 1 ≤ #{i | (M - m) * |c - s i| ≤ (M + m) * C - 2 * (e + d)} := by
  classical
  have hC0 : 0 ≤ C := by
    by_contra! h0
    have := mul_neg_of_pos_of_neg hm h0
    linarith
  rw [exists_calibratesWithin_iff_pairs he]
  constructor
  · intro H c hc
    by_contra! hlt
    -- a little more than `C`, and a centre with that much room on both sides
    obtain ⟨t, ht0, ht1, hpair⟩ := exists_hidden_inputs (τ := (T - 2 * C) / 2) hm hmM he hd hC0 hC
      (by linarith) hlt
    obtain ⟨b, hb1, hb2, hb3⟩ : ∃ b, C + t ≤ b ∧ b ≤ T - C - t ∧ |b - c| ≤ t := by
      obtain ⟨h1, h2⟩ := hc
      rcases le_total c (C + t) with h3 | h3
      · exact ⟨C + t, le_rfl, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · rcases le_total c (T - C - t) with h4 | h4
        · exact ⟨c, h3, h4, by rw [sub_self, abs_zero]; exact ht0.le⟩
        · exact ⟨T - C - t, by linarith, le_rfl, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    obtain ⟨f, g, hf, hg, hfg, A, B, hA, hB, hfar⟩ := hpair b hb3
    have key := H f g hf hg A B hA hB hfar (b + (C + t)) ⟨by linarith, by linarith⟩
      (b - (C + t)) ⟨by linarith, by linarith⟩ hfg
    linarith
  · intro h f g hf hg A B hA hB hfg x hx x' hx' hxx'
    by_contra! hlt
    obtain ⟨i, hi, hiAB⟩ : ∃ i ∈ ({i | (M - m) * |(x + x') / 2 - s i|
        ≤ (M + m) * C - 2 * (e + d)} : Finset ι), i ∉ A ∪ B := by
      by_contra! hsub
      have h1 := card_le_card hsub
      have h2 := card_union_le A B
      have h3 := h ((x + x') / 2) ⟨by linarith [hx'.1], by linarith [hx.2]⟩
      omega
    rw [mem_union, not_or] at hiAB
    have := sub_le_of_standard_near hm hmM.le hC0 hC hf hg (hfg i hiAB.1 hiAB.2) hxx'
      (by simpa using hi)
    linarith

/-! ### The fewest standards and the best error -/

/-- Covering `[C, T - C]` from anywhere on the line is as hard as covering it from inside. -/
theorem exists_cover_iff {r : ℝ} (hT : 2 * C < T) (q n : ℕ) :
    (∃ s : Fin n → ℝ, ∀ c ∈ Set.Icc C (T - C), q ≤ #{i | |c - s i| ≤ r}) ↔
      ∃ s : Fin n → Set.Icc (0 : ℝ) (T - 2 * C), ∀ x, q ≤ #{i | dist x (s i) ≤ r} := by
  have h0 : (0 : ℝ) ≤ T - 2 * C := by linarith
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨fun i => Set.projIcc 0 (T - 2 * C) h0 (s i - C), fun x => ?_⟩
    refine (hs (x + C) ⟨by linarith [x.2.1], by linarith [x.2.2]⟩).trans (card_le_card ?_)
    intro i hi
    have hi : |(x : ℝ) + C - s i| ≤ r := by simpa using hi
    have h1 := Set.abs_projIcc_sub_projIcc h0 (c := (x : ℝ)) (d := s i - C)
    rw [Set.projIcc_val] at h1
    rw [mem_filter, Subtype.dist_eq, Real.dist_eq]
    refine ⟨mem_univ _, h1.trans ?_⟩
    rwa [show (x : ℝ) - (s i - C) = x + C - s i by ring]
  · rintro ⟨s, hs⟩
    refine ⟨fun i => s i + C, fun c hc => ?_⟩
    refine (hs ⟨c - C, by linarith [hc.1], by linarith [hc.2]⟩).trans (card_le_card ?_)
    intro i hi
    have hi := (mem_filter.mp hi).2
    rw [Subtype.dist_eq, Real.dist_eq] at hi
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rwa [show c - (s i + C) = c - C - s i by ring]

/-- **The fewest standards.** With up to `k` wrong readings it takes exactly `2 * k + 1` times as
many as with none. -/
theorem isLeast_standards (hm : 0 < m) (hmM : m < M) (he : 0 ≤ e) (hd : 0 ≤ d) (hC0 : 0 < C)
    (hC : e + d ≤ m * C) (hT : 2 * C < T) (k : ℕ) :
    IsLeast {n | ∃ s : Fin n → ℝ, ∃ D, CalibratesWithin s m M e d k T C D}
      (⌈(T - 2 * C) * (M - m) / (2 * ((M + m) * C - 2 * (e + d)))⌉₊ * (2 * k + 1)) := by
  have hMm : 0 < M - m := sub_pos.mpr hmM
  have hr : 0 < (M + m) * C - 2 * (e + d) := by
    have := mul_pos hMm hC0
    linarith
  have h := isLeast_cover_line (sub_pos.mpr hT) (div_pos hr hMm) (2 * k + 1)
  have hq : (T - 2 * C) / (2 * (((M + m) * C - 2 * (e + d)) / (M - m)))
      = (T - 2 * C) * (M - m) / (2 * ((M + m) * C - 2 * (e + d))) := by
    have h1 := hMm.ne'
    have h2 := hr.ne'
    field_simp
  rw [hq] at h
  have hset : {n | ∃ s : Fin n → ℝ, ∃ D, CalibratesWithin s m M e d k T C D}
      = {n | ∃ s : Fin n → Set.Icc (0 : ℝ) (T - 2 * C), ∀ x,
        2 * k + 1 ≤ #{i | dist x (s i) ≤ ((M + m) * C - 2 * (e + d)) / (M - m)}} := by
    ext n
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← exists_cover_iff hT]
    refine exists_congr fun s => ?_
    rw [exists_calibratesWithin_iff hm hmM he hd hC hT]
    simp only [le_div_iff₀ hMm, mul_comm (M - m)]
  rwa [hset]

/-- More standards never hurt. -/
theorem exists_standards_mono {n n' : ℕ} (h : n ≤ n')
    (H : ∃ s : Fin n → ℝ, ∃ D, CalibratesWithin s m M e d k T C D) :
    ∃ s : Fin n' → ℝ, ∃ D, CalibratesWithin s m M e d k T C D := by
  obtain ⟨s, D, hD⟩ := H
  refine ⟨fun j => if hj : (j : ℕ) < n then s ⟨j, hj⟩ else 0,
    fun y z => D (fun i => y (i.castLE h)) z, fun f hf S y hS hy x hx z hz => ?_⟩
  refine hD f hf (S.preimage (Fin.castLE h) ((Fin.castLE_injective h).injOn)) _ ?_ ?_ x hx z hz
  · refine le_trans ?_ hS
    exact card_le_card_of_injOn (Fin.castLE h) (fun i hi => by simpa using hi)
      (Fin.castLE_injective h).injOn
  · intro i hi
    have := hy (i.castLE h) (by simpa using hi)
    simpa using this

/-- `n` standards are enough if and only if `n / (2 * k + 1)`, rounded down, groups of them reach
across the range. -/
theorem exists_standards_iff (hm : 0 < m) (hmM : m < M) (he : 0 ≤ e) (hd : 0 ≤ d) (hC0 : 0 < C)
    (hC : e + d ≤ m * C) (hT : 2 * C < T) (k n : ℕ) :
    (∃ s : Fin n → ℝ, ∃ D, CalibratesWithin s m M e d k T C D) ↔
      (M - m) * T + 4 * (n / (2 * k + 1) : ℕ) * (e + d)
        ≤ C * (2 * (M - m) + 2 * (n / (2 * k + 1) : ℕ) * (M + m)) := by
  have hr : 0 < (M + m) * C - 2 * (e + d) := by
    have := mul_pos (sub_pos.mpr hmM) hC0
    linarith
  have h := isLeast_standards hm hmM he hd hC0 hC hT k
  have h1 : (∃ s : Fin n → ℝ, ∃ D, CalibratesWithin s m M e d k T C D) ↔
      ⌈(T - 2 * C) * (M - m) / (2 * ((M + m) * C - 2 * (e + d)))⌉₊ * (2 * k + 1) ≤ n :=
    ⟨fun H => h.2 H, fun H => exists_standards_mono H h.1⟩
  rw [h1, ← Nat.le_div_iff_mul_le (Nat.succ_pos _), Nat.ceil_le, div_le_iff₀ (by linarith)]
  constructor <;> intro H <;> linarith

/-- **The best possible error of `n` standards**, when at least one group of `2 * k + 1` is there.
More standards bring it down to `(e + d) / m` and never below. -/
theorem isLeast_calibration_error (hm : 0 < m) (hmM : m < M) (he : 0 ≤ e) (hd : 0 ≤ d)
    (hT : 2 * (e + d) < m * T) {n : ℕ} (hn : 2 * k + 1 ≤ n) :
    IsLeast {C | ∃ s : Fin n → ℝ, ∃ D, CalibratesWithin s m M e d k T C D}
      (max ((e + d) / m) (((M - m) * T + 4 * (n / (2 * k + 1) : ℕ) * (e + d))
        / (2 * (M - m) + 2 * (n / (2 * k + 1) : ℕ) * (M + m)))) := by
  have hN : (1 : ℝ) ≤ (n / (2 * k + 1) : ℕ) := by
    exact_mod_cast (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by omega)
  have hiff := fun C hC0 hC hCT =>
    exists_standards_iff (T := T) (C := C) hm hmM he hd hC0 hC hCT k n
  generalize ((n / (2 * k + 1) : ℕ) : ℝ) = N at hN hiff ⊢
  have hMm : 0 < M - m := sub_pos.mpr hmM
  have hT0 : 0 < T := by
    by_contra! h0
    have := mul_nonpos_of_nonneg_of_nonpos hm.le h0
    linarith
  have hden : 0 < 2 * (M - m) + 2 * N * (M + m) := by
    have := mul_pos (by linarith : 0 < N) (by linarith : 0 < M + m)
    linarith
  have hmT := mul_pos hm hT0
  have hnum : 0 < (M - m) * T + 4 * N * (e + d) := by
    have h1 := mul_pos hMm hT0
    have h2 := mul_nonneg (by linarith : 0 ≤ N) (by linarith : 0 ≤ e + d)
    linarith
  set Q := ((M - m) * T + 4 * N * (e + d)) / (2 * (M - m) + 2 * N * (M + m)) with hQ
  have hQ0 : 0 < Q := div_pos hnum hden
  have hQT : 2 * Q < T := by
    have h1 : Q < T / 2 := by
      rw [hQ, div_lt_iff₀ hden]
      have h2 : 2 * (e + d) < (M + m) * T / 2 := by
        have := mul_lt_mul_of_pos_right hmM hT0
        linarith
      have h3 := mul_lt_mul_of_pos_left h2 (by linarith : 0 < N)
      linarith
    linarith
  have heT : 2 * ((e + d) / m) < T := by
    have : (e + d) / m < T / 2 := by
      rw [div_lt_iff₀ hm]
      linarith
    linarith
  have hmax : 2 * max ((e + d) / m) Q < T := by
    rcases max_choice ((e + d) / m) Q with h | h <;> rw [h] <;> assumption
  have hleft : ∀ {C}, (e + d) / m ≤ C → e + d ≤ m * C := by
    intro C hC
    rw [div_le_iff₀ hm] at hC
    linarith
  constructor
  · refine (hiff _ (hQ0.trans_le (le_max_right _ _)) (hleft (le_max_left _ _)) hmax).mpr ?_
    rw [← div_le_iff₀ hden]
    exact le_max_right _ _
  · rintro C ⟨s, D, hD⟩
    by_contra! hlt
    have hCe : (e + d) / m ≤ C := by
      by_contra! h
      rw [lt_div_iff₀ hm] at h
      exact not_calibratesWithin hm hmM.le he hd hT0.le (by linarith) (by linarith) ⟨D, hD⟩
    have hCQ : C < Q := (lt_max_iff.mp hlt).resolve_left (not_lt.mpr hCe)
    have hC0 : 0 ≤ C := (div_nonneg (by linarith) hm.le).trans hCe
    have h1 := (hiff ((C + Q) / 2) (by linarith) (hleft (by linarith)) (by linarith)).mp
      ⟨s, D, fun f hf S y hS hy x hx z hz => (hD f hf S y hS hy x hx z hz).trans (by linarith)⟩
    rw [← div_le_iff₀ hden] at h1
    linarith

end WaveLib.Recovery
