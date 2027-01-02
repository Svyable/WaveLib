/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: 0BSD
Authors: Sven Hardy Benson
-/
module

public import WaveLib.Recovery.AgriSoil
public import WaveLib.Recovery.SensorSpacing

/-! # How many soil moisture probes it takes to water only where it is needed

Water in the root zone changes along a planted row, or around the wheel track of a centre pivot, by
at most `L` per metre. Probes read it within `e`, and up to `k` of them may be broken without anyone
knowing. Each spot either gets an irrigation of depth `A` or none. A good rule waters every spot
with less than the trigger `w`, and never adds water to a spot where the root zone cannot hold it.

* `exists_goodRule_iff`: a good rule exists if and only if the probes give the water everywhere
  within half of the room `capacity - A - w` left by the irrigation.
* `isLeast_probes_row`, `isLeast_probes_circle`: the exact fewest probes on a row and on a circle.
* `row_example`, `circle_example`: 27 on a row of 330 m and 25 on a circle of the same length.
* `no_goodRule`: with a room of only `2 * e` no number of probes on a row is enough. -/

@[expose] public section

namespace AgriLib.FieldProbes

open WaveLib.Recovery WaveLib.Sampling AgriLib.SoilCrops
open scoped NNReal

variable {X ι : Type*} [PseudoMetricSpace X] {s : ι → X} {L : ℝ≥0} {k : ℕ} {e w A c T : ℝ}

/-- `W y` are the spots that get the irrigation `A` when the probes show `y`. Although up to `k`
probes may show anything, every spot with less water than `w` is among them, and after the
irrigation no spot among them holds more than `c`. -/
def GoodRule (s : ι → X) (L : ℝ≥0) (e : ℝ) (k : ℕ) (w A c : ℝ) (W : (ι → ℝ) → Set X) : Prop :=
  ∀ f : X → ℝ, LipschitzWith L f → ∀ (S : Finset ι) (y : ι → ℝ), S.card ≤ k →
    (∀ i ∉ S, |y i - f (s i)| ≤ e) → ∀ x, (f x < w → x ∈ W y) ∧ (x ∈ W y → f x + A ≤ c)

/-- **Watering right is as hard as mapping the water**: a good rule exists if and only if the probes
give the water at every spot within half of the room `c - A - w`. -/
theorem exists_goodRule_iff :
    (∃ W, GoodRule s L e k w A c W) ↔
      ∃ D, MapsWithin s L (fun _ => e) k ((c - A - w) / 2) D := by
  constructor
  · rintro ⟨W, hW⟩
    have h : ∀ x, ∃ D : (ι → ℝ) → ℝ, ∀ (f : X → ℝ) y,
        (LipschitzWith L f ∧ ∃ S : Finset ι, S.card ≤ k ∧ ∀ i ∉ S, |y i - f (s i)| ≤ e) →
          |D y - f x| ≤ (c - A - w) / 2 := by
      intro x
      refine (exists_decoder_iff _ (fun f : X → ℝ => f x) _).mpr ?_
      rintro f g y ⟨hf, S, hS, hy⟩ ⟨hg, S', hS', hy'⟩
      by_contra! hlt
      -- move both fields so that the spot is too dry under `g` and too wet under `f`
      let a : ℝ := (c - A + w) / 2 - (f x + g x) / 2
      have hshift : ∀ {h : X → ℝ}, LipschitzWith L h → LipschitzWith L fun z => h z + a := by
        intro h hh
        refine LipschitzWith.of_dist_le_mul fun p q => ?_
        rw [dist_add_right]
        exact hh.dist_le_mul p q
      have hread : ∀ {h : X → ℝ} {i}, |y i - h (s i)| ≤ e → |y i + a - (h (s i) + a)| ≤ e := by
        intro h i hi
        rwa [add_sub_add_right_eq_sub]
      have h1 := (hW (fun z => g z + a) (hshift hg) S' (fun i => y i + a) hS'
        (fun i hi => hread (hy' i hi)) x).1 (by simp only [a]; linarith)
      have h2 := (hW (fun z => f z + a) (hshift hf) S (fun i => y i + a) hS
        (fun i hi => hread (hy i hi)) x).2 h1
      simp only [a] at h2
      linarith
    choose D hD using h
    exact ⟨fun y x => D x y, fun f hf S y hS hy x => hD x f y ⟨hf, S, hS, hy⟩⟩
  · rintro ⟨D, hD⟩
    refine ⟨fun y => {x | D y x < (c - A + w) / 2}, fun f hf S y hS hy x => ?_⟩
    have h := abs_le.mp (hD f hf S y hS hy x)
    rw [Set.mem_ofPred_eq]
    constructor <;> intro hx <;> linarith [h.1, h.2]

/-- **The fewest probes on a row** of length `T`: `2 * k + 1` at each of
`⌈L * T / (c - A - w - 2 * e)⌉₊` places. -/
theorem isLeast_probes_row (hT : 0 < T) (hL : 0 < L) (he : 0 ≤ e) (hroom : 2 * e < c - A - w)
    (k : ℕ) :
    IsLeast {n | ∃ s : Fin n → Set.Icc (0 : ℝ) T, ∃ W, GoodRule s L e k w A c W}
      (⌈L * T / (c - A - w - 2 * e)⌉₊ * (2 * k + 1)) := by
  have h := isLeast_sensors_line (C := (c - A - w) / 2) hT hL he (by linarith) k
  rw [show 2 * ((c - A - w) / 2 - e) = c - A - w - 2 * e by ring] at h
  simpa only [exists_goodRule_iff] using h

/-- **The fewest probes around a circle** of length `T`, evenly spaced. -/
theorem isLeast_probes_circle [Fact (0 < T)] (hL : 0 < L) (he : 0 ≤ e)
    (hroom : 2 * e < c - A - w) (hlong : c - A - w - 2 * e ≤ L * T) (k : ℕ) :
    IsLeast {n | ∃ s : Fin n → AddCircle T, ∃ W, GoodRule s L e k w A c W}
      ⌈(2 * k + 1) * (L * T / (c - A - w - 2 * e))⌉₊ := by
  have h := isLeast_sensors_ring (T := T) (C := (c - A - w) / 2) hL he (by linarith)
    (by linarith) k
  rw [show 2 * ((c - A - w) / 2 - e) = c - A - w - 2 * e by ring] at h
  simpa only [exists_goodRule_iff] using h

/-- **Some room is needed beyond the error of a probe**: when the irrigation leaves a room of only
`2 * e`, no number of probes on a row allows a good rule, even if none is broken. -/
theorem no_goodRule (hT : 0 < T) (hL : 0 < L) (he : 0 ≤ e) (hroom : c - A - w = 2 * e) {n : ℕ}
    (s : Fin n → Set.Icc (0 : ℝ) T) : ¬ ∃ W, GoodRule s L e k w A c W := by
  rw [exists_goodRule_iff, hroom, mul_div_cancel_left₀ _ two_ne_zero]
  exact no_sensors_line hT hL he s

/-- Roots 600 mm deep hold 90 mm of water between wilting at 15% and field capacity at 30%. -/
theorem capacity_example : rootWaterCapacity 600 (3 / 10) (3 / 20) = 90 := by
  rw [rootWaterCapacity, max_eq_right (by norm_num)]
  norm_num

/-- A row of 330 m. The water changes by at most 0.3 mm per metre, probes are right within 4 mm and
one may be broken. Spots below 45 mm get 25 mm. It takes 27 probes, three at each of nine places. -/
theorem row_example :
    IsLeast {n | ∃ s : Fin n → Set.Icc (0 : ℝ) 330, ∃ W,
      GoodRule s (3 / 10) 4 1 45 25 (rootWaterCapacity 600 (3 / 10) (3 / 20)) W} 27 := by
  have h := isLeast_probes_row (T := 330) (L := 3 / 10) (e := 4) (w := 45) (A := 25)
    (c := rootWaterCapacity 600 (3 / 10) (3 / 20)) (by norm_num) (by positivity) (by norm_num)
    (by rw [capacity_example]; norm_num) 1
  have hn : ⌈((3 / 10 : ℝ≥0) : ℝ) * 330 /
      (rootWaterCapacity 600 (3 / 10) (3 / 20) - 25 - 45 - 2 * 4)⌉₊ = 9 := by
    rw [capacity_example, Nat.ceil_eq_iff (by norm_num)]
    push_cast
    norm_num
  rwa [hn] at h

instance circle_length_pos : Fact ((0 : ℝ) < 330) := ⟨by norm_num⟩

/-- The same field around a circle of 330 m takes 25 evenly spaced probes. -/
theorem circle_example :
    IsLeast {n | ∃ s : Fin n → AddCircle (330 : ℝ), ∃ W,
      GoodRule s (3 / 10) 4 1 45 25 (rootWaterCapacity 600 (3 / 10) (3 / 20)) W} 25 := by
  have h := isLeast_probes_circle (T := 330) (L := 3 / 10) (e := 4) (w := 45) (A := 25)
    (c := rootWaterCapacity 600 (3 / 10) (3 / 20)) (by positivity) (by norm_num)
    (by rw [capacity_example]; norm_num) (by rw [capacity_example]; push_cast; norm_num) 1
  have hn : ⌈(2 * ((1 : ℕ) : ℝ) + 1) * (((3 / 10 : ℝ≥0) : ℝ) * 330 /
      (rootWaterCapacity 600 (3 / 10) (3 / 20) - 25 - 45 - 2 * 4))⌉₊ = 25 := by
    rw [capacity_example, Nat.ceil_eq_iff (by norm_num)]
    push_cast
    norm_num
  rwa [hn] at h

end AgriLib.FieldProbes
