-- SPDX-License-Identifier: 0BSD
module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import WaveLib.Recovery.Repeat

/-!
# Double reading of tumour sizes, with a third reader only where two disagree

Several lesions are measured on a scan. A reader's measurement is within `ε` of the true diameter,
unless the reader made a mistake, such as measuring another lesion, and then it can be anything.
Usual practice is that two readers measure every lesion and a third steps in where they disagree.

* `protocol_right`: call it a disagreement when two measurements differ by more than `2 * ε`.
  Report the mean of two readers who agree, and the middle of the three measurements otherwise. If
  at most one measurement of each lesion is a mistake, every reported diameter is within `2 * ε`,
  a mistake costs at most one reading more, and where a third reader was asked the report is even
  within `ε`.
* `protocol_best`: no other way of reading, however clever, needs fewer readings for any finite
  guarantee, whichever lesions have a mistake.
* `three_readers_always`: for any guarantee better than `2 * ε` the third reader is needed for every
  lesion, even when all measurements are good and agree.
* `isLeast_readings` and `isLeast_readings_tight`: with at most one mistake on the whole scan, `m`
  lesions take exactly `2 * m + 1` readings for a guarantee of `2 * ε`, and `3 * m` for `ε`.
* `nearest_to_third` and `nearest_to_third_sharp`: if the third reader only chooses the closer one
  of the first two measurements, the error can be `3 * ε`. Taking the middle one is safer.
* `partial_response_of_reports`: when the reported sums of diameters prove a fall by 30 percent.

These are statements about a model with worst-case errors, not clinical evidence or advice. The
general theorem is in `WaveLib.Recovery.Repeat`, with its sources.
-/

@[expose] public section

open Finset WaveLib.Recovery

namespace CancerLib.DoubleReading

noncomputable section

variable {ι : Type*} [DecidableEq ι] {ε C : ℝ}

/-! ## One lesion -/

/-- The middle one of three measurements. -/
def middle (a b c : ℝ) : ℝ := max (min a b) (min (max a b) c)

/-- Two measurements can both be good if and only if they differ by at most `2 * ε`. -/
theorem can_agree_iff {a b : ℝ} : (∃ x, |a - x| ≤ ε ∧ |b - x| ≤ ε) ↔ |a - b| ≤ 2 * ε := by
  constructor
  · rintro ⟨x, ha, hb⟩
    have ha := abs_le.mp ha
    have hb := abs_le.mp hb
    exact abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
  · intro h
    have h := abs_le.mp h
    exact ⟨(a + b) / 2, abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩,
      abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩⟩

/-- The mean of two readers who agree is within `2 * ε` if one of them is right. -/
theorem abs_mean_sub_le {a b x : ℝ} (h : |a - b| ≤ 2 * ε) (hx : |a - x| ≤ ε ∨ |b - x| ≤ ε) :
    |(a + b) / 2 - x| ≤ 2 * ε := by
  have h := abs_le.mp h
  rcases hx with hx | hx <;> have hx := abs_le.mp hx <;>
    exact abs_le.mpr ⟨by linarith [h.1, h.2, hx.1, hx.2], by linarith [h.1, h.2, hx.1, hx.2]⟩

/-- The middle one of three measurements is within `ε` if two of them are. -/
theorem abs_middle_sub_le {a b c x : ℝ} (h : (|a - x| ≤ ε ∧ |b - x| ≤ ε) ∨
    (|a - x| ≤ ε ∧ |c - x| ≤ ε) ∨ (|b - x| ≤ ε ∧ |c - x| ≤ ε)) : |middle a b c - x| ≤ ε := by
  have key : ∀ r, |r - x| ≤ ε ↔ x - ε ≤ r ∧ r ≤ x + ε := fun r => by
    rw [abs_le]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  simp only [key] at h ⊢
  constructor
  · simp only [middle, le_max_iff, le_min_iff]
    tauto
  · simp only [middle, max_le_iff, min_le_iff]
    tauto

/-- **A third reader who only chooses.** If the one of two measurements that lies closer to the
third is reported, the error is at most `3 * ε`. -/
theorem nearest_to_third {a b c x : ℝ} (h : (|a - x| ≤ ε ∧ |b - x| ≤ ε) ∨
    (|a - x| ≤ ε ∧ |c - x| ≤ ε) ∨ (|b - x| ≤ ε ∧ |c - x| ≤ ε)) (hab : |a - c| ≤ |b - c|) :
    |a - x| ≤ 3 * ε := by
  have h3 : |a - x| ≤ ε → |a - x| ≤ 3 * ε := fun h => by linarith [abs_nonneg (a - x)]
  rcases h with h | h | h
  · exact h3 h.1
  · exact h3 h.1
  · have h1 := abs_sub_le a c x
    have h2 := abs_sub_le b x c
    rw [abs_sub_comm x c] at h2
    linarith [h.1, h.2]

/-- That error can occur: two readers disagree, the second and the third are right, and the first
is no further from the third than the second is. -/
theorem nearest_to_third_sharp (hε : 0 < ε) (x : ℝ) : ∃ a b c : ℝ, 2 * ε < |a - b| ∧
    |b - x| ≤ ε ∧ |c - x| ≤ ε ∧ |a - c| ≤ |b - c| ∧ |a - x| = 3 * ε := by
  refine ⟨x + 3 * ε, x - ε, x + ε, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show x + 3 * ε - (x - ε) = 4 * ε by ring, abs_of_pos (by linarith)]
    linarith
  · rw [show x - ε - x = -ε by ring, abs_neg, abs_of_pos hε]
  · rw [add_sub_cancel_left, abs_of_pos hε]
  · rw [show x + 3 * ε - (x + ε) = 2 * ε by ring, show x - ε - (x + ε) = -(2 * ε) by ring, abs_neg]
  · rw [add_sub_cancel_left, abs_of_pos (by linarith)]

/-! ## All lesions -/

/-- Two readers measure each lesion in `L`, and a third one where they differ by more than
`2 * ε`. -/
def protocol (ε : ℝ) : List ι → (ι → ℝ) → Plan ι
  | [], g => .stop g
  | i :: L, g => .read i fun a => .read i fun b =>
      if |a - b| ≤ 2 * ε then protocol ε L (Function.update g i ((a + b) / 2))
      else .read i fun c => protocol ε L (Function.update g i (middle a b c))

theorem run_read {x : ι → ℝ} {i : ι} {next : ℝ → Plan ι} {b n : ι → ℕ} {g : ι → ℝ}
    (h : Run ε x (.read i next) b n g) : ∃ a b' n', Run ε x (next a) b' n' g ∧
      b = b' + Pi.single i (if |a - x i| ≤ ε then 0 else 1) ∧ n = n' + Pi.single i 1 := by
  cases h with
  | good ha h => exact ⟨_, _, _, h, by rw [ite_eq_left ha, Pi.single_zero, add_zero], rfl⟩
  | wrong ha h => exact ⟨_, _, _, h, by rw [ite_eq_right ha.not_ge], rfl⟩

theorem run_protocol {x : ι → ℝ} {L : List ι} (hL : L.Nodup) {g₀ g : ι → ℝ} {b n : ι → ℕ}
    (h : Run ε x (protocol ε L g₀) b n g) :
    (∀ i ∉ L, g i = g₀ i ∧ b i = 0 ∧ n i = 0) ∧ ∀ i ∈ L, b i ≤ 1 →
      |g i - x i| ≤ 2 * ε ∧ n i ≤ 2 + b i ∧ (n i = 2 ∨ |g i - x i| ≤ ε) := by
  induction L generalizing g₀ b n with
  | nil =>
    rw [protocol] at h
    cases h
    exact ⟨fun _ _ => ⟨rfl, rfl, rfl⟩, fun i hi => absurd hi List.not_mem_nil⟩
  | cons i L ih =>
    obtain ⟨hi, hL⟩ := List.nodup_cons.mp hL
    rw [protocol] at h
    obtain ⟨a, b₁, n₁, h₁, rfl, rfl⟩ := run_read h
    obtain ⟨a', b₂, n₂, h₂, rfl, rfl⟩ := run_read h₁
    by_cases hab : |a - a'| ≤ 2 * ε
    · rw [ite_eq_left hab] at h₂
      obtain ⟨hout, hin⟩ := ih hL h₂
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · obtain ⟨hji, hjL⟩ := not_or.mp (List.mem_cons.not.mp hj)
        simpa [Pi.single_eq_of_ne hji, Function.update_of_ne hji] using hout j hjL
      rcases List.mem_cons.mp hj with rfl | hjL
      · obtain ⟨e1, e2, e3⟩ := hout j hi
        rw [Function.update_self] at e1
        simp only [Pi.add_apply, Pi.single_eq_same, e1, e2, e3, zero_add]
        intro hb
        refine ⟨abs_mean_sub_le hab ?_, by omega, .inl rfl⟩
        by_contra! hw
        rw [ite_eq_right hw.1.not_ge, ite_eq_right hw.2.not_ge] at hb
        omega
      · have hji : j ≠ i := fun e => hi (e ▸ hjL)
        simpa [Pi.single_eq_of_ne hji] using hin j hjL
    · rw [ite_eq_right hab] at h₂
      obtain ⟨c, b₃, n₃, h₃, rfl, rfl⟩ := run_read h₂
      obtain ⟨hout, hin⟩ := ih hL h₃
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · obtain ⟨hji, hjL⟩ := not_or.mp (List.mem_cons.not.mp hj)
        simpa [Pi.single_eq_of_ne hji, Function.update_of_ne hji] using hout j hjL
      rcases List.mem_cons.mp hj with rfl | hjL
      · obtain ⟨e1, e2, e3⟩ := hout j hi
        rw [Function.update_self] at e1
        simp only [Pi.add_apply, Pi.single_eq_same, e1, e2, e3, zero_add]
        intro hb
        have hno : ¬ (|a - x j| ≤ ε ∧ |a' - x j| ≤ ε) := fun hw => hab (can_agree_iff.mp ⟨_, hw⟩)
        have hm : |middle a a' c - x j| ≤ ε := by
          apply abs_middle_sub_le
          by_cases h1 : |a - x j| ≤ ε <;> by_cases h2 : |a' - x j| ≤ ε <;>
            by_cases h3 : |c - x j| ≤ ε <;> simp_all
        refine ⟨by linarith [abs_nonneg (middle a a' c - x j)], ?_, .inr hm⟩
        by_cases h1 : |a - x j| ≤ ε <;> by_cases h2 : |a' - x j| ≤ ε <;>
          by_cases h3 : |c - x j| ≤ ε <;> simp_all
      · have hji : j ≠ i := fun e => hi (e ▸ hjL)
        simpa [Pi.single_eq_of_ne hji] using hin j hjL

/-- **A third reader only where two disagree.** With at most one mistake per lesion, every reported
diameter is within `2 * ε`, and each mistake costs at most one reading more than two per lesion.
Where a third reader was asked, the report is within `ε`. -/
theorem protocol_right [Fintype ι] (ε : ℝ) {x : ι → ℝ} {b n : ι → ℕ} {g : ι → ℝ}
    (h : Run ε x (protocol ε univ.toList 0) b n g) {i : ι} (hb : b i ≤ 1) :
    |g i - x i| ≤ 2 * ε ∧ n i ≤ 2 + b i ∧ (n i = 2 ∨ |g i - x i| ≤ ε) :=
  (run_protocol (nodup_toList _) h).2 i (by simp) hb

/-- **No way of reading does with less.** Take any plan that is right within some `C` whenever each
lesion has at most one mistake, and any choice `b` of lesions with a mistake. In some run with just
these mistakes the plan reads each lesion at least as often as the two readers and the third do. -/
theorem protocol_best (hε : 0 ≤ ε) {p : Plan ι} (hp : Right ε {b | b ≤ fun _ => 1} C p)
    {b : ι → ℕ} (hb : b ≤ fun _ => 1) :
    ∃ x n g, Run ε x p b n g ∧ ∀ i, 2 + b i ≤ n i := by
  refine exists_reads_ge (k := fun _ => 1) hε hb (fun i e he j => ?_)
    (fun _ _ h h' => h.trans h') hp
  rcases eq_or_ne j i with rfl | hj
  · simpa using he
  · simpa [Function.update_of_ne hj] using hb j

/-- **Better than `2 * ε` takes three readers for every lesion**, even in a run where no one makes
a mistake. -/
theorem three_readers_always (hε : 0 < ε) (hC : C < 2 * ε) {p : Plan ι}
    (hp : Right ε {b | b ≤ fun _ => 1} C p) :
    ∃ x n g, Run ε x p 0 n g ∧ ∀ i, 3 ≤ n i := by
  refine two_mul_add_one_le_reads (k := fun _ => 1) (fun i e he j => ?_) hε hC hp
  rcases eq_or_ne j i with rfl | hj
  · simpa using he
  · simp [Pi.single_eq_of_ne hj]

/-- **At most one mistake on the whole scan.** Then `2 * m + 1` readings of `m` lesions are needed,
and enough, to know every diameter within `2 * ε`. -/
theorem isLeast_readings [Fintype ι] [Nonempty ι] (hε : 0 ≤ ε) :
    IsLeast {N | ∃ p : Plan ι, Right ε {b | ∑ i, b i ≤ 1} (2 * ε) p ∧
      ∀ x b n g, Run ε x p b n g → ∑ i, b i ≤ 1 → ∑ i, n i ≤ N} (2 * Fintype.card ι + 1) := by
  convert isLeast_total (ι := ι) hε le_rfl 1 using 1
  ring

/-- To know them within `ε` takes `3 * m` readings. -/
theorem isLeast_readings_tight [Fintype ι] (hε : 0 < ε) :
    IsLeast {N | ∃ p : Plan ι, Right ε {b | ∑ i, b i ≤ 1} ε p ∧
      ∀ x b n g, Run ε x p b n g → ∑ i, b i ≤ 1 → ∑ i, n i ≤ N} (3 * Fintype.card ι) := by
  convert isLeast_total_tight (ι := ι) hε le_rfl (by linarith) 1 using 1
  ring

omit [DecidableEq ι] in
/-- **A fall by 30 percent, proved by the reports.** The sums of the reported diameters at two
visits prove that the true sum fell by at least 30 percent once it does after every diameter is
moved by `C` against the claim. -/
theorem partial_response_of_reports [Fintype ι] {x y g h : ι → ℝ} (hx : ∀ i, |g i - x i| ≤ C)
    (hy : ∀ i, |h i - y i| ≤ C)
    (hfall : ∑ i, h i + Fintype.card ι * C ≤ 7 / 10 * (∑ i, g i - Fintype.card ι * C)) :
    ∑ i, y i ≤ 7 / 10 * ∑ i, x i := by
  have h1 : ∑ i, y i ≤ ∑ i, (h i + C) :=
    sum_le_sum fun i _ => by linarith [(abs_le.mp (hy i)).1]
  have h2 : ∑ i, (g i - C) ≤ ∑ i, x i :=
    sum_le_sum fun i _ => by linarith [(abs_le.mp (hx i)).2]
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h1
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at h2
  linarith

end

end CancerLib.DoubleReading
