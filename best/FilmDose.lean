-- SPDX-License-Identifier: 0BSD
module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import WaveLib.Recovery.Calibration

/-!
# How many calibration strips a film dose check needs

Film darkens with dose, but not in proportion to it, and how it darkens is known only roughly: by
at least `m` and at most `M` per gray. So strips of the same film get known doses `s i`, and their
darkening is read within `ε`. Then a film from the treatment plan is read within `ε` too. Up to `k`
of the strips may be spoiled, and nothing says which ones.

A check compares the delivered dose with the planned dose `p`. It has to pass every dose within `a`
of `p` and to fail every dose more than `b` from it. Doses in between may go either way.

* `exists_check_iff`: if `4 * ε ≤ m * (b - a)`, such a check exists if and only if each of the two
  doses `p - (a + b) / 2` and `p + (a + b) / 2`, halfway between passing and failing, has more than
  `2 * k` strips near it. Strips elsewhere do not help.
* `isLeast_strips_at_plan` and `isLeast_strips_at_edges`: the fewest strips are `2 * k + 1`, all at
  the planned dose, if that is near both halfway doses, and `2 * (2 * k + 1)` otherwise.
* `strips_for_check` and `strips_for_any_dose`: with the numbers of the worked example, two strips
  are enough to check one planned dose, and 24 are needed to measure any dose up to 8 gray with the
  same margin.

These are statements about a model with worst-case errors, not clinical evidence or advice. The
general theorem is in `WaveLib.Recovery.Calibration`, with its sources.
-/

@[expose] public section

open Finset WaveLib.Recovery

namespace CancerLib.FilmDose

variable {ι : Type*} {s : ι → ℝ} {m M ε p a b : ℝ} {k : ℕ}

/-- The check `V` sees the readings `y` of the strips and the reading `z` of the plan's film. It
passes every dose within `a` of the plan and fails every dose more than `b` from it, although up to
`k` strips may be spoiled. -/
def Checks (s : ι → ℝ) (m M ε : ℝ) (k : ℕ) (p a b : ℝ) (V : (ι → ℝ) → ℝ → Prop) : Prop :=
  ∀ f, RisesWithin m M f → ∀ (S : Finset ι) (y : ι → ℝ), #S ≤ k → (∀ i ∉ S, |y i - f (s i)| ≤ ε) →
    ∀ x, 0 ≤ x → ∀ z, |z - f x| ≤ ε → (|x - p| ≤ a → V y z) ∧ (b < |x - p| → ¬ V y z)

/-- The strips near the dose `q`, for a margin of `w` between passing and failing. -/
noncomputable def near [Fintype ι] (s : ι → ℝ) (m M ε w q : ℝ) : Finset ι :=
  {i | (M - m) * |q - s i| ≤ (M + m) * w - 2 * (ε + ε)}

theorem mem_near [Fintype ι] {w q : ℝ} {i : ι} :
    i ∈ near s m M ε w q ↔ (M - m) * |q - s i| ≤ (M + m) * w - 2 * (ε + ε) := by
  rw [near, mem_filter, and_iff_right (mem_univ i)]

/-- **A dose check needs strips at the two doses halfway between passing and failing**, and nowhere
else. -/
theorem exists_check_iff [Fintype ι] (hm : 0 < m) (hmM : m < M) (hε : 0 ≤ ε) (ha : 0 ≤ a)
    (hab : a ≤ b) (hbp : b < p) (hmargin : 4 * ε ≤ m * (b - a)) :
    (∃ V, Checks s m M ε k p a b V) ↔
      2 * k + 1 ≤ #(near s m M ε ((b - a) / 2) (p - (a + b) / 2)) ∧
        2 * k + 1 ≤ #(near s m M ε ((b - a) / 2) (p + (a + b) / 2)) := by
  classical
  have hw : 0 ≤ (b - a) / 2 := by linarith
  have hmw : ε + ε ≤ m * ((b - a) / 2) := by linarith
  constructor
  · rintro ⟨V, hV⟩
    constructor
    · by_contra! hlt
      obtain ⟨t, ht0, ht1, hpair⟩ := exists_hidden_inputs (τ := (p - b) / 2) hm hmM hε hε hw hmw
        (by linarith) hlt
      obtain ⟨f, g, hf, hg, hfg, A, B, hA, hB, hfar⟩ := hpair (p - (a + b) / 2 - t)
        (abs_le.mpr ⟨by linarith, by linarith⟩)
      obtain ⟨y, hy, hy'⟩ := exists_common_readings hε hfar
      have hz := abs_le.mp hfg
      refine (hV g hg B y hB hy' (p - (a + b) / 2 - t - ((b - a) / 2 + t)) (by linarith)
        ((f (p - (a + b) / 2 - t + ((b - a) / 2 + t))
          + g (p - (a + b) / 2 - t - ((b - a) / 2 + t))) / 2)
        (abs_le.mpr ⟨by linarith, by linarith⟩)).2 (lt_abs.mpr (Or.inr (by linarith)))
        ((hV f hf A y hA hy (p - (a + b) / 2 - t + ((b - a) / 2 + t)) (by linarith) _
          (abs_le.mpr ⟨by linarith, by linarith⟩)).1 (abs_le.mpr ⟨by linarith, by linarith⟩))
    · by_contra! hlt
      obtain ⟨t, ht0, ht1, hpair⟩ := exists_hidden_inputs (τ := (p - b) / 2) hm hmM hε hε hw hmw
        (by linarith) hlt
      obtain ⟨f, g, hf, hg, hfg, A, B, hA, hB, hfar⟩ := hpair (p + (a + b) / 2 + t)
        (abs_le.mpr ⟨by linarith, by linarith⟩)
      obtain ⟨y, hy, hy'⟩ := exists_common_readings hε hfar
      have hz := abs_le.mp hfg
      refine (hV f hf A y hA hy (p + (a + b) / 2 + t + ((b - a) / 2 + t)) (by linarith)
        ((f (p + (a + b) / 2 + t + ((b - a) / 2 + t))
          + g (p + (a + b) / 2 + t - ((b - a) / 2 + t))) / 2)
        (abs_le.mpr ⟨by linarith, by linarith⟩)).2 (lt_abs.mpr (Or.inl (by linarith)))
        ((hV g hg B y hB hy' (p + (a + b) / 2 + t - ((b - a) / 2 + t)) (by linarith) _
          (abs_le.mpr ⟨by linarith, by linarith⟩)).1 (abs_le.mpr ⟨by linarith, by linarith⟩))
  · rintro ⟨hlow, hhigh⟩
    -- pass whenever some dose that has to pass fits the readings
    refine ⟨fun y z => ∃ g, RisesWithin m M g ∧ (∃ S : Finset ι, #S ≤ k ∧
      ∀ i ∉ S, |y i - g (s i)| ≤ ε) ∧ ∃ x, |x - p| ≤ a ∧ |z - g x| ≤ ε,
      fun f hf A y hA hy x _ z hz => ⟨fun hx => ⟨f, hf, ⟨A, hA, hy⟩, x, hx, hz⟩, ?_⟩⟩
    rintro hx ⟨g, hg, ⟨B, hB, hy'⟩, x', hx', hz'⟩
    have good : ∀ q, 2 * k + 1 ≤ #(near s m M ε ((b - a) / 2) q) →
        ∃ i ∈ near s m M ε ((b - a) / 2) q, |f (s i) - g (s i)| ≤ 2 * ε := by
      intro q hq
      obtain ⟨i, hi, hiAB⟩ : ∃ i ∈ near s m M ε ((b - a) / 2) q, i ∉ A ∪ B := by
        by_contra! hsub
        have h1 := card_le_card hsub
        have h2 := card_union_le A B
        omega
      rw [mem_union, not_or] at hiAB
      have h1 := abs_le.mp (hy i hiAB.1)
      have h2 := abs_le.mp (hy' i hiAB.2)
      exact ⟨i, hi, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hx' := abs_le.mp hx'
    have hz := abs_le.mp hz
    have hz' := abs_le.mp hz'
    rcases lt_abs.mp hx with hx | hx
    · obtain ⟨i, hi, hfg⟩ := good _ hhigh
      have h1 := two_mul_le_sub (x := p + b) (x' := p + a) (a := s i) (d := ε) hmM.le (by linarith)
        (by rwa [show p + b - (p + a) = b - a by ring]) hf hg hfg (by
          rw [show p + b - (p + a) = b - a by ring,
            show (p + b + (p + a)) / 2 = p + (a + b) / 2 by ring]
          exact mem_near.mp hi)
      have h2 := (hf (p + b) x (by linarith)).1
      have h3 := (hg x' (p + a) (by linarith)).1
      have h4 := mul_pos hm (show 0 < x - (p + b) by linarith)
      have h5 := mul_nonneg hm.le (show 0 ≤ p + a - x' by linarith)
      linarith
    · obtain ⟨i, hi, hfg⟩ := good _ hlow
      have h1 := two_mul_le_sub (x := p - a) (x' := p - b) (a := s i) (d := ε) hmM.le (by linarith)
        (by rwa [show p - a - (p - b) = b - a by ring]) hg hf (by rwa [abs_sub_comm]) (by
          rw [show p - a - (p - b) = b - a by ring,
            show (p - a + (p - b)) / 2 = p - (a + b) / 2 by ring]
          exact mem_near.mp hi)
      have h2 := (hf x (p - b) (by linarith)).1
      have h3 := (hg (p - a) x' (by linarith)).1
      have h4 := mul_pos hm (show 0 < p - b - x by linarith)
      have h5 := mul_nonneg hm.le (show 0 ≤ x' - (p - a) by linarith)
      linarith

/-! ### The fewest strips -/

/-- **One place is enough.** If the planned dose is near both halfway doses, `2 * k + 1` strips with
the planned dose are enough, and nobody needs fewer. -/
theorem isLeast_strips_at_plan (hm : 0 < m) (hmM : m < M) (hε : 0 ≤ ε) (ha : 0 ≤ a) (hab : a ≤ b)
    (hbp : b < p) (hmargin : 4 * ε ≤ m * (b - a))
    (hclose : (M - m) * ((a + b) / 2) ≤ (M + m) * ((b - a) / 2) - 4 * ε) (k : ℕ) :
    IsLeast {n | ∃ s : Fin n → ℝ, ∃ V, Checks s m M ε k p a b V} (2 * k + 1) := by
  have h0 : 0 ≤ (a + b) / 2 := by linarith
  constructor
  · refine ⟨fun _ => p, (exists_check_iff hm hmM hε ha hab hbp hmargin).mpr ?_⟩
    have hall : ∀ q, |q - p| = (a + b) / 2 →
        2 * k + 1 ≤ #(near (fun _ : Fin (2 * k + 1) => p) m M ε ((b - a) / 2) q) := by
      intro q hq
      have h : near (fun _ : Fin (2 * k + 1) => p) m M ε ((b - a) / 2) q = univ :=
        eq_univ_of_forall fun i => mem_near.mpr (by rw [hq]; linarith)
      rw [h, card_univ, Fintype.card_fin]
    exact ⟨hall _ (by rw [show p - (a + b) / 2 - p = -((a + b) / 2) by ring, abs_neg,
      abs_of_nonneg h0]), hall _ (by rw [add_sub_cancel_left, abs_of_nonneg h0])⟩
  · rintro n ⟨s, hV⟩
    have h := ((exists_check_iff hm hmM hε ha hab hbp hmargin).mp hV).1
    exact (h.trans (card_le_univ _)).trans_eq (Fintype.card_fin n)

/-- **Two places are needed.** If no dose is near both halfway doses, it takes `2 * k + 1` strips at
each of them, and nobody needs fewer. -/
theorem isLeast_strips_at_edges (hm : 0 < m) (hmM : m < M) (hε : 0 ≤ ε) (ha : 0 ≤ a) (hab : a ≤ b)
    (hbp : b < p) (hmargin : 4 * ε ≤ m * (b - a))
    (hfar : (M + m) * ((b - a) / 2) - 4 * ε < (M - m) * ((a + b) / 2)) (k : ℕ) :
    IsLeast {n | ∃ s : Fin n → ℝ, ∃ V, Checks s m M ε k p a b V} (2 * (2 * k + 1)) := by
  classical
  have hMm : 0 < M - m := sub_pos.mpr hmM
  constructor
  · refine ⟨fun i => if (i : ℕ) < 2 * k + 1 then p - (a + b) / 2 else p + (a + b) / 2,
      (exists_check_iff hm hmM hε ha hab hbp hmargin).mpr ?_⟩
    have hself : (M - m) * |(0 : ℝ)| ≤ (M + m) * ((b - a) / 2) - 2 * (ε + ε) := by
      have h := mul_nonneg hMm.le (show 0 ≤ (b - a) / 2 by linarith)
      rw [abs_zero, mul_zero]
      linarith
    constructor
    · have h := card_le_card_of_injOn (s := (univ : Finset (Fin (2 * k + 1))))
        (t := near (fun i : Fin (2 * (2 * k + 1)) => if (i : ℕ) < 2 * k + 1 then p - (a + b) / 2
          else p + (a + b) / 2) m M ε ((b - a) / 2) (p - (a + b) / 2))
        (fun i => ⟨i, by omega⟩) (fun i _ => mem_near.mpr (by
          change (M - m) * |p - (a + b) / 2 - (if (i : ℕ) < 2 * k + 1 then p - (a + b) / 2
            else p + (a + b) / 2)| ≤ _
          rw [ite_eq_left i.isLt, sub_self]
          exact hself))
        (fun i _ j _ hij => Fin.ext (by simpa using hij))
      rwa [card_univ, Fintype.card_fin] at h
    · have h := card_le_card_of_injOn (s := (univ : Finset (Fin (2 * k + 1))))
        (t := near (fun i : Fin (2 * (2 * k + 1)) => if (i : ℕ) < 2 * k + 1 then p - (a + b) / 2
          else p + (a + b) / 2) m M ε ((b - a) / 2) (p + (a + b) / 2))
        (fun i => ⟨2 * k + 1 + i, by omega⟩) (fun i _ => mem_near.mpr (by
          change (M - m) * |p + (a + b) / 2 - (if 2 * k + 1 + (i : ℕ) < 2 * k + 1
            then p - (a + b) / 2 else p + (a + b) / 2)| ≤ _
          rw [ite_eq_right (by omega), sub_self]
          exact hself))
        (fun i _ j _ hij => Fin.ext (by simpa using hij))
      rwa [card_univ, Fintype.card_fin] at h
  · rintro n ⟨s, hV⟩
    obtain ⟨h1, h2⟩ := (exists_check_iff hm hmM hε ha hab hbp hmargin).mp hV
    have hdisj : Disjoint (near s m M ε ((b - a) / 2) (p - (a + b) / 2))
        (near s m M ε ((b - a) / 2) (p + (a + b) / 2)) := by
      refine disjoint_left.mpr fun i hi hi' => ?_
      have h3 := mem_near.mp hi
      have h4 := mem_near.mp hi'
      have h5 := mul_le_mul_of_nonneg_left (neg_abs_le (p - (a + b) / 2 - s i)) hMm.le
      have h6 := mul_le_mul_of_nonneg_left (le_abs_self (p + (a + b) / 2 - s i)) hMm.le
      linarith
    have h3 := card_le_univ (near s m M ε ((b - a) / 2) (p - (a + b) / 2)
      ∪ near s m M ε ((b - a) / 2) (p + (a + b) / 2))
    rw [card_union_of_disjoint hdisj, Fintype.card_fin] at h3
    omega

/-! ### The worked example

Darkening in hundredths, rising by 4 to 10 per gray, read within a tenth. -/

/-- A planned dose of 2 gray. Pass within 0.1 gray, fail beyond 0.3 gray. Two strips are enough, and
six if one may be spoiled. -/
theorem strips_for_check (k : ℕ) :
    IsLeast {n | ∃ s : Fin n → ℝ, ∃ V, Checks s 4 10 (1 / 10) k 2 (1 / 10) (3 / 10) V}
      (2 * (2 * k + 1)) :=
  isLeast_strips_at_edges (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) k

/-- To measure any dose up to 8 gray within 0.1 gray takes 24 strips, and 72 if one may be
spoiled. -/
theorem strips_for_any_dose (k : ℕ) :
    IsLeast {n | ∃ s : Fin n → ℝ, ∃ D,
      CalibratesWithin s 4 10 (1 / 10) (1 / 10) k 8 (1 / 10) D} (24 * (2 * k + 1)) := by
  have h := isLeast_standards (m := 4) (M := 10) (e := 1 / 10) (d := 1 / 10) (C := 1 / 10) (T := 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) k
  have hc : ⌈((8 : ℝ) - 2 * (1 / 10)) * (10 - 4)
      / (2 * ((10 + 4) * (1 / 10) - 2 * (1 / 10 + 1 / 10)))⌉₊ = 24 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  rwa [hc] at h

end CancerLib.FilmDose
