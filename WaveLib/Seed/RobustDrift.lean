-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.Seed.DriftRecovery
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Shared gain from independently drifting traces with whole-trace faults

Each trusted trace has its own time grid, template, affine baseline and pointwise
noise allowance. All trusted traces share a nonnegative gain. A fault may replace
an entire trace arbitrarily. The decoder knows a nonempty family of possible fault
masks but does not observe the actual mask.

A radius R is achievable exactly when the complement of every union of two masks
contains a trace with three-point gain radius at most R. For at most k faults
this says that more than 2k traces must individually meet R. One explicit decoder
takes the minimum, over candidate masks, of the maximum surviving qualified
three-point estimate. The converse permits unrestricted decoders reading every
sample, including samples not used in the three-point estimates.

The two-mask criterion follows the idea in FormalChem's OutlierRecovery module.
Here the upper bound constructs a finite decoder and the lower bound aligns
indistinguishable gain pairs across heterogeneous WaveLib drift models.
-/

@[expose] public noncomputable section

namespace WaveLib.Metrics.Drift.Panel

variable {n N : ℕ}

/-- A template below its reference chord. The baseline values are unknown. -/
structure Channel (N : ℕ) where
  t : Fin N → ℝ
  x : Fin N → ℝ
  l : Fin N
  r : Fin N
  m : Fin N
  ε : ℝ
  noise : 0 ≤ ε
  left : t l = 0
  right : t r = 1
  interior : 0 ≤ t m ∧ t m ≤ 1
  positive : 0 < gap t x l r m
  peak : ∀ j, 0 ≤ gap t x l r j ∧ gap t x l r j ≤ gap t x l r m

/-- Optimal gain radius of one undamaged trace. -/
def radius (a : Channel N) : ℝ := 2 * a.ε / gap a.t a.x a.l a.r a.m

/-- The qualification test is equivalent to existence of any full-trace estimator. -/
theorem qualified_iff (a : Channel N) (R : ℝ) :
    radius a ≤ R ↔ ∃ d, Guarantees a.t a.x a.ε R d :=
  (attainable_iff a.noise a.left a.right a.interior a.positive a.peak).symm

/-- All channels with the requested individual precision. -/
def qualified (p : Fin n → Channel N) (R : ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => radius (p i) ≤ R)

/-- The family K lists the allowed sets of entirely unreliable traces. -/
def Handles (p : Fin n → Channel N) (K : Finset (Finset (Fin n))) (R : ℝ)
    (decode : (Fin n → Fin N → ℝ) → ℝ) : Prop :=
  ∀ (z : Fin n → Fin N → ℝ) (g : ℝ) (S : Finset (Fin n)), S ∈ K → 0 ≤ g →
    (∀ i ∉ S, Fits (p i).t (p i).x (z i) (p i).ε g) → |decode z - g| ≤ R

/-- Two possible fault masks cannot cover every qualified trace. -/
def Survives (K : Finset (Finset (Fin n))) (P : Finset (Fin n)) : Prop :=
  ∀ S ∈ K, ∀ T ∈ K, ∃ i ∈ P, i ∉ S ∧ i ∉ T

/-- Largest estimate among qualified traces remaining after discarding S.
The empty fallback is unreachable under the survival hypothesis. -/
def high (p : Fin n → Channel N) (R : ℝ) (z : Fin n → Fin N → ℝ)
    (S : Finset (Fin n)) : ℝ :=
  if h : (qualified p R \ S).Nonempty then
    (qualified p R \ S).sup' h fun i =>
      recover (p i).t (p i).x (p i).l (p i).r (p i).m (z i)
  else 0

/-- Finite minimum of maxima. Neither the gain nor the true fault mask is an input. -/
def trim (p : Fin n → Channel N) {K : Finset (Finset (Fin n))} (hK : K.Nonempty)
    (R : ℝ) (z : Fin n → Fin N → ℝ) : ℝ :=
  K.inf' hK (high p R z)

variable {p : Fin n → Channel N} {K : Finset (Finset (Fin n))} {R : ℝ}

/-- The explicit rule attains the promised radius, even when the sign and
magnitude of the faults are unrestricted. -/
theorem trim_handles (hK : K.Nonempty) (hs : Survives K (qualified p R)) :
    Handles p K R (trim p hK R) := by
  intro z g S hS _ hz
  let v := fun i => recover (p i).t (p i).x (p i).l (p i).r (p i).m (z i)
  have good (i) (hi : i ∈ qualified p R) (hok : i ∉ S) : |v i - g| ≤ R := by
    exact (recover_guarantees (p i).left (p i).right (p i).interior (p i).positive
      (z i) g (hz i hok)).trans (Finset.mem_filter.mp hi).2
  have low : g - R ≤ trim p hK R z := by
    refine Finset.le_inf' hK (high p R z) ?_
    intro T hT
    obtain ⟨i, hi, hiS, hiT⟩ := hs S hS T hT
    have hit : i ∈ qualified p R \ T := Finset.mem_sdiff.mpr ⟨hi, hiT⟩
    unfold high
    rw [dite_eq_left (show (qualified p R \ T).Nonempty from ⟨i, hit⟩)]
    exact Finset.le_sup'_of_le v hit (by linarith [(abs_le.mp (good i hi hiS)).1])
  have up : trim p hK R z ≤ g + R := by
    refine (Finset.inf'_le (high p R z) hS).trans ?_
    obtain ⟨i, hi, hiS, _⟩ := hs S hS S hS
    have ht : (qualified p R \ S).Nonempty := ⟨i, Finset.mem_sdiff.mpr ⟨hi, hiS⟩⟩
    unfold high
    rw [dite_eq_left ht]
    refine Finset.sup'_le ht v ?_
    intro j hj
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_sdiff.mp hj
    linarith [(abs_le.mp (good j hj₁ hj₂)).2]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem exact_trace (a : Channel N) {g : ℝ} (hg : 0 ≤ g) :
    Fits a.t a.x (fun j => g * a.x j) a.ε g := by
  refine ⟨hg, 0, 0, fun j => ?_⟩
  simpa using a.noise

/-- A common trace for gains 0 and 2d at every d up to the single-trace radius.
The two baseline choices need not agree. -/
theorem common_trace (a : Channel N) {d : ℝ} (hd : 0 ≤ d) (hr : d ≤ radius a) :
    ∃ y, Fits a.t a.x y a.ε 0 ∧ Fits a.t a.x y a.ε (2 * d) := by
  have h (j) : 0 ≤ d * gap a.t a.x a.l a.r j ∧
      d * gap a.t a.x a.l a.r j ≤ 2 * a.ε :=
    ⟨mul_nonneg hd (a.peak j).1, (mul_le_mul_of_nonneg_left (a.peak j).2 hd).trans
      ((le_div_iff₀ a.positive).mp hr)⟩
  refine ⟨fun j => a.ε - d * gap a.t a.x a.l a.r j, ?_, ?_⟩
  · refine ⟨le_rfl, 0, 0, fun j => abs_le.mpr ?_⟩
    constructor <;> linarith only [(h j).1, (h j).2]
  · refine ⟨by linarith, 2 * a.ε - 2 * d * a.x a.l,
      2 * a.ε - 2 * d * a.x a.r, fun j => abs_le.mpr ?_⟩
    have hj := h j
    unfold gap at hj ⊢
    constructor <;> linarith only [hj.1, hj.2]

private theorem widen (p : Fin n → Channel N) (R : ℝ) :
    ∃ d, R < d ∧ ∀ i ∉ qualified p R, d ≤ radius (p i) := by
  let b := Finset.univ \ qualified p R
  have hb (i) : i ∈ b ↔ i ∉ qualified p R := by simp [b]
  by_cases h : b.Nonempty
  · obtain ⟨j, hj, hmin⟩ := b.exists_min_image (fun i => radius (p i)) h
    have hweak := (hb j).mp hj
    refine ⟨radius (p j), lt_of_not_ge ?_, fun i hi => hmin i ((hb i).mpr hi)⟩
    exact fun hq => hweak (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)
  · exact ⟨R + 1, by linarith, fun i hi => (h ⟨i, (hb i).mpr hi⟩).elim⟩

/-- Necessity for an arbitrary decoder reading all samples. Covering every
qualified trace by two masks allows the same data at gains farther than 2R apart. -/
theorem necessary {decode : (Fin n → Fin N → ℝ) → ℝ} (h : Handles p K R decode) :
    Survives K (qualified p R) := by
  intro S hS T hT
  by_contra hbad
  have hR : 0 ≤ R := (abs_nonneg _).trans
    (h (fun i j => 0 * (p i).x j) 0 S hS le_rfl (fun i _ => exact_trace (p i) le_rfl))
  obtain ⟨d, hd, hweak⟩ := widen p R
  have hd₀ := hR.trans hd.le
  have hd₂ : 0 ≤ 2 * d := by linarith
  have pair (i : Fin n) :
      ∃ y, (i ∉ S → Fits (p i).t (p i).x y (p i).ε 0) ∧
        (i ∉ T → Fits (p i).t (p i).x y (p i).ε (2 * d)) := by
    by_cases hi : i ∈ S
    · exact ⟨_, fun hn => (hn hi).elim, fun _ => exact_trace (p i) hd₂⟩
    by_cases hj : i ∈ T
    · exact ⟨_, fun _ => exact_trace (p i) le_rfl, fun hn => (hn hj).elim⟩
    have hq : i ∉ qualified p R := fun hmem => hbad ⟨i, hmem, hi, hj⟩
    obtain ⟨y, hy, hy'⟩ := common_trace (p i) hd₀ (hweak i hq)
    exact ⟨y, fun _ => hy, fun _ => hy'⟩
  obtain ⟨z, hz⟩ := Classical.axiomOfChoice pair
  have h₀ := (abs_le.mp (h z 0 S hS le_rfl (fun i => (hz i).1))).2
  have h₂ := (abs_le.mp (h z (2 * d) T hT hd₂ (fun i => (hz i).2))).1
  linarith only [h₀, h₂, hd]

/-- Exact tolerance criterion for a nonempty family of fault masks. -/
theorem handles_iff (hK : K.Nonempty) :
    (∃ decode, Handles p K R decode) ↔ Survives K (qualified p R) :=
  ⟨fun ⟨_, h⟩ => necessary h, fun hs => ⟨trim p hK R, trim_handles hK hs⟩⟩

/-- At most k whole traces may be replaced. -/
def masks (n k : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun S => S.card ≤ k)

/-- With a count budget, the mask test depends only on the number of qualified traces. -/
theorem survives_masks_iff (P : Finset (Fin n)) (k : ℕ) :
    Survives (masks n k) P ↔ 2 * k < P.card := by
  constructor
  · intro hs
    by_contra! hle
    obtain ⟨S, hS, hcard⟩ :=
      Finset.le_card_iff_exists_subset_card.mp (min_le_right k P.card)
    have h₁ : S ∈ masks n k := by simp [masks, hcard]
    have h₂ : P \ S ∈ masks n k := by
      simp only [masks, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.card_sdiff_of_subset hS]
      omega
    obtain ⟨i, hi, hiS, hiT⟩ := hs S h₁ (P \ S) h₂
    exact hiT (Finset.mem_sdiff.mpr ⟨hi, hiS⟩)
  · intro h S hS T hT
    have h₁ : S.card ≤ k := (Finset.mem_filter.mp hS).2
    have h₂ : T.card ≤ k := (Finset.mem_filter.mp hT).2
    have hc : (S ∪ T).card < P.card := (Finset.card_union_le S T).trans_lt (by omega)
    obtain ⟨i, hi⟩ := Finset.sdiff_nonempty_of_card_lt_card hc
    obtain ⟨hiP, hnot⟩ := Finset.mem_sdiff.mp hi
    exact ⟨i, hiP, fun hiS => hnot (Finset.mem_union.mpr (Or.inl hiS)),
      fun hiT => hnot (Finset.mem_union.mpr (Or.inr hiT))⟩

/-- Sharp robust gain test. The (2k+1)-st smallest individual radius is the
first achievable tolerance. If n ≤ 2k, no finite tolerance is achievable. -/
theorem robust_iff (p : Fin n → Channel N) (k : ℕ) (R : ℝ) :
    (∃ decode, Handles p (masks n k) R decode) ↔ 2 * k < (qualified p R).card :=
  (handles_iff (show (masks n k).Nonempty from ⟨∅, by simp [masks]⟩)).trans
    (survives_masks_iff _ _)

/-- A factory of identical probes keeps the clean single-trace radius precisely
when it has a strict good majority. This includes the zero-noise case. -/
theorem identical_iff (a : Channel N) (n k : ℕ) (R : ℝ) :
    (∃ decode, Handles (fun _ : Fin n => a) (masks n k) R decode) ↔
      2 * k < n ∧ radius a ≤ R := by
  rw [robust_iff]
  by_cases hr : radius a ≤ R <;> simp [qualified, hr]

end WaveLib.Metrics.Drift.Panel
