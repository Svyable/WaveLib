/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: 0BSD
Authors: Sven Hardy Benson
-/
module

public import WaveLib.Seed.FIR
public import WaveLib.Sampling.Slew

/-! # FIR envelopes with rate-limited inputs

Samples are real amplitudes; S bounds change per sample (not per second).
The causal origin uses the native zero-padded delay. The finite LP uses
only the actually accessed input lags and extends the optimizer by
constant samples outside that window. No ADC or analog claim is made.
-/

@[expose] public section

noncomputable section

open Finset
open scoped BigOperators



namespace WaveLib.FIR

open WaveLib.Sampling

/-- Exact peak of a direct minus delayed sample at fixed output index n.
Before the delayed path starts the budget is B, not d*S. -/
def differenceRadius (B S : ℝ) (d n : ℕ) : ℝ :=
  if d ≤ n then min (2*B) ((d : ℝ)*S) else B

theorem differenceRadius_nonneg {B S : ℝ} (hb : 0 ≤ B) (hs : 0 ≤ S)
    (d n : ℕ) : 0 ≤ differenceRadius B S d n := by
  unfold differenceRadius
  split
  · exact le_min (by linarith) (mul_nonneg (by positivity) hs)
  · exact hb

theorem twoTapDifference_le {x : ℕ → ℝ} {B S : ℝ}
    (hx : ∀ k, |x k| ≤ B) (hs : SlewWithin x S) (d n : ℕ) :
    |twoTapDifference d x n| ≤ differenceRadius B S d n := by
  by_cases h : d ≤ n
  · rw [twoTapDifference, delay, ite_eq_left h, differenceRadius, ite_eq_left h]
    apply le_min
    · obtain ⟨a,b⟩ := abs_le.mp (hx n)
      obtain ⟨c,e⟩ := abs_le.mp (hx (n-d))
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · simpa only [Nat.sub_add_cancel h] using abs_sub_steps hs (n-d) d
  · simpa only [twoTapDifference, delay, ite_eq_right h, sub_zero, differenceRadius] using hx n

/-- The exact radius is attained at every fixed output index, including
startup, zero lag, zero slew or zero full scale. -/
theorem twoTapDifference_attains {B S : ℝ} (hb : 0 ≤ B) (hs : 0 ≤ S) (d n : ℕ) :
    ∃ x : ℕ → ℝ, (∀ k, |x k| ≤ B) ∧ SlewWithin x S ∧
      twoTapDifference d x n = differenceRadius B S d n := by
  by_cases h : d ≤ n
  · refine ⟨boundedRamp B S (n-d), boundedRamp_abs hb hs _,
      boundedRamp_slew hs _, ?_⟩
    unfold twoTapDifference differenceRadius
    rw [ite_eq_left h, delay, ite_eq_left h]
    unfold boundedRamp
    have hnd : n-(n-d)=d := by omega
    rw [hnd, Nat.sub_self]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [min_eq_right (by linarith : -B ≤ B)]
    by_cases hh : 2*B ≤ (d : ℝ)*S
    · rw [min_eq_left (by linarith : B ≤ -B+(d : ℝ)*S), min_eq_left hh]
      ring
    · rw [min_eq_right (by linarith : -B+(d : ℝ)*S ≤ B),
        min_eq_right (le_of_not_ge hh)]
      ring
  · refine ⟨fun _ => B, fun _ => (abs_of_nonneg hb).le, ?_, ?_⟩
    · intro k
      simp [difference, hs]
    · simp [twoTapDifference, delay, differenceRadius, h]

/-- Opposite signed taps of arbitrary magnitude: necessary and sufficient
headroom at a fixed sample index for all rate-limited inputs. -/
theorem twoTapDifference_safe_iff {B S C : ℝ} (hb : 0 ≤ B) (hs : 0 ≤ S)
    (g : ℝ) (d n : ℕ) :
    (∀ x : ℕ → ℝ, (∀ k, |x k| ≤ B) → SlewWithin x S →
      |g*twoTapDifference d x n| ≤ C) ↔ |g| *differenceRadius B S d n ≤ C := by
  constructor
  · intro h
    obtain ⟨x,hx,hsl,he⟩ := twoTapDifference_attains hb hs d n
    have hh := h x hx hsl
    rw [he, abs_mul, abs_of_nonneg (differenceRadius_nonneg hb hs d n)] at hh
    exact hh
  · intro h x hx hsl
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (twoTapDifference_le hx hsl d n)
      (abs_nonneg g)).trans h

/-- Centered decomposition: the DC component plus differences at each tap lag. -/
theorem tapOutput_centered {K : ℕ} (h : Fin K → ℝ) (x : ℕ → ℝ) (n : ℕ) :
    tapOutput h x n = tapDCGain h*x n - ∑ i, h i*twoTapDifference i.val x n := by
  unfold tapOutput tapDCGain
  rw [sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold twoTapDifference
  ring

/-- A directly checkable (not generally exact) slew-aware bound for any FIR.
Startup lags use the true zero-padded radius; the DC term stays explicit. -/
theorem tapOutput_slew_bound {K : ℕ} (h : Fin K → ℝ) {x : ℕ → ℝ} {B S : ℝ}
    (hx : ∀ k, |x k| ≤ B) (hs : SlewWithin x S) (n : ℕ) :
    |tapOutput h x n| ≤ |tapDCGain h| *B +
      ∑ i, |h i| *differenceRadius B S i.val n := by
  rw [tapOutput_centered]
  have ha : |tapDCGain h*x n| ≤ |tapDCGain h| *B := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hx n) (abs_nonneg _)
  have hb : |∑ i, h i*twoTapDifference i.val x n| ≤
      ∑ i, |h i| *differenceRadius B S i.val n := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (twoTapDifference_le hx hs i.val n) (abs_nonneg _)
  calc
    _ ≤ |tapDCGain h*x n| + |∑ i, h i*twoTapDifference i.val x n| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        (abs_add_le (tapDCGain h*x n) (-(∑ i, h i*twoTapDifference i.val x n)))
    _ ≤ _ := add_le_add ha hb

/-- Zero-DC filters consume only the difference budget. -/
theorem zeroDC_slew_bound {K : ℕ} (h : Fin K → ℝ) (hdc : tapDCGain h=0)
    {x : ℕ → ℝ} {B S : ℝ} (hx : ∀ k, |x k| ≤ B) (hs : SlewWithin x S) (n : ℕ) :
    |tapOutput h x n| ≤ ∑ i, |h i| *differenceRadius B S i.val n := by
  simpa [hdc] using tapOutput_slew_bound h hx hs n


/-- Bounded lag coordinates with inequalities on adjacent lags.
The absolute-value inequalities are equivalent to pairs of linear inequalities. -/
def lagPolytope (m : ℕ) (B S : ℝ) : Set (Fin m → ℝ) :=
  Set.Icc (fun _ => -B) (fun _ => B) ∩
    ⋂ i : Fin m, ⋂ j : Fin m, ⋂ (_ : j.val = i.val+1),
      {y : Fin m → ℝ | |y j-y i| ≤ S}

theorem mem_lagPolytope {m : ℕ} {B S : ℝ} {y : Fin m → ℝ} :
    y ∈ lagPolytope m B S ↔
      (∀ i, |y i| ≤ B) ∧ (∀ i j : Fin m, j.val=i.val+1 → |y j-y i| ≤ S) := by
  simp only [lagPolytope, Set.mem_inter_iff, Set.mem_Icc, Set.mem_iInter, Pi.le_def]
  constructor
  · intro ⟨⟨hl,hu⟩,hs⟩
    exact ⟨fun i => abs_le.mpr ⟨hl i, hu i⟩, hs⟩
  · intro ⟨ha,hs⟩
    exact ⟨⟨fun i => (abs_le.mp (ha i)).1, fun i => (abs_le.mp (ha i)).2⟩, hs⟩

theorem lagPolytope_compact (m : ℕ) (B S : ℝ) :
    IsCompact (lagPolytope m B S) := by
  unfold lagPolytope
  apply isCompact_Icc.inter_right
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le ((continuous_apply j).sub (continuous_apply i)).abs continuous_const

theorem lagPolytope_zero {m : ℕ} {B S : ℝ} (hb : 0 ≤ B) (hs : 0 ≤ S) :
    (fun _ : Fin m => (0 : ℝ)) ∈ lagPolytope m B S := by
  apply mem_lagPolytope.mpr
  exact ⟨fun _ => by simpa using hb, fun _ _ _ => by simpa using hs⟩

theorem lagPolytope_neg {m : ℕ} {B S : ℝ} {y : Fin m → ℝ}
    (hy : y ∈ lagPolytope m B S) : (fun i => -y i) ∈ lagPolytope m B S := by
  obtain ⟨ha,hs⟩ := mem_lagPolytope.mp hy
  apply mem_lagPolytope.mpr
  refine ⟨fun i => by simpa using ha i, fun i j hij => ?_⟩
  rw [show -y j - -y i = -(y j-y i) by ring, abs_neg]
  exact hs i j hij

/-- The input values read by causal FIR taps, current sample first. -/
def restrictLags {m : ℕ} (x : ℕ → ℝ) (n : ℕ) (i : Fin m) : ℝ :=
  x (n-i.val)

theorem restrictLags_feasible {m n : ℕ} {x : ℕ → ℝ} {B S : ℝ}
    (hm : m ≤ n+1) (hx : ∀ k, |x k| ≤ B) (hs : SlewWithin x S) :
    restrictLags (m := m) x n ∈ lagPolytope m B S := by
  apply mem_lagPolytope.mpr
  refine ⟨fun i => hx _, ?_⟩
  intro i j hij
  have hji : n-j.val+1 = n-i.val := by omega
  have h := hs (n-j.val)
  change |x (n-j.val+1) - x (n-j.val)| ≤ S at h
  rw [hji] at h
  simpa only [restrictLags, abs_sub_comm] using h

/-- Clamp a natural-time sample to the available lag-coordinate window. -/
def clampedLag {m : ℕ} (hm : 0 < m) (n k : ℕ) : Fin m :=
  ⟨min (m-1) (n-k), (min_le_left _ _).trans_lt (by omega)⟩

/-- Constant extension past both endpoints; the empty vector uses silence. -/
def realizeLags {m : ℕ} (n : ℕ) (y : Fin m → ℝ) (k : ℕ) : ℝ :=
  if hm : 0 < m then y (clampedLag hm n k) else 0

theorem realizeLags_feasible {m n : ℕ} {y : Fin m → ℝ} {B S : ℝ}
    (hb : 0 ≤ B) (hs : 0 ≤ S) (hy : y ∈ lagPolytope m B S) :
    (∀ k, |realizeLags n y k| ≤ B) ∧ SlewWithin (realizeLags n y) S := by
  obtain ⟨ha,hd⟩ := mem_lagPolytope.mp hy
  by_cases hm : 0 < m
  · constructor
    · intro k
      simpa [realizeLags, hm] using ha (clampedLag hm n k)
    · intro k
      change |realizeLags n y (k+1) - realizeLags n y k| ≤ S
      simp [realizeLags, hm]
      have hstep : (clampedLag hm n k).val = (clampedLag hm n (k+1)).val ∨
          (clampedLag hm n k).val = (clampedLag hm n (k+1)).val+1 := by
        change min (m-1) (n-k) = min (m-1) (n-(k+1)) ∨
          min (m-1) (n-k) = min (m-1) (n-(k+1))+1
        omega
      rcases hstep with h|h
      · have he : clampedLag hm n k = clampedLag hm n (k+1) := Fin.ext h
        rw [he, sub_self, abs_zero]
        exact hs
      · have hh := hd (clampedLag hm n (k+1)) (clampedLag hm n k) h
        rwa [abs_sub_comm] at hh
  · constructor
    · intro k
      simp [realizeLags, hm, hb]
    · intro k
      simp [difference, realizeLags, hm, hs]

/-- The constant extension realizes every lag coordinate, including both
endpoints of the actual accessed window. -/
theorem realizeLags_restrict {m n : ℕ} (hm : m ≤ n+1) (y : Fin m → ℝ) :
    restrictLags (realizeLags n y) n = y := by
  funext i
  have hp : 0 < m := Nat.zero_lt_of_lt i.isLt
  have he : clampedLag hp n (n-i.val) = i := by
    apply Fin.ext
    change min (m-1) (n-(n-i.val)) = i.val
    omega
  simp [restrictLags, realizeLags, hp, he]

/-- Exactly linear objective in the m=min(K,n+1) available samples.
Unaccessed delayed taps are zero, not free variables. -/
def lagObjective {K : ℕ} (h : Fin K → ℝ) (n : ℕ)
    (y : Fin (min K (n+1)) → ℝ) : ℝ :=
  ∑ i, h i * (if hi : i.val ≤ n then y ⟨i.val, by omega⟩ else 0)

theorem lagObjective_continuous {K : ℕ} (h : Fin K → ℝ) (n : ℕ) :
    Continuous (lagObjective h n) := by
  unfold lagObjective
  apply continuous_finsetSum univ
  intro i _
  by_cases hi : i.val ≤ n
  · have hc : Continuous (fun y : Fin (min K (n+1)) → ℝ =>
        h i * y ⟨i.val, by omega⟩) := continuous_const.mul (continuous_apply _)
    simpa [hi] using hc
  · simpa [hi] using (continuous_const :
      Continuous (fun _ : Fin (min K (n+1)) → ℝ => (0 : ℝ)))

theorem lagObjective_neg {K : ℕ} (h : Fin K → ℝ) (n : ℕ)
    (y : Fin (min K (n+1)) → ℝ) :
    lagObjective h n (fun i => -y i) = -lagObjective h n y := by
  unfold lagObjective
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i.val ≤ n <;> simp [hi]

theorem tapOutput_eq_lagObjective {K : ℕ} (h : Fin K → ℝ) (x : ℕ → ℝ) (n : ℕ) :
    tapOutput h x n = lagObjective h n (restrictLags x n) := by
  unfold tapOutput lagObjective
  apply sum_congr rfl
  intro i _
  by_cases hi : i.val ≤ n <;> simp [delay, hi, restrictLags]

theorem lagObjective_realize {K : ℕ} (h : Fin K → ℝ) (n : ℕ)
    (y : Fin (min K (n+1)) → ℝ) :
    tapOutput h (realizeLags n y) n = lagObjective h n y := by
  rw [tapOutput_eq_lagObjective, realizeLags_restrict (min_le_right _ _)]

/-- The finite symmetric LP has a maximizing lag vector. Its positive
objective maximum bounds the absolute objective at every feasible vector. -/
theorem lagLP_attains {K : ℕ} (h : Fin K → ℝ) (n : ℕ) {B S : ℝ}
    (hb : 0 ≤ B) (hs : 0 ≤ S) :
    ∃ y ∈ lagPolytope (min K (n+1)) B S,
      ∀ z ∈ lagPolytope (min K (n+1)) B S, |lagObjective h n z| ≤ lagObjective h n y := by
  have hne : (lagPolytope (min K (n+1)) B S).Nonempty :=
    ⟨_, lagPolytope_zero hb hs⟩
  obtain ⟨y,hy,hmax⟩ := (lagPolytope_compact (min K (n+1)) B S).exists_isMaxOn
    hne (lagObjective_continuous h n).continuousOn
  refine ⟨y,hy,fun z hz => abs_le.mpr ⟨?_, hmax hz⟩⟩
  have hn : lagObjective h n (fun i => -z i) ≤ lagObjective h n y :=
    hmax (lagPolytope_neg hz)
  rw [lagObjective_neg] at hn
  linarith

/-- Exact finite optimization for the original causal operator: no gap
between a feasible real signal envelope and the finite-dimensional LP.
The optimizing vector and a globally amplitude/slew-feasible input both attain. -/
theorem tapOutput_exact_slew_peak {K : ℕ} (h : Fin K → ℝ) (n : ℕ) {B S : ℝ}
    (hb : 0 ≤ B) (hs : 0 ≤ S) :
    ∃ y ∈ lagPolytope (min K (n+1)) B S, ∃ x : ℕ → ℝ,
      (∀ k, |x k| ≤ B) ∧ SlewWithin x S ∧
      tapOutput h x n = lagObjective h n y ∧
      (∀ z ∈ lagPolytope (min K (n+1)) B S,
        |lagObjective h n z| ≤ lagObjective h n y) ∧
      ∀ x' : ℕ → ℝ, (∀ k, |x' k| ≤ B) → SlewWithin x' S →
        |tapOutput h x' n| ≤ tapOutput h x n := by
  obtain ⟨y,hy,hmax⟩ := lagLP_attains h n hb hs
  obtain ⟨ha,hd⟩ := realizeLags_feasible (n := n) hb hs hy
  refine ⟨y,hy,realizeLags n y,ha,hd,lagObjective_realize h n y,hmax,?_⟩
  intro x' hx' hs'
  rw [tapOutput_eq_lagObjective, lagObjective_realize]
  exact hmax _ (restrictLags_feasible (min_le_right _ _) hx' hs')

end WaveLib.FIR
