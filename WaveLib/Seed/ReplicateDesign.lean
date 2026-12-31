-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.Seed.AffineRecovery
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite replicate budgets for affine recovery

With a bounded setting interval and an unknown intercept, the optimal
centered energy for N readings is obtained by splitting the readings
as evenly as possible between the two endpoints. Replicates are allowed.
The exact integer correction distinguishes even and odd sample budgets.
The underlying endpoint/variance argument is classical.

For fixed-time ideal CPMG log-readings the affine setting can be
C/n² (echo count n positive). If both extremes are realizable, an equal
total squared log-error budget gives the native sharp gain-radius bound.
This is deterministic energy-bounded corruption, not an independent noise
sampling assumption or a bound on raw amplitude errors.
-/

@[expose] public section
noncomputable section
namespace WaveLib.Metrics.Affine

variable {N : ℕ}

private def score (y : Fin N → ℝ) : ℝ :=
  (N : ℝ) * sampleEnergy y - (∑ i, y i) ^ 2

private theorem score_eq (y : Fin N → ℝ) : score y = (N : ℝ) * centeredEnergy y := by
  unfold score
  rw [centeredEnergy_decomp, sum_eq_mul_signedMean]
  ring

/-- Changing a single coordinate to one of the endpoints cannot lower
both candidate energies. -/
private theorem round_one (hn : 0 < N) {lo hi : ℝ} (y : Fin N → ℝ)
    (i : Fin N) (hl : lo ≤ y i) (hh : y i ≤ hi) :
    ∃ t, (t = lo ∨ t = hi) ∧ score y ≤ score (Function.update y i t) := by
  let s := Finset.univ.erase i
  let a := ∑ j ∈ s, y j
  let b := ∑ j ∈ s, (y j) ^ 2
  let F (t : ℝ) := (N : ℝ) * (b + t ^ 2) - (a + t) ^ 2
  have hsum (t : ℝ) : (∑ j, Function.update y i t j) = a + t := by
    have hs : (∑ j ∈ s, Function.update y i t j) = a := by
      apply Finset.sum_congr rfl
      intro j hj
      exact Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    change (∑ j ∈ s, Function.update y i t j) + Function.update y i t i = a + t
    rw [hs,Function.update_self]
  have hsq (t : ℝ) : sampleEnergy (Function.update y i t) = b + t ^ 2 := by
    have hs : (∑ j ∈ s, (Function.update y i t j)^2) = b := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    unfold sampleEnergy
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    change (∑ j ∈ s, (Function.update y i t j)^2) + (Function.update y i t i)^2 = b + t^2
    rw [hs,Function.update_self]
  have he (t : ℝ) : score (Function.update y i t) = F t := by
    unfold score F
    rw [hsum, hsq]
  have hc : Function.update y i (y i) = y := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · rw [Function.update_of_ne h]
  have hy : score y = F (y i) := (congrArg score hc.symm).trans (he _)
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from hn)
  rcases (hl.trans hh).eq_or_lt with e | e
  · have h : y i = lo := le_antisymm (hh.trans e.ge) hl
    exact ⟨lo, Or.inl rfl, by rw [he,hy,h]⟩
  have hgap :
      (hi - lo) * F (y i) ≤ (hi - y i) * F lo + (y i - lo) * F hi := by
    have hid : (hi - y i) * F lo + (y i - lo) * F hi - (hi - lo) * F (y i) =
        ((N : ℝ) - 1) * (hi - lo) * (y i - lo) * (hi - y i) := by
      unfold F
      ring
    have hp : 0 ≤ ((N : ℝ) - 1) * (hi - lo) * (y i - lo) * (hi - y i) :=
      mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hN)
        (sub_nonneg.mpr e.le)) (sub_nonneg.mpr hl)) (sub_nonneg.mpr hh)
    linarith only [hid,hp]
  by_cases h : F lo ≤ F hi
  · refine ⟨hi, Or.inr rfl, ?_⟩
    rw [he,hy]
    apply (mul_le_mul_iff_left₀ (sub_pos.mpr e)).mp
    calc
      _ ≤ (hi - y i) * F lo + (y i - lo) * F hi := hgap
      _ ≤ (hi - y i) * F hi + (y i - lo) * F hi :=
        add_le_add_right (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hh)) _
      _ = _ := by ring
  · refine ⟨lo, Or.inl rfl, ?_⟩
    rw [he,hy,← mul_le_mul_iff_right₀ (sub_pos.mpr e)]
    calc
      _ ≤ (hi - y i) * F lo + (y i - lo) * F hi := by
        simpa only [mul_comm (F (y i))] using hgap
      _ ≤ (hi - y i) * F lo + (y i - lo) * F lo :=
        add_le_add_left (mul_le_mul_of_nonneg_left (le_of_not_ge h) (sub_nonneg.mpr hl)) _
      _ = _ := by ring

/-- The finite coordinate rounding argument preserves the interval and
does not decrease the native centered energy. -/
theorem exists_endpoint_rounding (hn : 0 < N) {lo hi : ℝ}
    (y : Fin N → ℝ) (h : ∀ i, lo ≤ y i ∧ y i ≤ hi) :
    ∃ z : Fin N → ℝ, (∀ i, z i = lo ∨ z i = hi) ∧ centeredEnergy y ≤ centeredEnergy z := by
  classical
  have hbox (s : Finset (Fin N)) :
      ∃ z : Fin N → ℝ, (∀ i, lo ≤ z i ∧ z i ≤ hi) ∧
        (∀ i ∈ s, z i = lo ∨ z i = hi) ∧ score y ≤ score z := by
    induction s using Finset.induction_on with
    | empty => exact ⟨y,h,by simp,le_rfl⟩
    | @insert i s hi ih =>
      obtain ⟨z,hz,hend,hscore⟩ := ih
      obtain ⟨t,ht,hstep⟩ := round_one hn z i (hz i).1 (hz i).2
      have hb : lo ≤ hi := (hz i).1.trans (hz i).2
      refine ⟨Function.update z i t, ?_, ?_, hscore.trans hstep⟩
      · intro j
        by_cases e : j = i
        · subst j
          rw [Function.update_self]
          rcases ht with rfl | rfl
          · exact ⟨le_rfl,hb⟩
          · exact ⟨hb,le_rfl⟩
        · rw [Function.update_of_ne e]
          exact hz j
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · simpa only [Function.update_self] using ht
        · have hji : j ≠ i := fun e => hi (e ▸ hjs)
          rw [Function.update_of_ne hji]
          exact hend j hjs
  obtain ⟨z,_,hz,hs⟩ := hbox Finset.univ
  rw [score_eq,score_eq] at hs
  exact ⟨z,fun i => hz i (Finset.mem_univ _),
    (mul_le_mul_iff_left₀ (show (0 : ℝ) < N by exact_mod_cast hn)).mp hs⟩

private theorem endpoint_sum (s : Finset (Fin N)) (a b : ℝ) :
    (∑ i, if i ∈ s then a else b) = (s.card : ℝ) * a + ((N : ℝ) - s.card) * b := by
  have hs : s.card ≤ N := by simpa using Finset.card_le_univ s
  rw [← Finset.sum_add_sum_compl s (fun i => if i ∈ s then a else b)]
  have h1 : (∑ i ∈ s, if i ∈ s then a else b) = (s.card : ℝ) * a := by
    rw [show (∑ i ∈ s, if i ∈ s then a else b) = ∑ _ ∈ s, a from
      Finset.sum_congr rfl fun i hi => if_pos hi]
    simp [nsmul_eq_mul]
  have h2 : (∑ i ∈ sᶜ, if i ∈ s then a else b) = ((N : ℝ) - s.card) * b := by
    rw [show (∑ i ∈ sᶜ, if i ∈ s then a else b) = ∑ _ ∈ sᶜ, b from
      Finset.sum_congr rfl fun i hi => if_neg (Finset.mem_compl.mp hi)]
    simp [nsmul_eq_mul,Finset.card_compl,Nat.cast_sub hs]
  rw [h1,h2]

/-- Exact centered energy for any endpoint multiplicity. -/
theorem endpoint_energy (hn : 0 < N) (s : Finset (Fin N)) (lo hi : ℝ) :
    centeredEnergy (fun i => if i ∈ s then lo else hi) =
      (hi - lo)^2 * ((s.card : ℝ) * ((N : ℝ) - s.card)) / N := by
  let y : Fin N → ℝ := fun i => if i ∈ s then lo else hi
  have he : sampleEnergy y = (s.card : ℝ) * lo^2 + ((N : ℝ) - s.card) * hi^2 := by
    unfold sampleEnergy y
    rw [show (∑ i : Fin N, (if i ∈ s then lo else hi)^2) =
        ∑ i : Fin N, if i ∈ s then lo^2 else hi^2 from
      Finset.sum_congr rfl fun i _ => by by_cases h : i ∈ s <;> simp [h]]
    exact endpoint_sum s (lo^2) (hi^2)
  have hs : (∑ i, y i) = (s.card : ℝ) * lo + ((N : ℝ) - s.card) * hi :=
    endpoint_sum s lo hi
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  change centeredEnergy y = _
  apply (eq_div_iff hN).mpr
  rw [mul_comm (centeredEnergy y), ← score_eq]
  unfold score
  rw [he,hs]
  ring

/-- For integer multiplicities the product is maximized by splitting the
sample budget as evenly as possible. -/
theorem multiplicity_bound {k N : ℕ} (hk : k ≤ N) :
    (k : ℝ) * ((N : ℝ) - k) ≤
      (N / 2 : ℕ) * ((N : ℝ) - (N / 2 : ℕ)) := by
  let h := N / 2
  have hn : 2 * h ≤ N := by omega
  have hn' : N ≤ 2 * h + 1 := by omega
  change (k : ℝ) * ((N : ℝ) - k) ≤ (h : ℝ) * ((N : ℝ) - h)
  by_cases e : k ≤ h
  · have h1 : (k : ℝ) ≤ h := by exact_mod_cast e
    have h2 : (h : ℝ) + k ≤ N := by exact_mod_cast (show h + k ≤ N by omega)
    nlinarith only [mul_nonneg (sub_nonneg.mpr h1)
      (show 0 ≤ (N : ℝ) - h - k by linarith)]
  · have h1 : (h : ℝ) ≤ k := by exact_mod_cast (show h ≤ k by omega)
    have h2 : (N : ℝ) ≤ h + k := by exact_mod_cast (show N ≤ h + k by omega)
    nlinarith only [mul_nonneg (sub_nonneg.mpr h1)
      (show 0 ≤ (h : ℝ) + k - N by linarith)]

/-- The balanced product is exactly the integer floor of N²/4. -/
theorem balanced_product (N : ℕ) :
    N^2 / 4 = (N / 2) * (N - N / 2) := by
  let h := N / 2
  have ht : N = 2 * h ∨ N = 2 * h + 1 := by omega
  rcases ht with e | e
  · have hs : N - h = h := by omega
    change N^2 / 4 = h * (N - h)
    rw [hs,e]
    have he : (2*h)^2 = 4*(h*h) := by ring
    rw [he]
    omega
  · have hs : N - h = h + 1 := by omega
    change N^2 / 4 = h * (N - h)
    rw [hs,e]
    have he : (2*h+1)^2 = 4*(h*(h+1))+1 := by ring
    rw [he]
    omega

/-- Sharp integer-replicate energy ceiling, improving the continuous
balanced-design relaxation when N is odd. -/
theorem replicate_ceiling (hn : 0 < N) {lo hi : ℝ} (y : Fin N → ℝ)
    (h : ∀ i, lo ≤ y i ∧ y i ≤ hi) :
    centeredEnergy y ≤ (hi-lo)^2 * (↑(N^2 / 4) : ℝ) / N := by
  classical
  obtain ⟨z,hz,he⟩ := exists_endpoint_rounding hn y h
  let s := Finset.univ.filter (fun i => z i = lo)
  have hrep : z = fun i => if i ∈ s then lo else hi := by
    funext i
    rcases hz i with h | h
    · simp [s,h]
    · by_cases e : z i = lo
      · simp [s,e]
      · simp [s,e,h]
  apply he.trans
  rw [hrep,endpoint_energy hn,balanced_product]
  have hs : s.card ≤ N := by simpa using Finset.card_le_univ s
  have hhalf : N/2 ≤ N := by omega
  rw [Nat.cast_mul,Nat.cast_sub hhalf]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (multiplicity_bound hs) (sq_nonneg _)) (Nat.cast_nonneg _)

/-- A set of exactly floor(N/2) low endpoints attains the ceiling. -/
theorem balanced_endpoint_attainment (hn : 0 < N) (lo hi : ℝ) :
    ∃ s : Finset (Fin N), s.card = N/2 ∧
      centeredEnergy (fun i => if i ∈ s then lo else hi) =
        (hi-lo)^2 * (↑(N^2 / 4) : ℝ) / N := by
  classical
  have hk : N/2 ≤ N := by omega
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin N))) (n := N/2) (by simpa using hk)
  refine ⟨s,hs,?_⟩
  rw [endpoint_energy hn,hs,balanced_product,Nat.cast_mul,Nat.cast_sub hk]

/-- Attainment at balanced endpoints, including the single-reading and
zero-width cases. -/
theorem replicate_attainment (hn : 0 < N) {lo hi : ℝ} (h : lo ≤ hi) :
    ∃ y : Fin N → ℝ, (∀ i, lo ≤ y i ∧ y i ≤ hi) ∧
      centeredEnergy y = (hi-lo)^2 * (↑(N^2 / 4) : ℝ) / N := by
  obtain ⟨s,_,hs⟩ := balanced_endpoint_attainment hn lo hi
  refine ⟨fun i => if i ∈ s then lo else hi, ?_, hs⟩
  intro i
  by_cases e : i ∈ s <;> simp [e,h]

/-- The symmetric odd-budget ceiling differs from N B² by B²/N exactly. -/
theorem odd_budget_value (m : ℕ) (B : ℝ) :
    (B - (-B))^2 * (↑((2*m+1)^2 / 4 : ℕ) : ℝ) / (↑(2*m+1) : ℝ) =
      ((↑(2*m+1) : ℝ) - 1 / (↑(2*m+1) : ℝ)) * B^2 := by
  have hh : (2*m+1)/2 = m := by omega
  have hs : 2*m+1-m = m+1 := by omega
  rw [balanced_product,hh,hs]
  push_cast
  have h : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  field_simp [h] <;> ring

/-- Odd sample budgets cannot saturate the old continuous energy ceiling. -/
theorem odd_replicate_ceiling (m : ℕ) {B : ℝ} (y : Fin (2*m+1) → ℝ)
    (h : ∀ i, -B ≤ y i ∧ y i ≤ B) :
    centeredEnergy y ≤ ((↑(2*m+1) : ℝ) - 1 / (↑(2*m+1) : ℝ)) * B^2 := by
  rw [← odd_budget_value]
  exact replicate_ceiling (by omega) y h

/-- The best guaranteed slope radius among all bounded replicate designs.
This is an exact minimax result for the existing bounded total-energy model. -/
theorem replicate_minimax_iff (hn : 0 < N) {lo hi E r : ℝ} (h : lo ≤ hi) (hE : 0 ≤ E) :
    (∃ y : Fin N → ℝ, (∀ i, lo ≤ y i ∧ y i ≤ hi) ∧
      ∃ f : (Fin N → ℝ) → ℝ, ∀ (g b : ℝ) (e : Fin N → ℝ), sampleEnergy e ≤ E →
        |f (observe y g b e) - g| ≤ r) ↔
      0 < (hi-lo)^2 * (↑(N^2 / 4) : ℝ) / N ∧
        Real.sqrt (E / ((hi-lo)^2 * (↑(N^2 / 4) : ℝ) / N)) ≤ r := by
  constructor
  · rintro ⟨y,hy,hf⟩
    obtain ⟨hp,hr⟩ := (energy_minimax_iff y E r hE).mp hf
    have hc := replicate_ceiling hn y hy
    exact ⟨hp.trans_le hc,
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hE hp hc)).trans hr⟩
  · rintro ⟨hp,hr⟩
    obtain ⟨y,hy,he⟩ := replicate_attainment hn h
    exact ⟨y,hy,(energy_minimax_iff y E r hE).mpr (by rw [he]; exact ⟨hp,hr⟩)⟩

/-- One reading cannot identify a slope, even if the error energy is zero. -/
theorem one_replicate_impossible {lo hi E r : ℝ} (h : lo ≤ hi) (hE : 0 ≤ E) :
    ¬ ∃ y : Fin 1 → ℝ, (∀ i, lo ≤ y i ∧ y i ≤ hi) ∧
      ∃ f : (Fin 1 → ℝ) → ℝ, ∀ (g b : ℝ) (e : Fin 1 → ℝ), sampleEnergy e ≤ E →
        |f (observe y g b e) - g| ≤ r := by
  intro he
  have hp := ((replicate_minimax_iff (N := 1) (by decide) h hE).mp he).1
  norm_num at hp

/-- Three unit-magnitude centered settings achieve 8/3, not 3. -/
theorem three_replicates (y : Fin 3 → ℝ) (h : ∀ i, -1 ≤ y i ∧ y i ≤ 1) :
    centeredEnergy y ≤ 8/3 := by
  have ht := replicate_ceiling (N := 3) (by decide) y h
  norm_num at ht ⊢
  exact ht

theorem three_replicates_attain :
    centeredEnergy (fun i : Fin 3 => if i = 0 then -1 else 1) = 8/3 := by
  norm_num [centeredEnergy,signedMean,Fin.sum_univ_three]

end WaveLib.Metrics.Affine
