-- SPDX-License-Identifier: 0BSD
import Mathlib

/-!
# Independent trials with unequal chances

Trial `i` succeeds with its own probability `p i`, independently of the others, and a score `g`
is attached to the set of successes. `meanScore p g` is the expected score. The trials come in
blocks, and the score only sees how many trials of each block succeeded.

`exists_equal_inside`: among all chances with the same sum in every block, the largest expected
score is reached where, inside each block, every chance is `0`, `1`, or one common value. So a
worst case over all unequal chances is a finite maximum once the block averages are known.

For one block this is Theorem 1 of W. Hoeffding, *On the distribution of the number of successes
in independent trials*, Ann. Math. Statist. 27 (1956), 713-721. Several blocks need no new idea,
because the other blocks can be held fixed. The proof here takes, among the maximisers, one with
least sum of squares.

`exists_runMean_of_block` evaluates such a point by plain recursion, one trial at a time.
-/

namespace CancerLib.Trials

open Finset Function

variable {ι κ : Type*} [DecidableEq ι]

/-- Expected score of the independent trials in `T`, where `s` is the set of successes. -/
noncomputable def meanOn (p : ι → ℝ) (T : Finset ι) (g : Finset ι → ℝ) : ℝ :=
  ∑ s ∈ T.powerset, (∏ i ∈ T, if i ∈ s then p i else 1 - p i) * g s

/-- Expected score when all trials are run. -/
noncomputable def meanScore [Fintype ι] (p : ι → ℝ) (g : Finset ι → ℝ) : ℝ :=
  meanOn p univ g

@[simp] theorem meanOn_empty (p : ι → ℝ) (g : Finset ι → ℝ) : meanOn p ∅ g = g ∅ := by
  simp [meanOn]

/-- Condition on one trial. -/
theorem meanOn_insert (p : ι → ℝ) {T : Finset ι} {i : ι} (hi : i ∉ T) (g : Finset ι → ℝ) :
    meanOn p (insert i T) g =
      (1 - p i) * meanOn p T g + p i * meanOn p T fun s ↦ g (insert i s) := by
  rw [meanOn, sum_powerset_insert hi, meanOn, meanOn, mul_sum, mul_sum]
  congr 1 <;> refine sum_congr rfl fun s hs ↦ ?_
  · have his : i ∉ s := fun h ↦ hi (mem_powerset.1 hs h)
    rw [prod_insert hi, ite_eq_right his]
    ring
  · rw [prod_insert hi, ite_eq_left (mem_insert_self i s), mul_assoc]
    congr 2
    refine prod_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
    simp only [mem_insert, hji, false_or]

theorem meanOn_congr {p q : ι → ℝ} {T : Finset ι} {g g' : Finset ι → ℝ}
    (hpq : ∀ i ∈ T, p i = q i) (hg : ∀ s ⊆ T, g s = g' s) : meanOn p T g = meanOn q T g' := by
  refine sum_congr rfl fun s hs ↦ ?_
  rw [hg s (mem_powerset.1 hs)]
  congr 1
  exact prod_congr rfl fun i hi ↦ by rw [hpq i hi]

theorem meanOn_le_meanOn_of_le {p : ι → ℝ} {T : Finset ι} {g g' : Finset ι → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (hg : ∀ s ⊆ T, g s ≤ g' s) : meanOn p T g ≤ meanOn p T g' := by
  refine sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_left (hg s (mem_powerset.1 hs)) ?_
  refine prod_nonneg fun i _ ↦ ?_
  split_ifs
  · exact (hp i).1
  · linarith [(hp i).2]

/-- If successes never lower the score, larger chances never lower its expected value. -/
theorem meanOn_mono {p q : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1) (hq : ∀ i, q i ∈ Set.Icc 0 1)
    (hpq : ∀ i, p i ≤ q i) (T : Finset ι) {g : Finset ι → ℝ} (hg : Monotone g) :
    meanOn p T g ≤ meanOn q T g := by
  induction T using Finset.induction_on generalizing g with
  | empty => simp
  | insert i T hi ih =>
    rw [meanOn_insert p hi, meanOn_insert q hi]
    have h1 := ih hg
    have h2 := ih (g := fun s ↦ g (insert i s)) fun s t h ↦ hg (insert_subset_insert i h)
    have h3 : meanOn q T g ≤ meanOn q T fun s ↦ g (insert i s) :=
      meanOn_le_meanOn_of_le hq fun s _ ↦ hg (subset_insert i s)
    have h4 := (hp i).1
    have h5 := (hq i).2
    have h6 := hpq i
    nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - p i by linarith),
      mul_le_mul_of_nonneg_left h2 h4, mul_nonneg (sub_nonneg.2 h6) (sub_nonneg.2 h3)]

/-- The score does not change when a success moves to another trial of the same block. -/
def BlockSymmetric (b : ι → κ) (g : Finset ι → ℝ) : Prop :=
  ∀ i j, b i = b j → ∀ s, i ∉ s → j ∉ s → g (insert i s) = g (insert j s)

private theorem sum_update_two (F : ℝ → ℝ) (S : Finset ι) (q : ι → ℝ) {i j : ι}
    (hij : i ≠ j) (x y : ℝ) :
    ∑ k ∈ S, F (update (update q i x) j y k) = ∑ k ∈ S, F (q k) +
      (if i ∈ S then F x - F (q i) else 0) + if j ∈ S then F y - F (q j) else 0 := by
  rw [← sum_ite_eq' S i fun _ ↦ F x - F (q i), ← sum_ite_eq' S j fun _ ↦ F y - F (q j),
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  by_cases hj : k = j
  · subst hj
    simp [hij.symm]
  · by_cases hi : k = i
    · subst hi
      simp [hj]
    · simp [hi, hj]

variable [Fintype ι]

/-- As two trials of one block vary, the expected score is a function of the sum and the product
of their chances, affine in each. -/
theorem exists_meanScore_pair {b : ι → κ} {g : Finset ι → ℝ} (hg : BlockSymmetric b g)
    (p : ι → ℝ) {i j : ι} (hij : i ≠ j) (hb : b i = b j) :
    ∃ A B C : ℝ, ∀ q : ι → ℝ, (∀ k, k ≠ i → k ≠ j → q k = p k) →
      meanScore q g = A + B * (q i + q j) + C * (q i * q j) := by
  obtain ⟨R, hR⟩ : ∃ R : Finset ι, R = univ \ {i, j} := ⟨_, rfl⟩
  have hiR : i ∉ R := by simp [hR]
  have hjR : j ∉ R := by simp [hR]
  have huniv : (univ : Finset ι) = insert i (insert j R) := by
    ext k
    by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp [hR, h1, h2]
  have hiR' : i ∉ insert j R := by simp [hij, hiR]
  obtain ⟨a, ha⟩ : ∃ a, a = meanOn p R g := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = meanOn p R fun s ↦ g (insert i s) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = meanOn p R fun s ↦ g (insert i (insert j s)) := ⟨_, rfl⟩
  refine ⟨a, c - a, a - 2 * c + d, fun q hq ↦ ?_⟩
  have hqR : ∀ k ∈ R, q k = p k := fun k hk ↦
    hq k (fun h ↦ hiR (h ▸ hk)) fun h ↦ hjR (h ▸ hk)
  have h1 : meanOn q R g = a := by rw [ha]; exact meanOn_congr hqR fun _ _ ↦ rfl
  have h2 : (meanOn q R fun s ↦ g (insert i s)) = c := by
    rw [hc]; exact meanOn_congr hqR fun _ _ ↦ rfl
  have h3 : (meanOn q R fun s ↦ g (insert j s)) = c := by
    rw [hc]
    exact meanOn_congr hqR fun s hs ↦ (hg i j hb s (fun h ↦ hiR (hs h)) fun h ↦ hjR (hs h)).symm
  have h4 : (meanOn q R fun s ↦ g (insert i (insert j s))) = d := by
    rw [hd]; exact meanOn_congr hqR fun _ _ ↦ rfl
  rw [meanScore, huniv, meanOn_insert q hiR', meanOn_insert q hjR, meanOn_insert q hjR, h1, h2, h3,
    h4]
  ring

theorem continuous_meanScore (g : Finset ι → ℝ) : Continuous fun p : ι → ℝ ↦ meanScore p g := by
  refine continuous_finsetSum _ fun s _ ↦ Continuous.mul ?_ continuous_const
  refine continuous_finsetProd _ fun i _ ↦ ?_
  split_ifs
  · exact continuous_apply i
  · exact continuous_const.sub (continuous_apply i)

/-- All choices of chances with the same sum in every block as `p`. -/
def sameSums [DecidableEq κ] (b : ι → κ) (p : ι → ℝ) : Set (ι → ℝ) :=
  {q | (∀ i, q i ∈ Set.Icc 0 1) ∧ ∀ c, ∑ i with b i = c, q i = ∑ i with b i = c, p i}

omit [DecidableEq ι] in
theorem isCompact_sameSums [DecidableEq κ] (b : ι → κ) (p : ι → ℝ) :
    IsCompact (sameSums b p) := by
  have h1 : IsCompact (Set.univ.pi fun _ : ι ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine h1.of_isClosed_subset ?_ fun q hq i _ ↦ hq.1 i
  refine IsClosed.and ?_ ?_
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (continuous_apply i)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun c ↦ isClosed_eq
      (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const

/-- Changing two chances of one block without changing their sum stays in `sameSums`. -/
theorem update_mem_sameSums [DecidableEq κ] {b : ι → κ} {p q : ι → ℝ} (hq : q ∈ sameSums b p)
    {i j : ι} (hij : i ≠ j) (hb : b i = b j) {x y : ℝ} (hx : x ∈ Set.Icc 0 1)
    (hy : y ∈ Set.Icc 0 1) (hxy : x + y = q i + q j) :
    update (update q i x) j y ∈ sameSums b p := by
  refine ⟨fun k ↦ ?_, fun c ↦ ?_⟩
  · by_cases h1 : k = j
    · subst h1; simpa using hy
    · by_cases h2 : k = i
      · subst h2; simpa [h1] using hx
      · simpa [h1, h2] using hq.1 k
  · rw [← hq.2 c, sum_update_two (fun x ↦ x) _ q hij]
    by_cases hc : b i = c
    · rw [ite_eq_left (by simp [hc]), ite_eq_left (by simp [← hb, hc])]
      linarith
    · rw [ite_eq_right (by simp [hc]), ite_eq_right (by simp [← hb, hc])]
      ring

/-- Two different chances strictly between `0` and `1` in one block can be moved together or apart
so that the expected score rises, or stays while the sum of squares falls. -/
private theorem exists_better [DecidableEq κ] {b : ι → κ} {g : Finset ι → ℝ}
    (hg : BlockSymmetric b g) {p q : ι → ℝ} (hq : q ∈ sameSums b p) {i j : ι} (hb : b i = b j)
    (hi : q i ∈ Set.Ioo 0 1) (hj : q j ∈ Set.Ioo 0 1) (hne : q i ≠ q j) :
    ∃ q' ∈ sameSums b p, meanScore q g < meanScore q' g ∨
      meanScore q g ≤ meanScore q' g ∧ ∑ k, q' k ^ 2 < ∑ k, q k ^ 2 := by
  have hij : i ≠ j := fun h ↦ hne (by rw [h])
  obtain ⟨A, B, C, hABC⟩ := exists_meanScore_pair hg q hij hb
  have hqq := hABC q fun _ _ _ ↦ rfl
  have hmove (x y : ℝ) (hxy : x + y = q i + q j) :
      meanScore (update (update q i x) j y) g = A + B * (q i + q j) + C * (x * y) := by
    rw [hABC _ fun k h1 h2 ↦ by simp [h1, h2]]
    simp only [update_self, update_of_ne hij, hxy]
  have hpos : 0 < (q i - q j) ^ 2 := by
    have h := sub_ne_zero.2 hne
    positivity
  rcases le_or_gt 0 C with hC | hC
  · refine ⟨_, update_mem_sameSums hq hij hb (x := (q i + q j) / 2) (y := (q i + q j) / 2)
      ⟨by linarith [hi.1, hj.1], by linarith [hi.2, hj.2]⟩
      ⟨by linarith [hi.1, hj.1], by linarith [hi.2, hj.2]⟩ (by ring), Or.inr ⟨?_, ?_⟩⟩
    · rw [hmove _ _ (by ring), hqq]
      have h := mul_nonneg hC hpos.le
      have h' : C * ((q i + q j) / 2 * ((q i + q j) / 2)) =
          C * (q i * q j) + C * (q i - q j) ^ 2 / 4 := by ring
      linarith
    · rw [sum_update_two (fun x ↦ x ^ 2) _ q hij, ite_eq_left (mem_univ i),
        ite_eq_left (mem_univ j)]
      have h : ((q i + q j) / 2) ^ 2 + ((q i + q j) / 2) ^ 2 =
          q i ^ 2 + q j ^ 2 - (q i - q j) ^ 2 / 2 := by ring
      linarith
  · obtain ⟨t, ht⟩ : ∃ t, t = min (min (q i) (q j)) (min (1 - q i) (1 - q j)) := ⟨_, rfl⟩
    have ht0 : 0 < t := by
      rw [ht]
      exact lt_min (lt_min hi.1 hj.1) (lt_min (sub_pos.2 hi.2) (sub_pos.2 hj.2))
    have h1 : t ≤ q i := ht ▸ (min_le_left _ _).trans (min_le_left _ _)
    have h2 : t ≤ q j := ht ▸ (min_le_left _ _).trans (min_le_right _ _)
    have h3 : t ≤ 1 - q i := ht ▸ (min_le_right _ _).trans (min_le_left _ _)
    have h4 : t ≤ 1 - q j := ht ▸ (min_le_right _ _).trans (min_le_right _ _)
    have h5 : |t * (q i - q j)| ≤ t := by
      rw [abs_mul, abs_of_pos ht0]
      exact mul_le_of_le_one_right ht0.le
        (abs_le.2 ⟨by linarith [hi.1, hj.2], by linarith [hi.2, hj.1]⟩)
    obtain ⟨h6, h7⟩ := abs_le.1 h5
    refine ⟨_, update_mem_sameSums hq hij hb (x := q i + t * (q i - q j))
      (y := q j - t * (q i - q j)) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by ring),
      Or.inl ?_⟩
    rw [hmove _ _ (by ring), hqq]
    have h8 : C * ((q i + t * (q i - q j)) * (q j - t * (q i - q j))) =
        C * (q i * q j) + -C * (t * (q i - q j) ^ 2 + t ^ 2 * (q i - q j) ^ 2) := by ring
    have h9 : 0 < -C * (t * (q i - q j) ^ 2 + t ^ 2 * (q i - q j) ^ 2) :=
      mul_pos (neg_pos.2 hC) (add_pos (mul_pos ht0 hpos) (mul_pos (pow_pos ht0 2) hpos))
    linarith

/-- **The worst case has one common chance per block.** With the sum of chances in each block
given, no choice of unequal chances gives a larger expected score than some choice where each
block only uses `0`, `1` and one common value. -/
theorem exists_equal_inside [DecidableEq κ] {b : ι → κ} {g : Finset ι → ℝ}
    (hg : BlockSymmetric b g) {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1) :
    ∃ q : ι → ℝ, (∀ i, q i ∈ Set.Icc 0 1) ∧
      (∀ c, ∑ i with b i = c, q i = ∑ i with b i = c, p i) ∧
      meanScore p g ≤ meanScore q g ∧
      ∀ i j, b i = b j → q i ∈ Set.Ioo 0 1 → q j ∈ Set.Ioo 0 1 → q i = q j := by
  have hpK : p ∈ sameSums b p := ⟨hp, fun _ ↦ rfl⟩
  have hF := continuous_meanScore g
  obtain ⟨q₀, hq₀, hmax⟩ := (isCompact_sameSums b p).exists_isMaxOn ⟨p, hpK⟩ hF.continuousOn
  have hsq : Continuous fun q : ι → ℝ ↦ ∑ i, q i ^ 2 :=
    continuous_finsetSum _ fun i _ ↦ (continuous_apply i).pow 2
  obtain ⟨q, ⟨hqK, hq⟩, hmin⟩ := ((isCompact_sameSums b p).inter_right
    (isClosed_le continuous_const hF)).exists_isMinOn ⟨q₀, hq₀, le_refl (meanScore q₀ g)⟩
    hsq.continuousOn
  have hq' : meanScore q₀ g ≤ meanScore q g := hq
  refine ⟨q, hqK.1, hqK.2, le_trans (hmax hpK) hq', fun i j hb hi hj ↦ ?_⟩
  by_contra hne
  obtain ⟨q', hq'K, h | ⟨h1, h2⟩⟩ := exists_better hg hqK hb hi hj hne
  · exact absurd (hmax hq'K) (not_le.2 (hq'.trans_lt h))
  · exact absurd (hmin ⟨hq'K, hq'.trans h1⟩) (not_le.2 h2)

/-! ### Scores of success counts -/

omit [Fintype ι]

/-- How many trials of each block are in `s`. -/
def tally [DecidableEq κ] (b : ι → κ) (s : Finset ι) (c : κ) : ℕ := #{i ∈ s | b i = c}

/-- Expected score of the trials in `T`, when `k` successes were already counted. -/
noncomputable def countMean [DecidableEq κ] (b : ι → κ) (h : (κ → ℕ) → ℝ) (p : ι → ℝ)
    (T : Finset ι) (k : κ → ℕ) : ℝ := meanOn p T fun s ↦ h (k + tally b s)

/-- Expected value of `f` after `m` more trials of chance `x`, starting from `j` successes. -/
def runMean {R : Type*} [Ring R] (x : R) : ℕ → (ℕ → R) → ℕ → R
  | 0, f, j => f j
  | m + 1, f, j => (1 - x) * runMean x m f j + x * runMean x m f (j + 1)

theorem runMean_shift {R : Type*} [Ring R] (x : R) (m : ℕ) (f : ℕ → R) (a j : ℕ) :
    runMean x m (fun i ↦ f (a + i)) j = runMean x m f (a + j) := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih => simp only [runMean, ih, Nat.add_assoc]

section Count

variable [DecidableEq κ] {b : ι → κ} {h : (κ → ℕ) → ℝ} {p : ι → ℝ}

theorem tally_insert {i : ι} {s : Finset ι} (hi : i ∉ s) :
    tally b (insert i s) = Pi.single (b i) 1 + tally b s := by
  ext c
  rw [Pi.add_apply, tally, tally, filter_insert]
  by_cases hc : b i = c
  · subst hc
    rw [ite_eq_left rfl, card_insert_of_notMem (by simp [hi]), Pi.single_eq_same, add_comm]
  · rw [ite_eq_right hc, Pi.single_eq_of_ne (Ne.symm hc), zero_add]

theorem blockSymmetric_tally (b : ι → κ) (h : (κ → ℕ) → ℝ) :
    BlockSymmetric b fun s ↦ h (tally b s) := by
  intro i j hb s hi hj
  simp only [tally_insert hi, tally_insert hj, hb]

@[simp] theorem countMean_empty (k : κ → ℕ) : countMean b h p ∅ k = h k := by
  have : tally b (∅ : Finset ι) = 0 := by ext; simp [tally]
  simp [countMean, this]

theorem countMean_insert {T : Finset ι} {i : ι} (hi : i ∉ T) (k : κ → ℕ) :
    countMean b h p (insert i T) k =
      (1 - p i) * countMean b h p T k + p i * countMean b h p T (k + Pi.single (b i) 1) := by
  rw [countMean, meanOn_insert p hi]
  congr 2
  refine meanOn_congr (fun _ _ ↦ rfl) fun s hs ↦ ?_
  rw [tally_insert fun h ↦ hi (hs h), add_assoc]

/-- Trials with one common chance are run one at a time. -/
theorem countMean_union {c : κ} {x : ℝ} {E T : Finset ι} (hE : ∀ i ∈ E, b i = c ∧ p i = x)
    (hd : Disjoint E T) (k : κ → ℕ) :
    countMean b h p (E ∪ T) k =
      runMean x #E (fun j ↦ countMean b h p T (k + Pi.single c j)) 0 := by
  induction E using Finset.induction_on generalizing k with
  | empty => simp [runMean]
  | insert i E hi ih =>
    obtain ⟨hiT, hET⟩ := disjoint_insert_left.1 hd
    have hE' : ∀ j ∈ E, b j = c ∧ p j = x := fun j hj ↦ hE j (mem_insert_of_mem hj)
    obtain ⟨hbi, hpi⟩ := hE i (mem_insert_self i E)
    have h1 : runMean x #E (fun j ↦ countMean b h p T (k + Pi.single c 1 + Pi.single c j)) 0 =
        runMean x #E (fun j ↦ countMean b h p T (k + Pi.single c j)) (0 + 1) := by
      have h2 := runMean_shift x #E (fun j ↦ countMean b h p T (k + Pi.single c j)) 1 0
      rw [show (0 : ℕ) + 1 = 1 + 0 from rfl, ← h2]
      refine congrArg (fun F ↦ runMean x #E F 0) (funext fun j ↦ ?_)
      rw [add_assoc, ← Pi.single_add]
    rw [insert_union, countMean_insert (by simp [hi, hiT]), ih hE' hET, ih hE' hET, hbi, hpi,
      card_insert_of_notMem hi, runMean, h1]

theorem runMean_zero (m : ℕ) (f : ℕ → ℝ) (j : ℕ) : runMean 0 m f j = f j := by
  induction m with
  | zero => rfl
  | succ m ih => simp [runMean, ih]

theorem runMean_one (m : ℕ) (f : ℕ → ℝ) (j : ℕ) : runMean 1 m f j = f (m + j) := by
  induction m generalizing j with
  | zero => simp [runMean]
  | succ m ih => simp [runMean, ih, add_comm, add_left_comm]

/-- A block that only uses `0`, `1` and one common value is `o` sure successes and `m` trials of
that value. -/
theorem exists_runMean_of_block {c : κ} {B T : Finset ι} (hB : ∀ i ∈ B, b i = c)
    (hd : Disjoint B T) (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (heq : ∀ i ∈ B, ∀ j ∈ B, p i ∈ Set.Ioo 0 1 → p j ∈ Set.Ioo 0 1 → p i = p j) :
    ∃ o m : ℕ, ∃ x ∈ Set.Icc (0 : ℝ) 1, o + m ≤ #B ∧ o + m * x = ∑ i ∈ B, p i ∧
      ∀ k, countMean b h p (B ∪ T) k =
        runMean x m (fun j ↦ countMean b h p T (k + Pi.single c (o + j))) 0 := by
  obtain ⟨x, hx, hE⟩ : ∃ x ∈ Set.Icc (0 : ℝ) 1, ∀ i ∈ B, p i ≠ 0 → p i ≠ 1 → p i = x := by
    by_cases hex : ∃ i ∈ B, p i ≠ 0 ∧ p i ≠ 1
    · obtain ⟨i, hi, h0, h1⟩ := hex
      refine ⟨p i, hp i, fun j hj hj0 hj1 ↦ heq j hj i hi ?_ ?_⟩
      · exact ⟨lt_of_le_of_ne (hp j).1 hj0.symm, lt_of_le_of_ne (hp j).2 hj1⟩
      · exact ⟨lt_of_le_of_ne (hp i).1 h0.symm, lt_of_le_of_ne (hp i).2 h1⟩
    · push Not at hex
      exact ⟨0, by simp, fun i hi h0 h1 ↦ absurd (hex i hi h0) h1⟩
  let O := {i ∈ B | p i = 1}
  let Z := {i ∈ B | p i = 0}
  let E := {i ∈ B | p i ≠ 0 ∧ p i ≠ 1}
  have hOZ : Disjoint O Z := disjoint_filter.2 fun i _ h1 h0 ↦ by simp [h1] at h0
  have hOE : Disjoint O E := disjoint_filter.2 fun i _ h1 h2 ↦ h2.2 h1
  have hZE : Disjoint Z E := disjoint_filter.2 fun i _ h1 h2 ↦ h2.1 h1
  have hBU : B = O ∪ (Z ∪ E) := by
    ext i
    simp only [O, Z, E, mem_union, mem_filter]
    tauto
  have hOT : Disjoint O T := disjoint_of_subset_left (filter_subset _ _) hd
  have hZT : Disjoint Z T := disjoint_of_subset_left (filter_subset _ _) hd
  have hET : Disjoint E T := disjoint_of_subset_left (filter_subset _ _) hd
  have hO1 : ∀ i ∈ O, b i = c ∧ p i = 1 := fun i hi ↦
    ⟨hB i (mem_filter.1 hi).1, (mem_filter.1 hi).2⟩
  have hZ0 : ∀ i ∈ Z, b i = c ∧ p i = 0 := fun i hi ↦
    ⟨hB i (mem_filter.1 hi).1, (mem_filter.1 hi).2⟩
  have hEx : ∀ i ∈ E, b i = c ∧ p i = x := fun i hi ↦
    ⟨hB i (mem_filter.1 hi).1,
      hE i (mem_filter.1 hi).1 (mem_filter.1 hi).2.1 (mem_filter.1 hi).2.2⟩
  refine ⟨#O, #E, x, hx, ?_, ?_, fun k ↦ ?_⟩
  · rw [← card_union_of_disjoint hOE]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  · rw [hBU, sum_union (disjoint_union_right.2 ⟨hOZ, hOE⟩), sum_union hZE,
      sum_congr rfl fun i hi ↦ (hO1 i hi).2, sum_congr rfl fun i hi ↦ (hZ0 i hi).2,
      sum_congr rfl fun i hi ↦ (hEx i hi).2]
    simp
  · rw [hBU, union_assoc, union_assoc,
      countMean_union hO1 (disjoint_union_right.2 ⟨hOZ, disjoint_union_right.2 ⟨hOE, hOT⟩⟩),
      runMean_one, countMean_union hZ0 (disjoint_union_right.2 ⟨hZE, hZT⟩), runMean_zero,
      countMean_union hEx hET]
    congr 1
    ext j
    rw [add_zero, Pi.single_zero, add_zero, add_assoc, ← Pi.single_add]

end Count

end CancerLib.Trials
