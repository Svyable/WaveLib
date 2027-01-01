-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.Seed.Waveforms
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three samples can match the full trace under affine drift

A known template is scaled by an unknown nonnegative gain. The sensor adds an arbitrary
affine baseline and a separate error of magnitude at most ε at each sample. Normalize time
so the two reference samples have coordinates zero and one. Suppose the template lies
below their chord, with a maximum gap M > 0 attained between the reference times.
Then the exact uniform gain radius is 2ε/M. Reflection covers templates above the chord.

The reference pair and this maximizing sample suffice. With positive error allowance,
two distinct gains with suitable baselines fit the same entire observation vector. This
prevents extra reads of that vector from improving the guarantee. With zero error the
gain is recovered exactly. An affine template gives no finite guarantee even for zero
error. No probabilistic independence is assumed.
-/

@[expose] public noncomputable section
namespace WaveLib.Metrics.Drift

variable {N : ℕ}

/-- Departure below the chord joining the reference samples. -/
def gap (t x : Fin N → ℝ) (l r i : Fin N) : ℝ :=
  (1 - t i) * x l + t i * x r - x i

/-- The two baseline values are unrestricted. The gain is nonnegative. -/
def Fits (t x y : Fin N → ℝ) (ε g : ℝ) : Prop :=
  0 ≤ g ∧ ∃ a b : ℝ, ∀ i, |y i - (g * x i + (1 - t i) * a + t i * b)| ≤ ε

/-- A uniform guarantee over all gains, baselines and allowed error vectors. -/
def Guarantees (t x : Fin N → ℝ) (ε R : ℝ) (decode : (Fin N → ℝ) → ℝ) : Prop :=
  ∀ y g, Fits t x y ε g → |decode y - g| ≤ R

/-- Three reads cancel both the offset and the slope. -/
def recover (t x : Fin N → ℝ) (l r m : Fin N) (y : Fin N → ℝ) : ℝ :=
  gap t y l r m / gap t x l r m

variable {t x : Fin N → ℝ} {l r m : Fin N} {ε R : ℝ}

/-- The error of the chord estimate is controlled by just the three selected reads. -/
theorem recover_guarantees (hl : t l = 0) (hr : t r = 1)
    (hm : 0 ≤ t m ∧ t m ≤ 1) (hg : 0 < gap t x l r m) :
    Guarantees t x ε (2 * ε / gap t x l r m) (recover t x l r m) := by
  rintro y g ⟨_, a, b, h⟩
  have h₀ := abs_le.mp (h l)
  have h₁ := abs_le.mp (h r)
  have h₂ := abs_le.mp (h m)
  rw [hl] at h₀
  rw [hr] at h₁
  have ht := sub_nonneg.mpr hm.2
  unfold recover
  rw [show gap t y l r m / gap t x l r m - g =
      (gap t y l r m - g * gap t x l r m) / gap t x l r m by
        rw [sub_div, mul_div_cancel_right₀ _ hg.ne'], abs_div, abs_of_pos hg,
    div_le_div_iff_of_pos_right hg, abs_le]
  unfold gap
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₀.1 ht, mul_le_mul_of_nonneg_left h₁.1 hm.1,
      h₂.2]
  · linarith only [mul_le_mul_of_nonneg_left h₀.2 ht, mul_le_mul_of_nonneg_left h₁.2 hm.1,
      h₂.1]

/-- A common trace for gains zero and `2 * d` gives a lower bound for every decoder.
No assumption on the number of samples or the decoder's form is needed. -/
theorem radius_lower {d : ℝ} (hd : 0 ≤ d)
    (hb : ∀ i, 0 ≤ d * gap t x l r i ∧ d * gap t x l r i ≤ 2 * ε)
    {decode : (Fin N → ℝ) → ℝ} (h : Guarantees t x ε R decode) : d ≤ R := by
  let y := fun i ↦ ε - d * gap t x l r i
  have hzero : Fits t x y ε 0 := by
    refine ⟨le_rfl, 0, 0, fun i ↦ abs_le.mpr ?_⟩
    dsimp only [y]
    constructor <;> linarith only [(hb i).1, (hb i).2]
  have hdouble : Fits t x y ε (2 * d) := by
    refine ⟨by linarith, 2 * ε - 2 * d * x l, 2 * ε - 2 * d * x r, fun i ↦ abs_le.mpr ?_⟩
    have hi := hb i
    dsimp only [y, gap] at hi ⊢
    constructor <;> linarith only [hi.1, hi.2]
  linarith only [(abs_le.mp (h y 0 hzero)).2, (abs_le.mp (h y (2 * d) hdouble)).1]

/-- The largest chord gap determines the exact minimax radius, attained by three reads. -/
theorem attainable_iff (he : 0 ≤ ε) (hl : t l = 0) (hr : t r = 1)
    (hm : 0 ≤ t m ∧ t m ≤ 1) (hg : 0 < gap t x l r m)
    (hmax : ∀ i, 0 ≤ gap t x l r i ∧ gap t x l r i ≤ gap t x l r m) :
    (∃ decode, Guarantees t x ε R decode) ↔ 2 * ε / gap t x l r m ≤ R := by
  constructor
  · rintro ⟨decode, h⟩
    have hd := div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) he) hg.le
    apply radius_lower (l := l) (r := r) hd _ h
    intro i
    refine ⟨mul_nonneg hd (hmax i).1, ?_⟩
    exact (mul_le_mul_of_nonneg_left (hmax i).2 hd).trans_eq (div_mul_cancel₀ _ hg.ne')
  · intro h
    exact ⟨recover t x l r m, fun y g hy ↦ (recover_guarantees hl hr hm hg y g hy).trans h⟩

private theorem reflect_rule {decode : (Fin N → ℝ) → ℝ} (h : Guarantees t x ε R decode) :
    Guarantees t (fun i ↦ -x i) ε R (fun y ↦ decode (fun i ↦ -y i)) := by
  rintro y g ⟨hg, a, b, hab⟩
  apply h
  refine ⟨hg, -a, -b, fun i ↦ ?_⟩
  rw [show -y i - (g * x i + (1 - t i) * -a + t i * -b) =
      -(y i - (g * -x i + (1 - t i) * a + t i * b)) by ring, abs_neg]
  exact hab i

/-- Reversing the template sign preserves the set of achievable radii. Apply
`attainable_iff` to the reflected template when all samples are above the chord. -/
theorem reflection_iff :
    (∃ decode, Guarantees t x ε R decode) ↔
      ∃ decode, Guarantees t (fun i ↦ -x i) ε R decode := by
  constructor
  · rintro ⟨_, h⟩
    exact ⟨_, reflect_rule h⟩
  · rintro ⟨decode, h⟩
    refine ⟨fun y ↦ decode (fun i ↦ -y i), ?_⟩
    simpa only [neg_neg] using reflect_rule h

/-- A template lying on its chord can be absorbed into the unknown baseline. -/
theorem affine_impossible (he : 0 ≤ ε) (hz : ∀ i, gap t x l r i = 0) :
    ¬ ∃ decode, Guarantees t x ε R decode := by
  rintro ⟨decode, h⟩
  have hd : 0 ≤ |R| + 1 := by linarith [abs_nonneg R]
  have hb : ∀ i, 0 ≤ (|R| + 1) * gap t x l r i ∧ (|R| + 1) * gap t x l r i ≤ 2 * ε := by
    intro i
    rw [hz, mul_zero]
    exact ⟨le_rfl, by linarith⟩
  linarith [radius_lower hd hb h, le_abs_self R]

/-- At three consecutive times a geometric template with known ratio `q` has radius
`4ε / (1-q)²`. A ratio of one half therefore amplifies the error bound by sixteen. -/
theorem exponential_iff {q : ℝ} (hq : q < 1) (he : 0 ≤ ε) :
    (∃ decode, Guarantees (fun i : Fin 3 ↦ (i.val : ℝ) / 2)
      (fun i ↦ WaveLib.Waveforms.exponentialDecay 1 q i.val) ε R decode) ↔
      4 * ε / (1 - q) ^ 2 ≤ R := by
  let u := fun i : Fin 3 ↦ (i.val : ℝ) / 2
  let z := fun i : Fin 3 ↦ WaveLib.Waveforms.exponentialDecay 1 q i.val
  have hm : gap u z 0 2 1 = (1 - q) ^ 2 / 2 := by
    norm_num [gap, u, z, WaveLib.Waveforms.exponentialDecay] <;> ring
  have hp : 0 < gap u z 0 2 1 := by
    rw [hm]
    exact div_pos (pow_pos (sub_pos.mpr hq) _) (by norm_num)
  have hmax : ∀ i, 0 ≤ gap u z 0 2 i ∧ gap u z 0 2 i ≤ gap u z 0 2 1 := by
    intro i
    have hl : gap u z 0 2 0 = 0 := by norm_num [gap, u]
    have hr : gap u z 0 2 2 = 0 := by norm_num [gap, u]
    fin_cases i
    · exact ⟨hl.ge, hl.le.trans hp.le⟩
    · exact ⟨hp.le, le_rfl⟩
    · exact ⟨hr.ge, hr.le.trans hp.le⟩
  rw [attainable_iff he (by norm_num [u]) (by norm_num [u]) (by norm_num [u]) hp hmax, hm]
  rw [div_div_eq_mul_div, show 2 * ε * 2 = 4 * ε by ring]

end WaveLib.Metrics.Drift
