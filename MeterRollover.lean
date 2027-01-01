-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Foundations.Units
public import WaveLib.Sampling.SlipRate

/-!
# Energy from a meter register that rolls over

A meter adds up energy in a register that starts again at zero after `P` kWh. It is read every `h`
hours, each reading is off by at most `ε` kWh, and the average power between two readings lies
between `A` and `B` kW (`A < 0` allows export). The quantity wanted is the energy since the first
reading.

* `exists_bounded_energyError_iff`: some method of any kind follows the energy with bounded error for
  ever if and only if `(B - A) * h + 4 * ε < P`. Only the spread of the power counts.
* `isLeast_energyError`: below that limit the best worst-case error at reading `n` is exactly
  `min (2 * ε) (n * ((B - A) * h / 2))`.
* `energyError_mem_Icc`: for `4 * ε < P` the energy that is unavoidably lost grows at an exact rate,
  given by a closed formula, up to half a register at every reading.

Subtracting the energy of the middle power `(A + B) / 2` turns the record into a wrapped signal that
moves both ways by at most `(B - A) * h / 2`, so WaveLib's results on wrapped readings apply. Nothing
here is a statement about a particular meter, a standard or random noise.
-/

@[expose] public noncomputable section

open EnergyLib.Foundations.Units WaveLib.Sampling

namespace EnergyLib.MeterRollover

variable {P A B h ε C : ℝ} {n q : ℕ} {D : (ℕ → AddCircle P) → ℝ}

/-- From the record `y` of a register of size `P`, `D` gives the energy between readings `0` and `n`
with error at most `C`, for every course of the power between `A` and `B`, readings `h` hours apart
and reading error at most `ε`. -/
def TracksEnergyWithin (P A B h ε : ℝ) (n : ℕ) (D : (ℕ → AddCircle P) → ℝ) (C : ℝ) : Prop :=
  ∀ (p x : ℕ → ℝ) (y : ℕ → AddCircle P), (∀ k, p k ∈ Set.Icc A B) →
    (∀ k, x (k + 1) = x k + energyFromPower (p k) h) → ReadsWithin P x y ε →
      |D y - (x n - x 0)| ≤ C

/-- Energy used in `k` intervals at the middle power. -/
def middleEnergy (A B h : ℝ) (k : ℕ) : ℝ :=
  k * energyFromPower ((A + B) / 2) h

/-- How far the energy of one interval can be from that of the middle power. -/
def halfSpread (A B h : ℝ) : ℝ :=
  energyFromPower ((B - A) / 2) h

theorem two_mul_halfSpread (A B h : ℝ) : 2 * halfSpread A B h = energyFromPower (B - A) h := by
  unfold halfSpread energyFromPower
  ring

theorem halfSpread_nonneg (hh : 0 ≤ h) (hAB : A ≤ B) : 0 ≤ halfSpread A B h :=
  mul_nonneg (by linarith) hh

/-- A method for the meter unwraps every signal whose steps are at most half the spread. -/
theorem TracksEnergyWithin.recoversWithin (hh : 0 < h) (H : TracksEnergyWithin P A B h ε n D C) :
    RecoversWithin P (halfSpread A B h) ε n
      (fun y => D (fun k => y k + (middleEnergy A B h k : AddCircle P)) - middleEnergy A B h n)
      C := by
  intro x y hx hy
  have key := H (fun k => (A + B) / 2 + (x (k + 1) - x k) / h) (fun k => x k + middleEnergy A B h k)
    (fun k => y k + (middleEnergy A B h k : AddCircle P)) (fun k => ?_) (fun k => ?_) fun k => ?_
  · have h₀ : middleEnergy A B h 0 = 0 := by simp [middleEnergy]
    have h₁ : D (fun k => y k + (middleEnergy A B h k : AddCircle P)) - middleEnergy A B h n
          - (x n - x 0)
        = D (fun k => y k + (middleEnergy A B h k : AddCircle P))
          - (x n + middleEnergy A B h n - (x 0 + middleEnergy A B h 0)) := by
      rw [h₀]
      ring
    change |D (fun k => y k + (middleEnergy A B h k : AddCircle P)) - middleEnergy A B h n
      - (x n - x 0)| ≤ C
    rw [h₁]
    exact key
  · have h₁ : |x (k + 1) - x k| ≤ (B - A) / 2 * h := hx k
    have h₂ := abs_le.mp h₁
    have h₃ : (x (k + 1) - x k) / h ≤ (B - A) / 2 := (div_le_iff₀ hh).mpr h₂.2
    have h₄ : -((B - A) / 2) ≤ (x (k + 1) - x k) / h := (le_div_iff₀ hh).mpr (by linarith [h₂.1])
    exact ⟨by linarith, by linarith⟩
  · change x (k + 1) + ((k + 1 : ℕ) : ℝ) * ((A + B) / 2 * h)
      = x k + k * ((A + B) / 2 * h) + ((A + B) / 2 + (x (k + 1) - x k) / h) * h
    rw [add_mul ((A + B) / 2), div_mul_cancel₀ _ hh.ne']
    push_cast
    ring
  · rw [AddCircle.coe_add, add_sub_add_right_eq_sub]
    exact hy k

/-- Take the middle power off the readings, unwrap, and put it back. -/
theorem tracksEnergyWithin_of_recoversWithin (hh : 0 ≤ h)
    (H : RecoversWithin P (halfSpread A B h) ε n D C) :
    TracksEnergyWithin P A B h ε n
      (fun y => D (fun k => y k - (middleEnergy A B h k : AddCircle P)) + middleEnergy A B h n)
      C := by
  intro p x y hp hx hy
  have key := H (fun k => x k - middleEnergy A B h k)
    (fun k => y k - (middleEnergy A B h k : AddCircle P)) (fun k => ?_) fun k => ?_
  · have h₀ : middleEnergy A B h 0 = 0 := by simp [middleEnergy]
    have h₁ : D (fun k => y k - (middleEnergy A B h k : AddCircle P)) + middleEnergy A B h n
          - (x n - x 0)
        = D (fun k => y k - (middleEnergy A B h k : AddCircle P))
          - (x n - middleEnergy A B h n - (x 0 - middleEnergy A B h 0)) := by
      rw [h₀]
      ring
    change |D (fun k => y k - (middleEnergy A B h k : AddCircle P)) + middleEnergy A B h n
      - (x n - x 0)| ≤ C
    rw [h₁]
    exact key
  · have h₁ : x (k + 1) - ((k + 1 : ℕ) : ℝ) * ((A + B) / 2 * h) - (x k - k * ((A + B) / 2 * h))
        = (p k - (A + B) / 2) * h := by
      rw [hx k]
      unfold energyFromPower
      push_cast
      ring
    change |x (k + 1) - ((k + 1 : ℕ) : ℝ) * ((A + B) / 2 * h) - (x k - k * ((A + B) / 2 * h))|
      ≤ (B - A) / 2 * h
    rw [h₁, abs_mul, abs_of_nonneg hh]
    exact mul_le_mul_of_nonneg_right
      (abs_le.mpr ⟨by linarith [(hp k).1], by linarith [(hp k).2]⟩) hh
  · rw [AddCircle.coe_sub, sub_sub_sub_cancel_right]
    exact hy k

/-- The meter and the wrapped signal of half the spread have the same attainable errors. -/
theorem setOf_tracksEnergyWithin (hh : 0 < h) (n : ℕ) :
    {C | ∃ D, TracksEnergyWithin P A B h ε n D C}
      = {C | ∃ D, RecoversWithin P (halfSpread A B h) ε n D C} :=
  Set.ext fun _ => ⟨fun ⟨_, hD⟩ => ⟨_, hD.recoversWithin hh⟩,
    fun ⟨_, hD⟩ => ⟨_, tracksEnergyWithin_of_recoversWithin hh.le hD⟩⟩

/-- **When a register that rolls over can be followed for ever.** -/
theorem exists_bounded_energyError_iff (hP : 0 < P) (hh : 0 < h) (hAB : A < B) (hε : 0 ≤ ε) :
    (∃ C, ∀ n, ∃ D, TracksEnergyWithin P A B h ε n D C) ↔
      energyFromPower (B - A) h + 4 * ε < P := by
  haveI : Fact (0 < P) := ⟨hP⟩
  have hS : 0 < halfSpread A B h := mul_pos (by linarith) hh
  rw [← two_mul_halfSpread, ← exists_bounded_error_iff hS hε]
  exact exists_congr fun C => forall_congr' fun n =>
    Set.ext_iff.mp (setOf_tracksEnergyWithin hh n) C

/-- The best worst-case error at reading `n`, below the limit. -/
theorem isLeast_energyError (hP : 0 < P) (hh : 0 < h) (hAB : A ≤ B) (hε : 0 ≤ ε)
    (H : energyFromPower (B - A) h + 4 * ε < P) (n : ℕ) :
    IsLeast {C | ∃ D, TracksEnergyWithin P A B h ε n D C}
      (min (2 * ε) (n * halfSpread A B h)) := by
  haveI : Fact (0 < P) := ⟨hP⟩
  rw [setOf_tracksEnergyWithin hh]
  exact isLeast_error (halfSpread_nonneg hh.le hAB) hε (by rwa [two_mul_halfSpread]) n

/-- **How fast energy is lost beyond the limit.** Let `q` be the first `k ≥ 1` for which `k` times the
spread overshoots a whole number of registers by less than `P - 4 * ε`, and `p` that number. Then the
best worst-case error at reading `n` is `n * (P * p / (2 * q))` up to half a register. -/
theorem energyError_mem_Icc (hP : 0 < P) (hh : 0 < h) (hAB : A ≤ B) (hε : 0 ≤ ε)
    (hq : IsLeast {k : ℕ | 0 < k ∧
      Int.fract (k * (energyFromPower (B - A) h / P)) < 1 - 4 * ε / P} q) (n : ℕ) :
    ∃ E ∈ Set.Icc (n * (P * ⌊q * (energyFromPower (B - A) h / P)⌋ / (2 * q)))
        (n * (P * ⌊q * (energyFromPower (B - A) h / P)⌋ / (2 * q)) + P / 2),
      IsLeast {C | ∃ D, TracksEnergyWithin P A B h ε n D C} E := by
  rw [← two_mul_halfSpread] at hq ⊢
  rw [setOf_tracksEnergyWithin hh]
  have hS := halfSpread_nonneg hh.le hAB
  exact ⟨_, bestError_mem_Icc hP hS hε hq n, isLeast_bestError hS hε⟩

/-! ### A 16-bit register that counts watt-hours

It holds 65.536 kWh and each reading is rounded to the nearest watt-hour, so `ε` is 0.0005 kWh. The
load is at most 100 kW. -/

/-- Read every half hour, the energy is known for ever. Read every hour, it is not. Nor is it every
half hour if the site can also export 100 kW. -/
theorem sixteen_bit_register :
    (∃ C, ∀ n, ∃ D, TracksEnergyWithin (65536 / 1000) 0 100 (1 / 2) (1 / 2000) n D C) ∧
      (¬ ∃ C, ∀ n, ∃ D, TracksEnergyWithin (65536 / 1000) 0 100 1 (1 / 2000) n D C) ∧
        ¬ ∃ C, ∀ n, ∃ D, TracksEnergyWithin (65536 / 1000) (-100) 100 (1 / 2) (1 / 2000) n D C := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [exists_bounded_energyError_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)] <;>
    unfold energyFromPower <;> norm_num

/-- Read every hour, every method can be wrong by 32.768 kWh for each hour that passes. -/
theorem sixteen_bit_register_hourly
    {D : (ℕ → AddCircle (65536 / 1000 : ℝ)) → ℝ}
    (hD : TracksEnergyWithin (65536 / 1000) 0 100 1 (1 / 2000) n D C) :
    n * (32768 / 1000) ≤ C := by
  have hf : ⌊((1 : ℕ) : ℝ) * (energyFromPower (100 - 0) 1 / (65536 / 1000))⌋ = 1 := by
    rw [Int.floor_eq_iff]
    unfold energyFromPower
    norm_num
  have hq : IsLeast {k : ℕ | 0 < k ∧ Int.fract (k * (energyFromPower (100 - 0) 1 / (65536 / 1000)))
      < 1 - 4 * (1 / 2000) / (65536 / 1000)} 1 := by
    refine ⟨⟨one_pos, ?_⟩, fun k hk => hk.1⟩
    rw [Int.fract, hf]
    unfold energyFromPower
    norm_num
  obtain ⟨E, hE, hE'⟩ := energyError_mem_Icc (by norm_num) one_pos (by norm_num) (by norm_num) hq n
  rw [hf] at hE
  have h₁ := hE.1.trans (hE'.2 ⟨D, hD⟩)
  norm_num at h₁ ⊢
  exact h₁

/-- If the power cannot vary there is nothing to lose, so `A < B` is needed above. -/
theorem tracksEnergyWithin_constant_power (P A h ε : ℝ) (n : ℕ) :
    TracksEnergyWithin P A A h ε n (fun _ => n * energyFromPower A h) 0 := by
  intro p x _ hp hx _
  have h₁ : ∀ m : ℕ, x m - x 0 = m * energyFromPower A h := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [hx m, le_antisymm (hp m).2 (hp m).1]
      push_cast
      linarith
  simp [h₁ n]

end EnergyLib.MeterRollover
