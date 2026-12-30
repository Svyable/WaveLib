-- SPDX-License-Identifier: 0BSD
import WaveLib.NMR.Design

/-! # Joint minimax design with dead time, a cubic weighting cap and correlated error

A reading at time t and diffusion weighting b has log amplitude
c - t R - b D + d(t) + e(t,b), where R = 1/T₂ > 0 and D ≥ 0. The common gain
c is unknown. For a fixed pulse count and tunable gradient, assume the attainable
region is a ≤ t ≤ T and 0 ≤ b ≤ k t³. In particular a zero-gradient reference
and a full-gradient reading are available at T.

The deterministic drift d is L-Lipschitz in echo time and shared by all weightings
at that time. Residuals e have absolute value at most ε and need not be independent.
The theorem concerns uniform worst-case absolute errors, without a sampling cost.
-/

namespace WaveLib.NMR.Physical
open WaveLib.NMR.Design (signal)
noncomputable section

def allowed (a T k t b : ℝ) : Prop :=
  a ≤ t ∧ t ≤ T ∧ 0 ≤ b ∧ b ≤ k * t^3

def drift (d : ℝ → ℝ) (L : ℝ) : Prop :=
  ∀ s t : ℝ, s ≤ t → |d t - d s| ≤ L * (t-s)

def consistent (f : ℝ → ℝ → ℝ) (a T k L ε c R D : ℝ) : Prop :=
  ∃ d : ℝ → ℝ, drift d L ∧ ∀ t b, allowed a T k t b →
    |f t b - signal c R D t b - d t| ≤ ε

/-- Even an estimator given the entire response surface must satisfy this test.
Off-domain values are unconstrained and may be identical in two different worlds. -/
def guarantee (est : (ℝ → ℝ → ℝ) → ℝ × ℝ) (a T k L ε r s : ℝ) : Prop :=
  ∀ f c R D, 0 < R → 0 ≤ D → consistent f a T k L ε c R D →
    |(est f).1 - R| ≤ r ∧ |(est f).2 - D| ≤ s

def three (a T k : ℝ) (f : ℝ → ℝ → ℝ) : ℝ × ℝ :=
  ((f a 0 - f T 0) / (T-a), (f T 0 - f T (k*T^3)) / (k*T^3))

theorem feasible (a T k : ℝ) (ha : 0 ≤ a) (ht : a < T) (hk : 0 < k) :
    allowed a T k a 0 ∧ allowed a T k T 0 ∧ allowed a T k T (k*T^3) := by
  have hp := ha.trans_lt ht
  exact ⟨⟨le_rfl, ht.le, le_rfl, by positivity⟩,
    ⟨ht.le, le_rfl, le_rfl, by positivity⟩, ⟨ht.le, le_rfl, by positivity, le_rfl⟩⟩

lemma secant (z M R L ε : ℝ) (hm : 0 < M) (h : |z-M*R| ≤ L*M + 2*ε) :
    |z/M - R| ≤ L + 2*ε/M := by
  obtain ⟨u,v⟩ := abs_le.mp h
  have he := div_mul_cancel₀ (2*ε) hm.ne'
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hm]
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hm]
    linarith

/-- The drift contributes to the time slope. It cancels from the weighting slope. -/
theorem three_upper (a T k L ε : ℝ) (ha : 0 ≤ a) (ht : a < T) (hk : 0 < k) :
    guarantee (three a T k) a T k L ε (L + 2*ε/(T-a)) (2*ε/(k*T^3)) := by
  intro f c R D _ _ hf
  obtain ⟨d,hd,h⟩ := hf
  obtain ⟨h0,h1,h2⟩ := feasible a T k ha ht hk
  have hp := ha.trans_lt ht
  obtain ⟨p,q⟩ := abs_le.mp (h a 0 h0)
  obtain ⟨u,v⟩ := abs_le.mp (h T 0 h1)
  obtain ⟨w,x⟩ := abs_le.mp (h T (k*T^3) h2)
  obtain ⟨i,j⟩ := abs_le.mp (hd a T ht.le)
  unfold signal at p q u v w x
  change |(f a 0 - f T 0)/(T-a) - R| ≤ _ ∧ |(f T 0 - f T (k*T^3))/(k*T^3) - D| ≤ _
  constructor
  · apply secant _ _ _ _ _ (sub_pos.mpr ht)
    rw [abs_le]
    constructor <;> linarith
  · have hdiff : |f T 0 - f T (k*T^3) - k*T^3*D| ≤ 0*(k*T^3) + 2*ε := by
      rw [abs_le]
      constructor <;> linarith
    simpa only [zero_add] using secant _ (k*T^3) _ 0 ε (by positivity) hdiff

lemma residual (M x ε : ℝ) (hm : 0 < M) (hx : 0 ≤ x) (hu : x ≤ M) (he : 0 ≤ ε) :
    |ε - x*(2*ε/M)| ≤ ε := by
  have hp : 0 ≤ 2*ε/M := by positivity
  have hb := mul_le_mul_of_nonneg_right hu hp
  rw [abs_le]
  constructor <;> linarith [div_mul_cancel₀ (2*ε) hm.ne', mul_nonneg hx hp]

/-- Opposite drift slopes and residual ramps hide a difference of twice
the asserted relaxation-rate radius everywhere on the feasible region. -/
theorem rate_twins (a T k L ε : ℝ) (ht : a < T) (hl : 0 ≤ L) (he : 0 ≤ ε) :
    let q := 2*ε/(T-a)
    let f := signal 0 (1 + (L+q)) 0
    consistent f a T k L ε (-a*q-ε) 1 0 ∧
      consistent f a T k L ε (ε+a*q) (1 + 2*(L+q)) 0 := by
  intro q f
  constructor
  · refine ⟨fun t => -L*t, ?_, ?_⟩
    · intro s t h
      rw [abs_le]
      constructor <;> linarith [mul_nonneg hl (sub_nonneg.mpr h)]
    · intro t b h
      have hr := residual (T-a) (t-a) ε (sub_pos.mpr ht)
        (sub_nonneg.mpr h.1) (sub_le_sub_right h.2.1 a) he
      change |ε - (t-a)*q| ≤ ε at hr
      unfold f signal
      rw [abs_le] at hr ⊢
      constructor <;> linarith [hr.1, hr.2]
  · refine ⟨fun t => L*t, ?_, ?_⟩
    · intro s t h
      rw [abs_le]
      constructor <;> linarith [mul_nonneg hl (sub_nonneg.mpr h)]
    · intro t b h
      have hr := residual (T-a) (t-a) ε (sub_pos.mpr ht)
        (sub_nonneg.mpr h.1) (sub_le_sub_right h.2.1 a) he
      change |ε - (t-a)*q| ≤ ε at hr
      unfold f signal
      rw [abs_le] at hr ⊢
      constructor <;> linarith [hr.1, hr.2]

theorem diffusion_twins (a T k L ε : ℝ) (ha : 0 ≤ a) (ht : a < T) (hk : 0 < k)
    (hl : 0 ≤ L) (he : 0 ≤ ε) :
    let q := 2*ε/(k*T^3)
    let f := signal 0 1 q
    consistent f a T k L ε (-ε) 1 0 ∧ consistent f a T k L ε ε 1 (2*q) := by
  intro q f
  have hp := ha.trans_lt ht
  have hd : drift (fun _ => 0) L := by
    intro s t h
    simpa using mul_nonneg hl (sub_nonneg.mpr h)
  have hr (t b : ℝ) (h : allowed a T k t b) : |ε - b*q| ≤ ε := by
    have hb : b ≤ k*T^3 := h.2.2.2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (ha.trans h.1) h.2.1 3) hk.le)
    exact residual (k*T^3) b ε (by positivity) h.2.2.1 hb he
  constructor
  · refine ⟨_, hd, ?_⟩
    intro t b h
    unfold f signal
    have hn := hr t b h
    rw [abs_le] at hn ⊢
    constructor <;> linarith [hn.1, hn.2]
  · refine ⟨_, hd, ?_⟩
    intro t b h
    have hn := hr t b h
    unfold f signal
    rw [abs_le] at hn ⊢
    constructor <;> linarith [hn.1, hn.2]

theorem lower (est : (ℝ → ℝ → ℝ) → ℝ × ℝ) (a T k L ε r s : ℝ)
    (ha : 0 ≤ a) (ht : a < T) (hk : 0 < k) (hl : 0 ≤ L) (he : 0 ≤ ε)
    (h : guarantee est a T k L ε r s) :
    L + 2*ε/(T-a) ≤ r ∧ 2*ε/(k*T^3) ≤ s := by
  have hp := ha.trans_lt ht
  have hm := sub_pos.mpr ht
  obtain ⟨u,v⟩ := rate_twins a T k L ε ht hl he
  obtain ⟨w,x⟩ := diffusion_twins a T k L ε ha ht hk hl he
  constructor
  · have h1 := (abs_le.mp (h _ _ _ _ zero_lt_one le_rfl u).1).2
    have h2 := (abs_le.mp (h _ _ _ _ (by positivity) le_rfl v).1).1
    linarith
  · have h1 := (abs_le.mp (h _ _ _ _ zero_lt_one le_rfl w).2).2
    have h2 := (abs_le.mp (h _ _ _ _ zero_lt_one (by positivity) x).2).1
    linarith

/-- Exact simultaneous error frontier for the physically capped model. -/
theorem minimax (a T k L ε r s : ℝ) (ha : 0 ≤ a) (ht : a < T) (hk : 0 < k)
    (hl : 0 ≤ L) (he : 0 ≤ ε) :
    (∃ est, guarantee est a T k L ε r s) ↔ L + 2*ε/(T-a) ≤ r ∧ 2*ε/(k*T^3) ≤ s := by
  constructor
  · rintro ⟨est,h⟩
    exact lower est a T k L ε r s ha ht hk hl he h
  · rintro ⟨hr,hs⟩
    refine ⟨three a T k, ?_⟩
    intro f c R D hR hD hf
    obtain ⟨u,v⟩ := three_upper a T k L ε ha ht hk f c R D hR hD hf
    exact ⟨u.trans hr,v.trans hs⟩

end
end WaveLib.NMR.Physical
