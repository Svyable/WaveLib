-- SPDX-License-Identifier: 0BSD
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# How long a tumour can be held at a tolerable size

A tumour has cells that a drug can kill and resistant cells that it cannot. The resistant cells
grow at a rate `g (N t)` that falls with the total size `N t`, because all cells compete for the
same room. Treatment chooses `N`, anywhere between the resistant cells alone and the largest
tolerable size `K`. Nothing else is assumed about the drug or about the cells it kills.

* `isGreatest_duration`: the longest time that any treatment can keep the tumour tolerable is
  `log (K / R₀) / g K`. Holding the size at `K` reaches it, whatever the rate `g` is.
* `isLeast_duration`: if the size never falls below `L` before the resistant cells alone fill `K`,
  the shortest time is `holdTime g L R₀ K`. It is reached by holding at `L` and then letting the
  resistant cells grow alone (`holdTime_eq_add`). With `L ≤ R₀` this is the case in which the drug
  kills every cell it can at once.
* `TreatedCourse.duration_le_holdTime`: a treatment that kills every cell it can at once lasts no
  longer than that.
* `gompertz_longest`, `gompertz_shortest`: for Gompertz growth the two times are `x / ρ` and
  `log (1 + x) / ρ` with `x = log (K / R₀) / log (M / K)`.
* `holdTime_const`, `exists_longer_than_holding`: without competition nothing is gained, and if
  crowding speeds the resistant cells up, holding at `K` is no longer best.

The model and the optimality of containment are due to Y. Viossat and R. Noble, *A theoretical
analysis of tumour containment*, Nature Ecology & Evolution 5 (2021), 826-835; comparing
treatments by the number of resistant cells is due to F. Alvarez and Y. Viossat, *Tumor
containment: a more general mathematical analysis*, J. Math. Biol. 88 (2024). This file is a formal
proof of a version of their result. Cells that turn resistant later are not modelled.

These are statements about a mathematical model. They are not medical advice.
-/

namespace CancerLib.Resistance

open Set Real MeasureTheory intervalIntegral

variable {g : ℝ → ℝ} {K L R₀ T ρ M : ℝ} {R N : ℝ → ℝ}

/-- A treated course up to time `T`: `R` resistant cells grow at rate `g (N t)` from `R₀`, and the
total size `N` stays between `R` and the tolerable size `K`. `N` may jump. -/
structure TreatedCourse (g : ℝ → ℝ) (K R₀ T : ℝ) (R N : ℝ → ℝ) : Prop where
  /-- The course has a duration. -/
  nonneg : 0 ≤ T
  /-- The resistant cells change continuously. -/
  continuousOn : ContinuousOn R (Icc 0 T)
  /-- They start at `R₀`. -/
  start : R 0 = R₀
  /-- They grow at the rate that the total size allows. -/
  grows : ∀ t ∈ Ico 0 T, HasDerivWithinAt R (g (N t) * R t) (Ici t) t
  /-- There are always some. -/
  pos : ∀ t ∈ Icc 0 T, 0 < R t
  /-- They are part of the tumour. -/
  resistant_le : ∀ t ∈ Icc 0 T, R t ≤ N t
  /-- The tumour stays tolerable. -/
  tolerable : ∀ t ∈ Icc 0 T, N t ≤ K

/-- The time that `R₀` resistant cells need to become `r` while the total size is the larger of `L`
and the resistant cells themselves. -/
noncomputable def holdTime (g : ℝ → ℝ) (L R₀ r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..log (r / R₀), (g (max L (R₀ * exp s)))⁻¹

/-! ### No treatment lasts longer than holding at the limit -/

theorem TreatedCourse.rate_le (c : TreatedCourse g K R₀ T R N) (hg : AntitoneOn g (Ioc 0 K))
    {t : ℝ} (ht : t ∈ Icc 0 T) : g K ≤ g (N t) := by
  have h0 := (c.pos t ht).trans_le (c.resistant_le t ht)
  have h1 := c.tolerable t ht
  exact hg ⟨h0, h1⟩ ⟨h0.trans_le h1, le_rfl⟩ h1

/-- The resistant cells never become fewer than at the start. -/
theorem TreatedCourse.start_le (c : TreatedCourse g K R₀ T R N) (hg : AntitoneOn g (Ioc 0 K))
    (hK : 0 < g K) {t : ℝ} (ht : t ∈ Icc 0 T) : R₀ ≤ R t := by
  refine image_le_of_deriv_right_le_deriv_boundary (f := fun _ ↦ R₀) (f' := fun _ ↦ 0)
    continuousOn_const (fun x _ ↦ hasDerivWithinAt_const ..) c.start.ge c.continuousOn c.grows
    (fun x hx ↦ ?_) ht
  have hx' := Ico_subset_Icc_self hx
  exact mul_nonneg (hK.le.trans (c.rate_le hg hx')) (c.pos x hx').le

/-- By time `t` the resistant cells have grown at least as much as at the constant rate `g K`. -/
theorem TreatedCourse.mul_le_log (c : TreatedCourse g K R₀ T R N) (hg : AntitoneOn g (Ioc 0 K))
    {t : ℝ} (ht : t ∈ Icc 0 T) : g K * t ≤ log (R t / R₀) := by
  have h0 : 0 < R₀ := c.start ▸ c.pos 0 ⟨le_rfl, c.nonneg⟩
  have key : ∀ x ∈ Icc 0 T, g K * x ≤ log (R x) - log R₀ := by
    intro x hx
    refine image_le_of_deriv_right_le_deriv_boundary (f := fun y ↦ g K * y) (f' := fun _ ↦ g K)
      (B := fun y ↦ log (R y) - log R₀) (B' := fun y ↦ g (N y) * R y / R y)
      (by fun_prop) (fun y _ ↦ ?_) (by simp [c.start])
      ((c.continuousOn.log fun y hy ↦ (c.pos y hy).ne').sub continuousOn_const)
      (fun y hy ↦ ?_) (fun y hy ↦ ?_) hx
    · simpa using ((hasDerivAt_id y).const_mul (g K)).hasDerivWithinAt
    · exact ((c.grows y hy).log (c.pos y (Ico_subset_Icc_self hy)).ne').sub_const _
    · have hy' := Ico_subset_Icc_self hy
      rw [mul_div_assoc, div_self (c.pos y hy').ne', mul_one]
      exact c.rate_le hg hy'
  rw [log_div (c.pos t ht).ne' h0.ne']
  exact key t ht

/-- **No treatment keeps the tumour tolerable for longer** than `log (K / R₀) / g K`. -/
theorem TreatedCourse.duration_le (c : TreatedCourse g K R₀ T R N) (hg : AntitoneOn g (Ioc 0 K))
    (hK : 0 < g K) : T ≤ log (K / R₀) / g K := by
  have hT : T ∈ Icc 0 T := ⟨c.nonneg, le_rfl⟩
  have h0 : 0 < R₀ := c.start ▸ c.pos 0 ⟨le_rfl, c.nonneg⟩
  rw [le_div_iff₀ hK, mul_comm]
  refine (c.mul_le_log hg hT).trans (log_le_log (div_pos (c.pos T hT) h0) ?_)
  gcongr
  exact (c.resistant_le T hT).trans (c.tolerable T hT)

/-- Holding the size at `K` until only resistant cells are left. This needs nothing about `g`
except that its value at `K` is positive. -/
theorem treatedCourse_hold (h0 : 0 < R₀) (hR : R₀ ≤ K) (hK : 0 < g K) :
    TreatedCourse g K R₀ (log (K / R₀) / g K) (fun t ↦ R₀ * exp (g K * t)) fun _ ↦ K where
  nonneg := div_nonneg (log_nonneg ((one_le_div h0).2 hR)) hK.le
  continuousOn := by fun_prop
  start := by simp
  grows t _ := by
    have h := (((hasDerivAt_id t).const_mul (g K)).exp.const_mul R₀).hasDerivWithinAt (s := Ici t)
    refine h.congr_deriv ?_
    simp only [id, mul_one]
    ring
  pos t _ := by positivity
  resistant_le t ht := by
    have h1 : g K * t ≤ log (K / R₀) := by
      have := (le_div_iff₀ hK).1 ht.2
      linarith
    calc R₀ * exp (g K * t) ≤ R₀ * exp (log (K / R₀)) := by gcongr
      _ = K := by rw [exp_log (div_pos (h0.trans_le hR) h0)]; field_simp
  tolerable _ _ := le_rfl

/-- **The longest time under control.** Among all treatments that keep the tumour at or below `K`,
the longest lasts `log (K / R₀) / g K`, and holding the size at `K` is one that does. -/
theorem isGreatest_duration (hg : AntitoneOn g (Ioc 0 K)) (h0 : 0 < R₀) (hR : R₀ ≤ K)
    (hK : 0 < g K) :
    IsGreatest {T | ∃ R N, TreatedCourse g K R₀ T R N} (log (K / R₀) / g K) :=
  ⟨⟨_, _, treatedCourse_hold h0 hR hK⟩, fun _ ⟨_, _, c⟩ ↦ c.duration_le hg hK⟩

/-- A course may be stopped early. -/
theorem TreatedCourse.restrict (c : TreatedCourse g K R₀ T R N) {S : ℝ} (h0 : 0 ≤ S) (hS : S ≤ T) :
    TreatedCourse g K R₀ S R N where
  nonneg := h0
  continuousOn := c.continuousOn.mono (Icc_subset_Icc_right hS)
  start := c.start
  grows t ht := c.grows t ⟨ht.1, ht.2.trans_le hS⟩
  pos t ht := c.pos t (Icc_subset_Icc_right hS ht)
  resistant_le t ht := c.resistant_le t (Icc_subset_Icc_right hS ht)
  tolerable t ht := c.tolerable t (Icc_subset_Icc_right hS ht)

/-- Some treatment keeps the tumour tolerable up to time `T` exactly when `T` is at most
`log (K / R₀) / g K`. -/
theorem exists_treatedCourse_iff (hg : AntitoneOn g (Ioc 0 K)) (h0 : 0 < R₀) (hR : R₀ ≤ K)
    (hK : 0 < g K) (hT : 0 ≤ T) :
    (∃ R N, TreatedCourse g K R₀ T R N) ↔ T ≤ log (K / R₀) / g K :=
  ⟨fun ⟨_, _, c⟩ ↦ c.duration_le hg hK, fun h ↦ ⟨_, _, (treatedCourse_hold h0 hR hK).restrict hT h⟩⟩

/-! ### The shortest time when the size never falls below `L` -/

/-- The growth rate of the resistant cells after they have grown by the factor `exp s`, if the size
is the larger of `L` and the resistant cells. Outside the range that matters it is constant. -/
noncomputable def heldRate (g : ℝ → ℝ) (K L R₀ s : ℝ) : ℝ :=
  g (min K (max L (R₀ * exp (max s 0))))

theorem heldSize_mem (h0 : 0 < R₀) (hR : R₀ ≤ K) (s : ℝ) :
    min K (max L (R₀ * exp (max s 0))) ∈ Icc R₀ K := by
  refine ⟨le_min hR (le_max_of_le_right ?_), min_le_left _ _⟩
  exact le_mul_of_one_le_right h0.le (one_le_exp (le_max_right _ _))

theorem heldRate_mem (hg : AntitoneOn g (Ioc 0 K)) (h0 : 0 < R₀) (hR : R₀ ≤ K) (s : ℝ) :
    heldRate g K L R₀ s ∈ Icc (g K) (g R₀) := by
  have h := heldSize_mem (L := L) h0 hR s
  have h' : min K (max L (R₀ * exp (max s 0))) ∈ Ioc 0 K := ⟨h0.trans_le h.1, h.2⟩
  exact ⟨hg h' ⟨h0.trans_le hR, le_rfl⟩ h.2, hg ⟨h0, hR⟩ h' h.1⟩

theorem continuous_heldRate (hc : ContinuousOn g (Ioc 0 K)) (h0 : 0 < R₀) (hR : R₀ ≤ K) :
    Continuous (heldRate g K L R₀) := by
  refine hc.comp_continuous (by fun_prop) fun s ↦ ?_
  have h := heldSize_mem (L := L) h0 hR s
  exact ⟨h0.trans_le h.1, h.2⟩

theorem heldRate_eq (h0 : 0 < R₀) (hL : L ≤ K) {s : ℝ} (hs : s ∈ Icc 0 (log (K / R₀)))
    (hR : R₀ ≤ K) : heldRate g K L R₀ s = g (max L (R₀ * exp s)) := by
  have h1 : R₀ * exp s ≤ K := by
    calc R₀ * exp s ≤ R₀ * exp (log (K / R₀)) := by gcongr; exact hs.2
      _ = K := by rw [exp_log (div_pos (h0.trans_le hR) h0)]; field_simp
  rw [heldRate, max_eq_left hs.1, min_eq_right (max_le hL h1)]

/-- The time at which the resistant cells have grown by the factor `exp u`. -/
noncomputable def heldClock (g : ℝ → ℝ) (K L R₀ u : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..u, (heldRate g K L R₀ s)⁻¹

theorem hasDerivAt_heldClock (hg : AntitoneOn g (Ioc 0 K)) (hc : ContinuousOn g (Ioc 0 K))
    (h0 : 0 < R₀) (hR : R₀ ≤ K) (hK : 0 < g K) (u : ℝ) :
    HasDerivAt (heldClock g K L R₀) (heldRate g K L R₀ u)⁻¹ u := by
  have h : Continuous fun s ↦ (heldRate g K L R₀ s)⁻¹ :=
    (continuous_heldRate hc h0 hR).inv₀ fun s ↦ (hK.trans_le (heldRate_mem hg h0 hR s).1).ne'
  exact integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem holdTime_eq_heldClock (h0 : 0 < R₀) (hL : L ≤ K) (hR : R₀ ≤ K) {r : ℝ}
    (hr : r ∈ Icc R₀ K) : holdTime g L R₀ r = heldClock g K L R₀ (log (r / R₀)) := by
  have hr0 : 0 < r := h0.trans_le hr.1
  have h1 : 0 ≤ log (r / R₀) := log_nonneg ((one_le_div h0).2 hr.1)
  refine integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le h1] at hs
  have h2 : log (r / R₀) ≤ log (K / R₀) := by
    refine log_le_log (div_pos hr0 h0) ?_
    gcongr
    exact hr.2
  rw [heldRate_eq h0 hL ⟨hs.1, hs.2.trans h2⟩ hR]

theorem strictMono_heldClock (hg : AntitoneOn g (Ioc 0 K)) (hc : ContinuousOn g (Ioc 0 K))
    (h0 : 0 < R₀) (hR : R₀ ≤ K) (hK : 0 < g K) : StrictMono (heldClock g K L R₀) :=
  strictMono_of_deriv_pos fun u ↦ by
    rw [(hasDerivAt_heldClock hg hc h0 hR hK u).deriv]
    exact inv_pos.2 (hK.trans_le (heldRate_mem hg h0 hR u).1)

theorem TreatedCourse.start_pos (c : TreatedCourse g K R₀ T R N) : 0 < R₀ :=
  c.start ▸ c.pos 0 ⟨le_rfl, c.nonneg⟩

theorem TreatedCourse.mem_Icc (c : TreatedCourse g K R₀ T R N) (hg : AntitoneOn g (Ioc 0 K))
    (hK : 0 < g K) {t : ℝ} (ht : t ∈ Icc 0 T) : R t ∈ Icc R₀ K :=
  ⟨c.start_le hg hK ht, (c.resistant_le t ht).trans (c.tolerable t ht)⟩

theorem TreatedCourse.continuousOn_clock (c : TreatedCourse g K R₀ T R N)
    (hg : AntitoneOn g (Ioc 0 K)) (hc : ContinuousOn g (Ioc 0 K)) (hK : 0 < g K) :
    ContinuousOn (fun y ↦ heldClock g K L R₀ (log (R y / R₀))) (Icc 0 T) := by
  have h0 := c.start_pos
  have hR := c.start ▸ (c.mem_Icc hg hK ⟨le_rfl, c.nonneg⟩).2
  have h1 : Continuous (heldClock g K L R₀) := continuous_iff_continuousAt.2 fun u ↦
    (hasDerivAt_heldClock hg hc h0 hR hK u).continuousAt
  exact h1.comp_continuousOn ((c.continuousOn.div_const R₀).log
    fun y hy ↦ (div_pos (c.pos y hy) h0).ne')

/-- How fast the clock of the course that holds at `L` runs along any other course. -/
theorem TreatedCourse.hasDerivWithinAt_clock (c : TreatedCourse g K R₀ T R N)
    (hg : AntitoneOn g (Ioc 0 K)) (hc : ContinuousOn g (Ioc 0 K)) (hK : 0 < g K) (hL : L ≤ K)
    {y : ℝ} (hy : y ∈ Ico 0 T) :
    HasDerivWithinAt (fun y ↦ heldClock g K L R₀ (log (R y / R₀)))
      ((g (max L (R y)))⁻¹ * g (N y)) (Ici y) y := by
  have h0 := c.start_pos
  have hR := c.start ▸ (c.mem_Icc hg hK ⟨le_rfl, c.nonneg⟩).2
  have hy' := Ico_subset_Icc_self hy
  have hRy := c.pos y hy'
  have hm := c.mem_Icc hg hK hy'
  have h1 : 0 ≤ log (R y / R₀) := log_nonneg ((one_le_div h0).2 hm.1)
  have h2 : log (R y / R₀) ≤ log (K / R₀) := by
    refine log_le_log (div_pos hRy h0) ?_
    gcongr
    exact hm.2
  have h3 : R₀ * exp (log (R y / R₀)) = R y := by
    rw [exp_log (div_pos hRy h0)]
    field_simp
  have h := (hasDerivAt_heldClock (L := L) hg hc h0 hR hK (log (R y / R₀))).comp_hasDerivWithinAt y
    (((c.grows y hy).div_const R₀).log (div_pos hRy h0).ne')
  refine h.congr_deriv ?_
  rw [heldRate_eq h0 hL ⟨h1, h2⟩ hR, h3]
  congr 1
  field_simp

/-- **If the size never falls below `L`, the resistant cells need at least `holdTime` to grow.** -/
theorem TreatedCourse.holdTime_le (c : TreatedCourse g K R₀ T R N) (hg : AntitoneOn g (Ioc 0 K))
    (hc : ContinuousOn g (Ioc 0 K)) (hK : 0 < g K) (hL : ∀ t ∈ Icc 0 T, L ≤ N t) {t : ℝ}
    (ht : t ∈ Icc 0 T) : holdTime g L R₀ (R t) ≤ t := by
  have h00 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, c.nonneg⟩
  have h0 := c.start_pos
  have hR := c.start ▸ (c.mem_Icc hg hK h00).2
  have hLK : L ≤ K := (hL 0 h00).trans (c.tolerable 0 h00)
  rw [holdTime_eq_heldClock h0 hLK hR (c.mem_Icc hg hK ht)]
  refine image_le_of_deriv_right_le_deriv_boundary (B := fun y ↦ y) (B' := fun _ ↦ 1)
    (c.continuousOn_clock hg hc hK) (fun y hy ↦ c.hasDerivWithinAt_clock hg hc hK hLK hy)
    (by simp [c.start, h0.ne', heldClock]) continuousOn_id
    (fun y _ ↦ (hasDerivAt_id y).hasDerivWithinAt) (fun y hy ↦ ?_) ht
  have hy' := Ico_subset_Icc_self hy
  have h6 : max L (R y) ≤ N y := max_le (hL y hy') (c.resistant_le y hy')
  have h7 : 0 < max L (R y) := (c.pos y hy').trans_le (le_max_right _ _)
  have h8 := c.tolerable y hy'
  have h9 := hg ⟨h7, h6.trans h8⟩ ⟨h7.trans_le h6, h8⟩ h6
  rw [inv_mul_le_iff₀ ((hK.trans_le (c.rate_le hg hy')).trans_le h9), mul_one]
  exact h9

/-- **If the size is never above both `L` and the resistant cells, the tumour stays tolerable for no
longer than `holdTime`.** With `L ≤ R₀` these are the courses in which every other cell is killed at
once. -/
theorem TreatedCourse.duration_le_holdTime (c : TreatedCourse g K R₀ T R N)
    (hg : AntitoneOn g (Ioc 0 K)) (hc : ContinuousOn g (Ioc 0 K)) (hK : 0 < g K) (hL : L ≤ K)
    (hN : ∀ t ∈ Icc 0 T, N t ≤ max L (R t)) : T ≤ holdTime g L R₀ K := by
  have h00 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, c.nonneg⟩
  have hT : T ∈ Icc 0 T := ⟨c.nonneg, le_rfl⟩
  have h0 := c.start_pos
  have hR := c.start ▸ (c.mem_Icc hg hK h00).2
  have h1 : T ≤ heldClock g K L R₀ (log (R T / R₀)) := by
    refine image_le_of_deriv_right_le_deriv_boundary (f := fun y ↦ y) (f' := fun _ ↦ 1)
      continuousOn_id (fun y _ ↦ (hasDerivAt_id y).hasDerivWithinAt)
      (by simp [c.start, h0.ne', heldClock]) (c.continuousOn_clock hg hc hK)
      (fun y hy ↦ c.hasDerivWithinAt_clock hg hc hK hL hy) (fun y hy ↦ ?_) hT
    have hy' := Ico_subset_Icc_self hy
    have hm := c.mem_Icc hg hK hy'
    have h2 : max L (R y) ≤ K := max_le hL hm.2
    have h3 : 0 < max L (R y) := (c.pos y hy').trans_le (le_max_right _ _)
    have h4 : 0 < g (max L (R y)) := hK.trans_le (hg ⟨h3, h2⟩ ⟨h3.trans_le h2, le_rfl⟩ h2)
    rw [le_inv_mul_iff₀ h4, mul_one]
    exact hg ⟨(c.pos y hy').trans_le (c.resistant_le y hy'), c.tolerable y hy'⟩ ⟨h3, h2⟩ (hN y hy')
  rw [holdTime_eq_heldClock h0 hL hR ⟨hR, le_rfl⟩]
  refine h1.trans ((strictMono_heldClock hg hc h0 hR hK).monotone ?_)
  refine log_le_log (div_pos (c.pos T hT) h0) ?_
  gcongr
  exact (c.mem_Icc hg hK hT).2

/-- Holding the size at `L` until only resistant cells are left, and then letting them grow. -/
theorem exists_course_holdTime (hg : AntitoneOn g (Ioc 0 K)) (hc : ContinuousOn g (Ioc 0 K))
    (h0 : 0 < R₀) (hR : R₀ ≤ K) (hL : L ≤ K) (hK : 0 < g K) :
    ∃ R, TreatedCourse g K R₀ (holdTime g L R₀ K) R (fun t ↦ max L (R t)) ∧
      R (holdTime g L R₀ K) = K := by
  have hrate := heldRate_mem (L := L) hg h0 hR
  have hpos : ∀ s, 0 < heldRate g K L R₀ s := fun s ↦ hK.trans_le (hrate s).1
  have hd := hasDerivAt_heldClock (L := L) hg hc h0 hR hK
  have hmono := strictMono_heldClock (L := L) hg hc h0 hR hK
  have hcont : Continuous (heldClock g K L R₀) :=
    continuous_iff_continuousAt.2 fun u ↦ (hd u).continuousAt
  have hzero : heldClock g K L R₀ 0 = 0 := by simp [heldClock]
  have hg0 : 0 < g R₀ := (hpos 0).trans_le (hrate 0).2
  have hinv : Continuous fun s ↦ (heldRate g K L R₀ s)⁻¹ :=
    (continuous_heldRate hc h0 hR).inv₀ fun s ↦ (hpos s).ne'
  have hlow : ∀ s, (g R₀)⁻¹ ≤ (heldRate g K L R₀ s)⁻¹ := fun s ↦ inv_anti₀ (hpos s) (hrate s).2
  have hsurj : Function.Surjective (heldClock g K L R₀) := by
    intro y
    refine mem_range_of_exists_le_of_exists_ge hcont ⟨min 0 (g R₀ * y), ?_⟩
      ⟨max 0 (g R₀ * y), ?_⟩
    · have h1 : min 0 (g R₀ * y) ≤ 0 := min_le_left _ _
      have h2 := integral_mono_on h1 (μ := volume) (intervalIntegrable_const (c := (g R₀)⁻¹))
        (hinv.intervalIntegrable _ _) fun s _ ↦ hlow s
      rw [intervalIntegral.integral_const, smul_eq_mul] at h2
      rw [heldClock, integral_symm]
      have h3 : (g R₀)⁻¹ * min 0 (g R₀ * y) ≤ (g R₀)⁻¹ * (g R₀ * y) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (inv_pos.2 hg0).le
      rw [inv_mul_cancel_left₀ hg0.ne'] at h3
      linarith
    · have h1 : 0 ≤ max 0 (g R₀ * y) := le_max_left _ _
      have h2 := integral_mono_on h1 (μ := volume) (intervalIntegrable_const (c := (g R₀)⁻¹))
        (hinv.intervalIntegrable _ _) fun s _ ↦ hlow s
      rw [intervalIntegral.integral_const, smul_eq_mul] at h2
      rw [heldClock]
      have h3 : (g R₀)⁻¹ * (g R₀ * y) ≤ (g R₀)⁻¹ * max 0 (g R₀ * y) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (inv_pos.2 hg0).le
      rw [inv_mul_cancel_left₀ hg0.ne'] at h3
      linarith
  let e : ℝ ≃o ℝ := hmono.orderIsoOfSurjective _ hsurj
  have he : ∀ u, e u = heldClock g K L R₀ u := fun u ↦ rfl
  have hU : ∀ t, HasDerivAt e.symm (heldRate g K L R₀ (e.symm t)) t := by
    intro t
    have h := HasDerivAt.of_local_left_inverse (f := heldClock g K L R₀) (g := e.symm) (a := t)
      e.symm.continuous.continuousAt (hd (e.symm t)) (inv_pos.2 (hpos _)).ne'
      (Filter.Eventually.of_forall fun y ↦ e.apply_symm_apply y)
    rwa [inv_inv] at h
  have hKR : K ∈ Icc R₀ K := ⟨hR, le_rfl⟩
  have hT : holdTime g L R₀ K = e (log (K / R₀)) := by
    rw [he, holdTime_eq_heldClock h0 hL hR hKR]
  have hlog : 0 ≤ log (K / R₀) := log_nonneg ((one_le_div h0).2 hR)
  have hU0 : e.symm 0 = 0 := by rw [OrderIso.symm_apply_eq, he, hzero]
  have hUT : e.symm (holdTime g L R₀ K) = log (K / R₀) := by rw [hT, e.symm_apply_apply]
  have hUmem : ∀ t ∈ Icc 0 (holdTime g L R₀ K), e.symm t ∈ Icc 0 (log (K / R₀)) := by
    intro t ht
    exact ⟨hU0 ▸ e.symm.monotone ht.1, hUT ▸ e.symm.monotone ht.2⟩
  have hexp : R₀ * exp (log (K / R₀)) = K := by
    rw [exp_log (div_pos (h0.trans_le hR) h0)]
    field_simp
  have hend : R₀ * exp (e.symm (holdTime g L R₀ K)) = K := by rw [hUT, hexp]
  have hle : ∀ t ∈ Icc 0 (holdTime g L R₀ K), R₀ * exp (e.symm t) ≤ K := by
    intro t ht
    calc R₀ * exp (e.symm t) ≤ R₀ * exp (log (K / R₀)) := by gcongr; exact (hUmem t ht).2
      _ = K := hexp
  refine ⟨fun t ↦ R₀ * exp (e.symm t), ⟨?_, ?_, ?_, fun t ht ↦ ?_, fun t _ ↦ ?_, fun t _ ↦ ?_,
    fun t ht ↦ ?_⟩, hend⟩
  · rw [hT, he, ← hzero]
    exact hmono.monotone hlog
  · exact (continuous_const.mul (continuous_exp.comp e.symm.continuous)).continuousOn
  · simp [hU0]
  · have h := ((hU t).exp.const_mul R₀).hasDerivWithinAt (s := Ici t)
    refine h.congr_deriv ?_
    rw [heldRate_eq h0 hL (hUmem t (Ico_subset_Icc_self ht)) hR]
    ring
  · positivity
  · exact le_max_right _ _
  · exact max_le hL (hle t ht)

/-- **The shortest time until only resistant cells fill the tolerable size**, among all treatments
that never let the size fall below `L`. -/
theorem isLeast_duration (hg : AntitoneOn g (Ioc 0 K)) (hc : ContinuousOn g (Ioc 0 K))
    (h0 : 0 < R₀) (hR : R₀ ≤ K) (hL : L ≤ K) (hK : 0 < g K) :
    IsLeast {T | ∃ R N, TreatedCourse g K R₀ T R N ∧ (∀ t ∈ Icc 0 T, L ≤ N t) ∧ R T = K}
      (holdTime g L R₀ K) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨R, c, hend⟩ := exists_course_holdTime hg hc h0 hR hL hK
    exact ⟨R, _, c, fun t _ ↦ le_max_left _ _, hend⟩
  · rintro T ⟨R, N, c, hN, hend⟩
    have h := c.holdTime_le hg hc hK hN ⟨c.nonneg, le_rfl⟩
    rwa [hend] at h

/-! ### The two times in closed form -/

/-- Without competition between the cells the size makes no difference. -/
theorem holdTime_const (ρ L R₀ r : ℝ) : holdTime (fun _ ↦ ρ) L R₀ r = log (r / R₀) / ρ := by
  simp [holdTime, div_eq_mul_inv]

/-- Holding at the limit itself gives the longest time. -/
theorem holdTime_self (h0 : 0 < R₀) (hR : R₀ ≤ K) : holdTime g K R₀ K = log (K / R₀) / g K := by
  have h : holdTime g K R₀ K = ∫ _ in (0 : ℝ)..log (K / R₀), (g K)⁻¹ := by
    refine integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (log_nonneg ((one_le_div h0).2 hR))] at hs
    have h1 : R₀ * exp s ≤ K := by
      calc R₀ * exp s ≤ R₀ * exp (log (K / R₀)) := by gcongr; exact hs.2
        _ = K := by rw [exp_log (div_pos (h0.trans_le hR) h0)]; field_simp
    rw [max_eq_left h1]
  rw [h, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  exact (div_eq_mul_inv _ _).symm

/-- Holding at `L` takes two stages: the resistant cells reach `L` at the constant rate `g L`, and
then they grow from `L` to `K` alone. -/
theorem holdTime_eq_add (hg : AntitoneOn g (Ioc 0 K)) (hc : ContinuousOn g (Ioc 0 K))
    (h0 : 0 < R₀) (hRL : R₀ ≤ L) (hL : L ≤ K) (hK : 0 < g K) :
    holdTime g L R₀ K = log (L / R₀) / g L + holdTime g L L K := by
  have hL0 : 0 < L := h0.trans_le hRL
  have hR : R₀ ≤ K := hRL.trans hL
  have hinv : Continuous fun s ↦ (heldRate g K L R₀ s)⁻¹ :=
    (continuous_heldRate hc h0 hR).inv₀ fun s ↦ (hK.trans_le (heldRate_mem hg h0 hR s).1).ne'
  have hlog : log (K / R₀) = log (L / R₀) + log (K / L) := by
    rw [← log_mul (div_pos hL0 h0).ne' (div_pos (hL0.trans_le hL) hL0).ne']
    congr 1
    field_simp
  have h1 : 0 ≤ log (K / L) := log_nonneg ((one_le_div hL0).2 hL)
  have h2 : 0 ≤ log (L / R₀) := log_nonneg ((one_le_div h0).2 hRL)
  have hfirst : heldClock g K L R₀ (log (L / R₀)) = log (L / R₀) / g L := by
    rw [← holdTime_eq_heldClock h0 hL hR ⟨hRL, hL⟩, holdTime_self h0 hRL]
  have hsecond : ∫ s in log (L / R₀)..log (K / R₀), (heldRate g K L R₀ s)⁻¹ =
      holdTime g L L K := by
    have h3 : log (L / R₀) = log (L / R₀) + 0 := (add_zero _).symm
    rw [hlog]
    nth_rewrite 1 [h3]
    rw [← integral_comp_add_left (fun s ↦ (heldRate g K L R₀ s)⁻¹) (log (L / R₀))]
    refine integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le h1] at hs
    rw [heldRate_eq h0 hL ⟨add_nonneg h2 hs.1, by linarith [hs.2]⟩ hR, exp_add,
      exp_log (div_pos hL0 h0), ← mul_assoc, mul_div_cancel₀ L h0.ne']
  rw [holdTime_eq_heldClock h0 hL hR ⟨hR, le_rfl⟩, ← hfirst, ← hsecond, heldClock, heldClock,
    integral_add_adjacent_intervals (hinv.intervalIntegrable _ _) (hinv.intervalIntegrable _ _)]

/-- **If crowding speeds the resistant cells up, holding at the limit is not best.** Here the rate
equals the size. From `1` to `2` the resistant cells alone take longer than a tumour held at `2`. -/
theorem exists_longer_than_holding :
    ∃ R N, TreatedCourse (fun x ↦ x) 2 1 (1 / 2) R N ∧ log (2 / 1) / 2 < 1 / 2 := by
  have hpos : ∀ t ∈ Icc (0 : ℝ) (1 / 2), 0 < 1 - t := fun t ht ↦ by linarith [ht.2]
  refine ⟨fun t ↦ (1 - t)⁻¹, fun t ↦ (1 - t)⁻¹, ⟨by norm_num, ?_, by norm_num, fun t ht ↦ ?_,
    fun t ht ↦ inv_pos.2 (hpos t ht), fun _ _ ↦ le_rfl, fun t ht ↦ ?_⟩, ?_⟩
  · exact (continuousOn_const.sub continuousOn_id).inv₀ fun t ht ↦ (hpos t ht).ne'
  · have h1 := (hpos t (Ico_subset_Icc_self ht)).ne'
    have h2 := (((hasDerivAt_id t).const_sub 1).inv h1).hasDerivWithinAt (s := Ici t)
    refine h2.congr_deriv ?_
    simp only [id]
    field_simp
  · rw [inv_le_comm₀ (hpos t ht) two_pos]
    linarith [ht.2]
  · have := log_two_lt_d9
    norm_num
    linarith

/-! ### Gompertz growth -/

theorem antitoneOn_gompertz (hρ : 0 ≤ ρ) (hM : 0 < M) :
    AntitoneOn (fun x ↦ ρ * log (M / x)) (Ioc 0 K) := by
  intro x hx y hy hxy
  refine mul_le_mul_of_nonneg_left (log_le_log (div_pos hM hy.1) ?_) hρ
  exact div_le_div_of_nonneg_left hM.le hx.1 hxy

theorem continuousOn_gompertz (hM : 0 < M) :
    ContinuousOn (fun x ↦ ρ * log (M / x)) (Ioc 0 K) :=
  continuousOn_const.mul (ContinuousOn.log
    (continuousOn_const.div continuousOn_id fun x (hx : x ∈ Ioc 0 K) ↦ hx.1.ne')
    fun _ hx ↦ (div_pos hM hx.1).ne')

/-- Gompertz growth, held at the limit: the longest time is `x / ρ` with
`x = log (K / R₀) / log (M / K)`. -/
theorem gompertz_longest (hρ : 0 < ρ) (h0 : 0 < R₀) (hR : R₀ ≤ K) (hM : K < M) :
    IsGreatest {T | ∃ R N, TreatedCourse (fun x ↦ ρ * log (M / x)) K R₀ T R N}
      (log (K / R₀) / log (M / K) / ρ) := by
  have hK0 : 0 < K := h0.trans_le hR
  have hlog : 0 < log (M / K) := log_pos ((one_lt_div hK0).2 hM)
  have h := isGreatest_duration (antitoneOn_gompertz (K := K) hρ.le (hK0.trans hM)) h0 hR
    (mul_pos hρ hlog)
  rwa [div_div, mul_comm (log (M / K))]

/-- Gompertz growth when every cell that can be killed is killed at once: the time is
`log (1 + x) / ρ` with `x = log (K / R₀) / log (M / K)`. -/
theorem gompertz_shortest (hρ : 0 < ρ) (h0 : 0 < R₀) (hR : R₀ ≤ K) (hM : K < M) :
    IsLeast {T | ∃ R N, TreatedCourse (fun x ↦ ρ * log (M / x)) K R₀ T R N ∧ R T = K}
      (log (1 + log (K / R₀) / log (M / K)) / ρ) := by
  have hK0 : 0 < K := h0.trans_le hR
  have hM0 : 0 < M := hK0.trans hM
  have hlog : 0 < log (M / K) := log_pos ((one_lt_div hK0).2 hM)
  have hlog' : 0 ≤ log (K / R₀) := log_nonneg ((one_le_div h0).2 hR)
  have hsum : log (M / R₀) = log (K / R₀) + log (M / K) := by
    rw [← log_mul (div_pos hK0 h0).ne' (div_pos hM0 hK0).ne']
    congr 1
    field_simp
  have hval : holdTime (fun x ↦ ρ * log (M / x)) 0 R₀ K =
      log (1 + log (K / R₀) / log (M / K)) / ρ := by
    have h1 : holdTime (fun x ↦ ρ * log (M / x)) 0 R₀ K =
        ∫ s in (0 : ℝ)..log (K / R₀), ρ⁻¹ * (log (M / R₀) - s)⁻¹ := by
      refine integral_congr fun s _ ↦ ?_
      have h2 : 0 < R₀ * exp s := by positivity
      simp only
      rw [max_eq_right h2.le, log_div hM0.ne' h2.ne', log_mul h0.ne' (exp_pos s).ne', log_exp,
        log_div hM0.ne' h0.ne', mul_inv]
      congr 2
      ring
    rw [h1, intervalIntegral.integral_const_mul,
      integral_comp_sub_left (fun x ↦ x⁻¹) (log (M / R₀)), hsum, add_sub_cancel_left, sub_zero,
      integral_inv_of_pos hlog (by linarith), add_div, div_self hlog.ne', add_comm (1 : ℝ)]
    exact (div_eq_inv_mul _ _).symm
  have h := isLeast_duration (L := 0) (antitoneOn_gompertz (K := K) hρ.le hM0)
    (continuousOn_gompertz hM0) h0 hR hK0.le (mul_pos hρ hlog)
  rw [hval] at h
  refine ⟨?_, fun T ⟨R, N, c, hend⟩ ↦ h.2 ⟨R, N, c, fun t ht ↦ ?_, hend⟩⟩
  · obtain ⟨R, N, c, -, hend⟩ := h.1
    exact ⟨R, N, c, hend⟩
  · exact (c.pos t ht).le.trans (c.resistant_le t ht)

/-- Worked example: one resistant cell in ten thousand at the limit, and a limit at a tenth of the
size at which growth stops. Holding at the limit lasts `4 / ρ`, killing all at once `log 5 / ρ`,
which is less than half as long. -/
theorem gompertz_example (hρ : 0 < ρ) (h0 : 0 < R₀) :
    IsGreatest {T | ∃ R N, TreatedCourse (fun x ↦ ρ * log (10 ^ 5 * R₀ / x)) (10 ^ 4 * R₀) R₀ T R N}
        (4 / ρ) ∧
      IsLeast {T | ∃ R N, TreatedCourse (fun x ↦ ρ * log (10 ^ 5 * R₀ / x)) (10 ^ 4 * R₀) R₀ T R N ∧
        R T = 10 ^ 4 * R₀} (log 5 / ρ) ∧ log 5 / ρ < 4 / ρ / 2 := by
  have hx : log (10 ^ 4 * R₀ / R₀) / log (10 ^ 5 * R₀ / (10 ^ 4 * R₀)) = 4 := by
    have h1 : 10 ^ 4 * R₀ / R₀ = (10 : ℝ) ^ 4 := by field_simp
    have h2 : 10 ^ 5 * R₀ / (10 ^ 4 * R₀) = (10 : ℝ) := by field_simp
    rw [h1, h2, log_pow, mul_div_assoc, div_self (log_pos (by norm_num)).ne']
    norm_num
  have h1 := gompertz_longest (K := 10 ^ 4 * R₀) (M := 10 ^ 5 * R₀) hρ h0 (by linarith)
    (by linarith)
  have h2 := gompertz_shortest (K := 10 ^ 4 * R₀) (M := 10 ^ 5 * R₀) hρ h0 (by linarith)
    (by linarith)
  rw [hx] at h1 h2
  rw [show (1 : ℝ) + 4 = 5 by norm_num] at h2
  refine ⟨h1, h2, ?_⟩
  rw [div_right_comm]
  gcongr
  rw [log_lt_iff_lt_exp (by norm_num)]
  have h3 := exp_one_gt_d9
  calc (5 : ℝ) < 2.7 ^ 2 := by norm_num
    _ < exp 1 ^ 2 := by gcongr; linarith
    _ = exp (4 / 2) := by rw [← exp_nat_mul]; norm_num

end CancerLib.Resistance
