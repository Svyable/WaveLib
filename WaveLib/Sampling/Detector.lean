/-
SPDX-License-Identifier: 0BSD
-/
module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith

/-!
# Detection with a moving radius

The motivating example is OpenAI, *Newtonian explosions and superlinear escape
in the semiclassical limit* (2026), family 391, Paper V, “Enlarging a window at
a fixed time”. See the [source](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Newtonian-explosions-and-superlinear-escape-in-the-semiclassical-limit-December-29-2026/build/main.tex#L5902-L5955).
There the small parameter tends to zero from above. Here an arbitrary filter
also accommodates discrete experiments and sampled parameter sequences.

We take the two orders of limits as hypotheses on a real detector response.
Continuity and monotonicity in radius are additional explicit assumptions.
We derive the attainable readings for moving windows. We do not import the
Newtonian dynamics or assert a body-count threshold, an effective selector,
or a rate uniform across experiments.
-/

@[expose] public section

open Set Filter Topology

namespace WaveLib.Detector

variable {α : Type*} {l : Filter α} {F : ℝ → α → ℝ} {c : ℝ → ℝ} {s x : ℝ}

/-- At each fixed radius the readings approach a limiting profile. This
profile saturates at `s`, whereas every sufficiently late experiment saturates
at one. The first argument of `F` is the radius. -/
structure Limits (l : Filter α) (F : ℝ → α → ℝ) (c : ℝ → ℝ) (s : ℝ) : Prop where
  fixed : ∀ r, Tendsto (F r) l (𝓝 (c r))
  profile : Tendsto c atTop (𝓝 s)
  full : ∀ᶠ h in l, Tendsto (fun r => F r h) atTop (𝓝 1)
  mono : ∀ᶠ h in l, Monotone (fun r => F r h)

/-- A target can be approximated beyond every fixed radius, to any
prescribed precision, in every sufficiently late experiment. -/
def Attainable (l : Filter α) (F : ℝ → α → ℝ) (x : ℝ) : Prop :=
  ∀ R ε : ℝ, 0 < ε → ∀ᶠ h in l, ∃ r ≥ R, |F r h - x| < ε

/-- A cluster reading needs arbitrary precision arbitrarily late, beyond
every fixed radius. This condition allows sparse success. -/
def Cluster (l : Filter α) (F : ℝ → α → ℝ) (x : ℝ) : Prop :=
  ∀ R ε : ℝ, 0 < ε → ∃ᶠ h in l, ∃ r ≥ R, |F r h - x| < ε

/-- Attainability gives cluster membership on any nontrivial filter. -/
theorem Attainable.cluster [l.NeBot] (ha : Attainable l F x) : Cluster l F x :=
  fun R ε hε => (ha R ε hε).frequently

/-- Every exact calibration to a target above the fixed-window limit must
escape to infinity, even without continuity in the radius. -/
theorem Limits.tendsto_of_exact (D : Limits l F c s) (hs : s < x)
    {ρ : α → ℝ} (he : ∀ᶠ h in l, F (ρ h) h = x) : Tendsto ρ l atTop := by
  refine tendsto_atTop.2 fun R => ?_
  obtain ⟨r, hr, hcr⟩ := ((eventually_ge_atTop R).and
    (D.profile.eventually (eventually_lt_nhds hs))).exists
  filter_upwards [D.mono, (D.fixed r).eventually (eventually_lt_nhds hcr), he]
    with h hm hf hx
  by_contra! hle
  exact hf.not_ge (hx.ge.trans (hm (hle.le.trans hr)))

/-- Every strictly intermediate target has an exact calibration in every
sufficiently late experiment. No continuity in the parameter is needed. -/
theorem Limits.eventually_exact (D : Limits l F c s)
    (hc : ∀ᶠ h in l, Continuous (fun r => F r h)) (hs : s < x) (hx : x < 1) :
    ∀ᶠ h in l, ∃ r, F r h = x := by
  obtain ⟨a, ha⟩ := (D.profile.eventually (eventually_lt_nhds hs)).exists
  filter_upwards [hc, D.full, (D.fixed a).eventually (eventually_lt_nhds ha)]
    with h hcont hfull hlo
  obtain ⟨b, hab, hhi⟩ := ((eventually_ge_atTop a).and
    (hfull.eventually (eventually_gt_nhds hx))).exists
  obtain ⟨r, _, hr⟩ := intermediate_value_Icc hab hcont.continuousOn
    (show x ∈ Icc (F a h) (F b h) from ⟨hlo.le, hhi.le⟩)
  exact ⟨r, hr⟩

/-- Choose a single radius function attaining the target exactly on a tail. -/
theorem Limits.exists_exact (D : Limits l F c s)
    (hc : ∀ᶠ h in l, Continuous (fun r => F r h)) (hs : s < x) (hx : x < 1) :
    ∃ ρ : α → ℝ, Tendsto ρ l atTop ∧ ∀ᶠ h in l, F (ρ h) h = x := by
  classical
  let ρ : α → ℝ := fun h => if e : ∃ r, F r h = x then e.choose else 0
  have he : ∀ᶠ h in l, F (ρ h) h = x := by
    filter_upwards [D.eventually_exact hc hs hx] with h e
    simp only [ρ, dite_eq_left e]
    exact e.choose_spec
  exact ⟨ρ, D.tendsto_of_exact hs he, he⟩

private theorem eventually_near {f : α → ℝ} (hf : Tendsto f l (𝓝 x)) (ε : ℝ)
    (hε : 0 < ε) : ∀ᶠ h in l, |f h - x| < ε := by
  filter_upwards [hf.eventually (eventually_gt_nhds (show x - ε < x by linarith)),
    hf.eventually (eventually_lt_nhds (show x < x + ε by linarith))]
    with h hlo hhi
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- The lower endpoint needs no interpolation. -/
theorem Limits.lower (D : Limits l F c s) : Attainable l F s := by
  intro R ε hε
  obtain ⟨r, hr, hcr⟩ := ((eventually_ge_atTop R).and
    (eventually_near D.profile (ε / 2) (half_pos hε))).exists
  filter_upwards [eventually_near (D.fixed r) (ε / 2) (half_pos hε)]
    with h hf
  refine ⟨r, hr, ?_⟩
  obtain ⟨h1, h2⟩ := abs_lt.mp hf
  obtain ⟨h3, h4⟩ := abs_lt.mp hcr
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- The upper endpoint needs no interpolation either. -/
theorem Limits.upper (D : Limits l F c s) : Attainable l F 1 := by
  intro R ε hε
  filter_upwards [D.full] with h hfull
  obtain ⟨r, hr, hf⟩ := ((eventually_ge_atTop R).and
    (eventually_near hfull ε hε)).exists
  exact ⟨r, hr, hf⟩

/-- A convergent moving-window observation yields an attainable target. -/
theorem attainable_of_tendsto {ρ : α → ℝ} (hr : Tendsto ρ l atTop)
    (hf : Tendsto (fun h => F (ρ h) h) l (𝓝 x)) : Attainable l F x := by
  intro R ε hε
  filter_upwards [tendsto_atTop.1 hr R, eventually_near hf ε hε] with h hR hF
  exact ⟨ρ h, hR, hF⟩

/-- No target can fall outside the two endpoint limits, even for a
discontinuous detector. -/
theorem Limits.cluster_bounds (D : Limits l F c s) (ha : Cluster l F x) :
    x ∈ Icc s 1 := by
  constructor
  · by_contra! hx
    obtain ⟨R, hR⟩ := (D.profile.eventually (eventually_gt_nhds hx)).exists
    let ε := (c R - x) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr hR)
    have ht : x + ε < c R := by dsimp [ε]; linarith
    obtain ⟨h, ⟨r, hr, he⟩, hm, hf⟩ := ((ha R ε hε).and_eventually
      (D.mono.and ((D.fixed R).eventually (eventually_gt_nhds ht)))).exists
    have hle : F R h ≤ F r h := hm hr
    linarith [(abs_lt.mp he).2]
  · by_contra! hx
    obtain ⟨h, ⟨r, _, he⟩, hm, hfull⟩ := ((ha 0 (x - 1) (sub_pos.mpr hx)).and_eventually
      (D.mono.and D.full)).exists
    have hle : F r h ≤ 1 := ge_of_tendsto hfull
      ((eventually_ge_atTop r).mono fun _ hr => hm hr)
    linarith [(abs_lt.mp he).1]

/-- The attainable targets fill the entire interval between the iterated
limits, with no rate hypothesis at either endpoint. -/
theorem Limits.attainable_iff [l.NeBot] (D : Limits l F c s)
    (hc : ∀ᶠ h in l, Continuous (fun r => F r h)) :
    Attainable l F x ↔ x ∈ Icc s 1 := by
  refine ⟨fun h => D.cluster_bounds h.cluster, ?_⟩
  rintro ⟨hs, hx⟩
  rcases hs.eq_or_lt with rfl | hs
  · exact D.lower
  rcases hx.eq_or_lt with rfl | hx
  · exact D.upper
  obtain ⟨ρ, hr, he⟩ := D.exists_exact hc hs hx
  exact attainable_of_tendsto hr (tendsto_const_nhds.congr' (he.mono fun _ h => h.symm))

/-- Every cluster reading is attainable in every sufficiently late
experiment up to an arbitrarily prescribed tolerance. -/
theorem Limits.cluster_iff [l.NeBot] (D : Limits l F c s)
    (hc : ∀ᶠ h in l, Continuous (fun r => F r h)) :
    Cluster l F x ↔ x ∈ Icc s 1 :=
  ⟨D.cluster_bounds, fun h => ((D.attainable_iff hc).2 h).cluster⟩

/-- A single forecast meets a given error bound exactly when it meets the
two endpoint constraints. No continuity of the detector is needed. -/
theorem Limits.uniform_error_iff [l.NeBot] (D : Limits l F c s) (p ε : ℝ) :
    (∀ y, Cluster l F y → |y - p| ≤ ε) ↔ 1 - ε ≤ p ∧ p ≤ s + ε := by
  constructor
  · intro h
    have h1 := abs_le.mp (h 1 D.upper.cluster)
    have h2 := abs_le.mp (h s D.lower.cluster)
    constructor <;> linarith
  · rintro ⟨h1, h2⟩ y hy
    obtain ⟨hlo, hhi⟩ := D.cluster_bounds hy
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The minimax absolute error is half the missing mass. -/
theorem Limits.minimax [l.NeBot] (D : Limits l F c s) :
    IsLeast {ε : ℝ | ∃ p : ℝ, ∀ y, Cluster l F y → |y - p| ≤ ε} ((1 - s) / 2) := by
  constructor
  · exact ⟨(1 + s) / 2, (D.uniform_error_iff _ _).2 ⟨by linarith, by linarith⟩⟩
  · rintro ε ⟨p, hp⟩
    obtain ⟨h1, h2⟩ := (D.uniform_error_iff p ε).1 hp
    linarith

/-- The midpoint is the unique forecast attaining the minimax error. -/
theorem Limits.optimal_iff [l.NeBot] (D : Limits l F c s) (p : ℝ) :
    (∀ y, Cluster l F y → |y - p| ≤ (1 - s) / 2) ↔ p = (1 + s) / 2 := by
  rw [D.uniform_error_iff]
  constructor
  · rintro ⟨h1, h2⟩
    linarith
  · intro h
    constructor <;> linarith

end WaveLib.Detector
