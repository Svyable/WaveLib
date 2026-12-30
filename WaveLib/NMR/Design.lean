-- SPDX-License-Identifier: 0BSD
import WaveLib.NMR.Recovery

/-! # Adversarial pulse displacements and bounded-error experiment design

At fixed final time, moving a switching boundary by x changes the signed
integral by twice x with alternating signs. The list is in pulse order.
The terminal bound applies even without refocusing. For diffusion, a separate
model uses blocks of two pulses with exact refocusing at each block boundary.
-/
namespace WaveLib.NMR.Design
noncomputable section

def alternating : List ℝ → ℝ
  | [] => 0
  | x :: xs => x - alternating xs

/-- Signed free evolution up to T. Removing the first pulse reverses
the sign of every subsequent segment. -/
def signedTime (T : ℝ) : List ℝ → ℝ
  | [] => T
  | t :: ts => 2*t - signedTime T ts

theorem perturbation (T : ℝ) (ts es : List ℝ) (hlen : ts.length = es.length) :
    signedTime T (List.zipWith (fun t e => t+e) ts es) - signedTime T ts =
      2 * alternating es := by
  induction ts generalizing es with
  | nil =>
    cases es with
    | nil => simp [signedTime, alternating]
    | cons e es => simp at hlen
  | cons t ts ih =>
    cases es with
    | nil => simp at hlen
    | cons e es =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zipWith, signedTime, alternating]
      linarith [ih es hlen]

def extreme (δ : ℝ) : ℕ → List ℝ
  | 0 => []
  | n + 1 => δ :: extreme (-δ) n

theorem terminal (δ : ℝ) (xs : List ℝ) (h : ∀ x ∈ xs, |x| ≤ δ) :
    |2 * alternating xs| ≤ 2 * xs.length * δ := by
  induction xs with
  | nil => simp [alternating]
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.forall_mem_cons.mp h
    have aux : |2*x - 2*alternating xs| ≤ |2*x| + |2*alternating xs| := by
      simpa using abs_sub_le (2*x) 0 (2*alternating xs)
    rw [abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)] at aux
    rw [alternating, mul_sub, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [ih ht]

theorem extreme_data (n : ℕ) (δ : ℝ) :
    (extreme δ n).length = n ∧ (∀ x ∈ extreme δ n, |x| = |δ|) ∧
      alternating (extreme δ n) = n * δ := by
  induction n generalizing δ with
  | zero => simp [extreme, alternating]
  | succ n ih =>
    obtain ⟨hl, hb, he⟩ := ih (-δ)
    rw [extreme, List.length_cons, hl, List.forall_mem_cons, alternating, he,
      Nat.cast_succ]
    exact ⟨rfl, ⟨rfl, by simpa using hb⟩, by ring⟩

theorem terminal_attained (n : ℕ) (δ : ℝ) (hd : 0 ≤ δ) :
    |2 * alternating (extreme δ n)| = 2 * n * δ := by
  rw [(extreme_data n δ).2.2, abs_of_nonneg (by positivity)]
  ring

/-- For spacing h, displacements within half a gap keep adjacent pulses ordered.
The same box keeps the two boundary pulses inside their half gaps. -/
theorem ordered (h δ x y : ℝ) (hd : δ ≤ h/2) (hx : |x| ≤ δ) (hy : |y| ≤ δ) :
    0 ≤ h/2 + x ∧ 0 ≤ h + y - x ∧ 0 ≤ h/2 - y := by
  obtain ⟨u,v⟩ := abs_le.mp hx
  obtain ⟨w,z⟩ := abs_le.mp hy
  constructor
  · linarith
  · constructor <;> linarith

/-- In a two-pulse block of length 2h the signed final time vanishes iff the
two pulse offsets agree. -/
theorem balanced_pair (h x y : ℝ) :
    h/2 + x - (h + y - x) + (h/2 - y) = 0 ↔ x = y := by
  constructor <;> intro hxy <;> linarith

/-- First and last legs are anchored. The middle leg has midpoint x. -/
def pairEnergy (h x : ℝ) :=
  (h/2+x)^3/3 + (h^3/12 + h*x^2) + (h/2-x)^3/3

theorem pair_identity (h x : ℝ) :
    pairEnergy h x - pairEnergy h 0 = 2*h*x^2 := by
  unfold pairEnergy
  ring

def loss (h : ℝ) (xs : List ℝ) :=
  (xs.map fun x => pairEnergy h x - pairEnergy h 0).sum

theorem pair_bound (h δ : ℝ) (xs : List ℝ) (hh : 0 ≤ h)
    (hx : ∀ x ∈ xs, |x| ≤ δ) :
    loss h xs ≤ xs.length * (2*h*δ^2) := by
  induction xs with
  | nil => simp [loss]
  | cons x xs ih =>
    obtain ⟨u,v⟩ := List.forall_mem_cons.mp hx
    have hs : x^2 ≤ δ^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) u 2
    have hw := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*h by positivity)
    have ht := ih v
    unfold loss at ht ⊢
    rw [List.map_cons, List.sum_cons, pair_identity, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    linarith

theorem pair_attained (n : ℕ) (h δ : ℝ) :
    loss h (List.replicate n δ) = n * (2*h*δ^2) := by
  induction n with
  | zero => simp [loss]
  | succ n ih =>
    unfold loss at ih ⊢
    rw [List.replicate_succ, List.map_cons, List.sum_cons, pair_identity, ih, Nat.cast_succ]
    ring

/-! ## Joint identification
Use normalized time t and weighting b in [0,1]. Write X = T/T₂ and Y = B D
for positive time and weighting caps T and B. A reference and two matched-time
measurements at (0,0), (1,0), (1,1) identify both coefficients. -/

def signal (c X Y t b : ℝ) := c - t*X - b*Y

theorem joint_exact (c T B τ D : ℝ) (ht : 0 < T) (hb : 0 < B) (hp : 0 < τ) :
    let y := signal c (T/τ) (B*D)
    T / (y 0 0 - y 1 0) = τ ∧ (y 1 0 - y 1 1) / B = D := by
  dsimp [signal]
  simp only [zero_mul, one_mul, sub_zero, sub_sub_cancel]
  constructor <;> field_simp <;> ring

theorem joint_error (c X Y u v w ε : ℝ)
    (hu : |u| ≤ ε) (hv : |v| ≤ ε) (hw : |w| ≤ ε) :
    |(signal c X Y 0 0 + u - (signal c X Y 1 0 + v)) - X| ≤ 2*ε ∧
    |(signal c X Y 1 0 + v - (signal c X Y 1 1 + w)) - Y| ≤ 2*ε := by
  obtain ⟨a,b⟩ := abs_le.mp hu
  obtain ⟨d,e⟩ := abs_le.mp hv
  obtain ⟨f,g⟩ := abs_le.mp hw
  unfold signal
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem relaxation_interval (T τ z ε : ℝ) (ht : 0 < T) (hp : 0 < τ)
    (hz : |z - T/τ| ≤ 2*ε) (hl : 0 < z - 2*ε) :
    T / (z + 2*ε) ≤ τ ∧ τ ≤ T / (z - 2*ε) := by
  obtain ⟨a,b⟩ := abs_le.mp hz
  have he := (abs_nonneg _).trans hz
  have hr : 0 < z + 2*ε := by linarith
  constructor
  · rw [div_le_iff₀ hr]
    have hx : T/τ ≤ z + 2*ε := by linarith
    linarith [(div_le_iff₀ hp).mp hx]
  · rw [le_div_iff₀ hl]
    have hx : z - 2*ε ≤ T/τ := by linarith
    linarith [(le_div_iff₀ hp).mp hx]

/-! ## Minimax lower bound
Give the estimator the whole square, including every possible adaptive query.
Two worlds agree everywhere after admissible errors. This also lower bounds
every algorithm using a restriction of the observations. -/

def Fits (f : ℝ → ℝ → ℝ) (ε c X Y : ℝ) : Prop :=
  ∀ t b : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ b → b ≤ 1 →
    |f t b - signal c X Y t b| ≤ ε

theorem indistinguishable (c X Y ε : ℝ) (he : 0 ≤ ε) :
    let f := signal (c+ε) (X+2*ε) Y
    Fits f ε c X Y ∧ Fits f ε (c+2*ε) (X+4*ε) Y := by
  intro f
  constructor <;> intro t b ht ht' _ _ <;> unfold f signal <;>
    rw [abs_le] <;> constructor <;> linarith [mul_nonneg ht he, mul_le_mul_of_nonneg_right ht' he]

theorem diffusion_twins (c X Y ε : ℝ) (he : 0 ≤ ε) :
    let f := signal (c+ε) X (Y+2*ε)
    Fits f ε c X Y ∧ Fits f ε (c+2*ε) X (Y+4*ε) := by
  intro f
  constructor <;> intro t b _ _ hb hb' <;> unfold f signal <;>
    rw [abs_le] <;> constructor <;> linarith [mul_nonneg hb he, mul_le_mul_of_nonneg_right hb' he]

def Guarantees (est : (ℝ → ℝ → ℝ) → ℝ × ℝ) (ε rx ry : ℝ) : Prop :=
  ∀ f c X Y, 0 < X → 0 ≤ Y → Fits f ε c X Y →
    |(est f).1 - X| ≤ rx ∧ |(est f).2 - Y| ≤ ry

def corners (f : ℝ → ℝ → ℝ) : ℝ × ℝ :=
  (f 0 0 - f 1 0, f 1 0 - f 1 1)

theorem upper (ε : ℝ) : Guarantees corners ε (2*ε) (2*ε) := by
  intro f c X Y _ _ h
  have h0 := h 0 0 le_rfl zero_le_one le_rfl zero_le_one
  have h1 := h 1 0 zero_le_one le_rfl le_rfl zero_le_one
  have h2 := h 1 1 zero_le_one le_rfl zero_le_one le_rfl
  simpa [corners, add_sub_cancel] using joint_error c X Y _ _ _ ε h0 h1 h2

theorem lower (est : (ℝ → ℝ → ℝ) → ℝ × ℝ) (ε rx ry : ℝ) (he : 0 ≤ ε)
    (h : Guarantees est ε rx ry) : 2*ε ≤ rx ∧ 2*ε ≤ ry := by
  obtain ⟨a,b⟩ := indistinguishable 0 1 0 ε he
  obtain ⟨d,e⟩ := diffusion_twins 0 1 0 ε he
  constructor
  · have u := (abs_le.mp (h _ _ _ _ zero_lt_one le_rfl a).1).2
    have v := (abs_le.mp (h _ _ _ _ (by linarith) le_rfl b).1).1
    linarith
  · have u := (abs_le.mp (h _ _ _ _ zero_lt_one le_rfl d).2).2
    have v := (abs_le.mp (h _ _ _ _ zero_lt_one (by linarith) e).2).1
    linarith

theorem minimax (ε rx ry : ℝ) (he : 0 ≤ ε) :
    (∃ est, Guarantees est ε rx ry) ↔ 2*ε ≤ rx ∧ 2*ε ≤ ry := by
  constructor
  · rintro ⟨est,h⟩
    exact lower est ε rx ry he h
  · rintro ⟨hx,hy⟩
    refine ⟨corners, ?_⟩
    intro f c X Y hp hn hf
    obtain ⟨a,b⟩ := upper ε f c X Y hp hn hf
    exact ⟨a.trans hx,b.trans hy⟩

/-! ## Minimax in relaxation time itself
A known lower bound L > 0 on X excludes arbitrarily long relaxation.
Center the reciprocal interval instead of inverting the point estimate. -/

def radius (T L ε : ℝ) := (T/L - T/(L+4*ε))/2

def center (T L ε z : ℝ) :=
  let a := max L (z-2*ε)
  (T/a + T/(a+4*ε))/2

theorem center_error (T L ε z X : ℝ) (ht : 0 < T) (hl : 0 < L)
    (he : 0 ≤ ε) (hx : L ≤ X) (hz : |z-X| ≤ 2*ε) :
    |center T L ε z - T/X| ≤ radius T L ε := by
  let a := max L (z-2*ε)
  obtain ⟨u,v⟩ := abs_le.mp hz
  have ha : L ≤ a := le_max_left _ _
  have hax : a ≤ X := max_le hx (by linarith)
  have hxa : X ≤ a+4*ε := by
    have h : z-2*ε ≤ a := le_max_right _ _
    linarith
  have pa := hl.trans_le ha
  have px := hl.trans_le hx
  have lo := div_le_div_of_nonneg_left ht.le px hxa
  have hi := div_le_div_of_nonneg_left ht.le pa hax
  have gap : T/a - T/(a+4*ε) ≤ T/L - T/(L+4*ε) := by
    have eq (b : ℝ) (hb : 0 < b) : T/b - T/(b+4*ε) = (4*T*ε)/(b*(b+4*ε)) := by
      have hp : 0 < b+4*ε := by positivity
      field_simp
      <;> ring
    rw [eq a pa, eq L hl]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul ha (by linarith : L + 4*ε ≤ a + 4*ε) (by positivity) pa.le)
  change |(T/a + T/(a+4*ε))/2 - T/X| ≤ (T/L - T/(L+4*ε))/2
  rw [abs_le]
  constructor <;> linarith

def TimeGuarantee (est : (ℝ → ℝ → ℝ) → ℝ) (T L ε r : ℝ) : Prop :=
  ∀ f c X Y, L ≤ X → 0 ≤ Y → Fits f ε c X Y → |est f - T/X| ≤ r

theorem time_minimax (T L ε r : ℝ) (ht : 0 < T) (hl : 0 < L) (he : 0 ≤ ε) :
    (∃ est, TimeGuarantee est T L ε r) ↔ radius T L ε ≤ r := by
  constructor
  · rintro ⟨est,h⟩
    obtain ⟨a,b⟩ := indistinguishable 0 L 0 ε he
    have u := (abs_le.mp (h _ _ L 0 le_rfl le_rfl a)).1
    have v := (abs_le.mp (h _ _ (L+4*ε) 0 (by linarith) le_rfl b)).2
    unfold radius
    linarith
  · intro hr
    refine ⟨fun f => center T L ε (corners f).1, ?_⟩
    intro f c X Y hx hy hf
    exact (center_error T L ε _ X ht hl he hx
      (upper ε f c X Y (hl.trans_le hx) hy hf).1).trans hr

end
end WaveLib.NMR.Design
