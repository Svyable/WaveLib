-- SPDX-License-Identifier: 0BSD
import WaveLib.NMR.Design

/-! # Sharp local bounds for globally refocused pulse trains

The walk endpoints u and v are consecutive signed displacement sums.
The alternating sign s records pulse parity. A telescoping correction
allows the cubic contribution to be charged to the unused step length.
-/
namespace WaveLib.NMR.Edge
noncomputable section

def cost (a e s u v : ℝ) := 2*(a*(u+v)^2+s*(u+v)*(e^2-(v-u)^2))

/-- Away from the middle, the endpoint nearer a boundary controls the edge. -/
theorem edge (a e s k u v : ℝ) (he : 0 ≤ e) (ha : e ≤ a) (hs : |s| = 1)
    (hu : |u| ≤ k) (hd : |v-u| ≤ e) :
    cost a e s u v ≤ 2*a*(2*k+e)^2 := by
  have hz : |u+v| ≤ 2*k + |v-u| := by
    obtain ⟨ul, ur⟩ := abs_le.mp hu
    obtain ⟨dl, dr⟩ := abs_le.mp (le_refl |v-u|)
    rw [abs_le]
    constructor <;> linarith
  have hmax : |u+v| ≤ 2*k+e := by linarith
  have hsign : s*(u+v) ≤ |u+v| := by
    simpa only [abs_mul, hs, one_mul] using le_abs_self (s*(u+v))
  have hsq : (v-u)^2 ≤ e^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2
  have hprod : |u+v| * (e+|v-u|) ≤ a * (2*k+e+|u+v|) := by
    calc
      _ ≤ |u+v| * (a+a) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = a * (|u+v|+|u+v|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (he.trans ha)
  have hgap : e-|v-u| ≤ 2*k+e-|u+v| := by linarith
  have hn : 0 ≤ 2*k+e+|u+v| := by linarith [abs_nonneg (u+v)]
  have h := mul_le_mul hprod hgap (sub_nonneg.mpr hd) (mul_nonneg (he.trans ha) hn)
  unfold cost
  calc
    _ ≤ 2*(a*(u+v)^2 + |u+v| *(e^2-(v-u)^2)) := by
      linarith only [mul_le_mul_of_nonneg_right hsign (sub_nonneg.mpr hsq)]
    _ ≤ _ := by
      rw [← sq_abs (u+v), ← sq_abs (v-u)]
      linarith only [h]

/-- For an odd train, both endpoints of the middle edge have the same bound. -/
theorem middle (a e s k u v : ℝ) (he : 0 ≤ e) (ha : e ≤ a) (hs : |s| = 1)
    (hu : |u| ≤ k) (hv : |v| ≤ k) (hd : |v-u| ≤ e) :
    cost a e s u v ≤ 2*a*(2*k)^2+4*k*e^2 := by
  have hz : |u+v| ≤ 2*k := by linarith [abs_add_le u v]
  have hsign : s*(u+v) ≤ 2*k := by
    apply le_trans _ hz
    simpa only [abs_mul, hs, one_mul] using le_abs_self (s*(u+v))
  have hsq : (v-u)^2 ≤ e^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2
  have hmain : (u+v)^2 ≤ (2*k)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hz 2
  have hrem : e^2-(v-u)^2 ≤ e^2 := sub_le_self _ (sq_nonneg _)
  have h := mul_le_mul hsign hrem (sub_nonneg.mpr hsq) ((abs_nonneg _).trans hz)
  unfold cost
  linarith only [h, mul_le_mul_of_nonneg_left hmain (he.trans ha)]

/-- Worst excess for n remaining edges, with endpoint magnitude at most k. -/
def bound (a e k : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 2*a*(2*k)^2 + 4*k*e^2
  | n + 2 => 4*a*(2*k+e)^2 + bound a e (k+e) n

theorem even_aux (a e k : ℝ) (m : ℕ) :
    bound a e k (2*m) = 4*a*(4*(m:ℝ)*k^2 + 4*(m:ℝ)^2*k*e +
      (m:ℝ)*(4*(m:ℝ)^2 - 1)*e^2/3) := by
  induction m generalizing k with
  | zero => norm_num [bound]
  | succ m ih =>
    rw [show 2*(m+1) = 2*m + 2 by omega, bound, ih (k+e)]
    push_cast
    ring

theorem middle_aux (a e k : ℝ) (m : ℕ) :
    bound a e k (2*m + 1) = bound a e k (2*m) +
      2*a*(2*(k+m*e))^2 + 4*(k+m*e)*e^2 := by
  induction m generalizing k with
  | zero => norm_num [bound]
  | succ m ih =>
    rw [show 2*(m+1)+1 = (2*m+1)+2 by omega, show 2*(m+1) = 2*m+2 by omega]
    simp only [bound, ih (k+e)]
    push_cast
    ring

/-- In even length the two halves meet at a walk vertex. -/
theorem even_closed (a e : ℝ) (m : ℕ) :
    bound a e 0 (2*m) = 2*a*(2*(m:ℝ))*((2*(m:ℝ))^2-1)*e^2/3 := by
  rw [even_aux]
  ring

/-- In odd length the single middle edge costs a parity correction. -/
theorem odd_closed (a e : ℝ) (m : ℕ) :
    bound a e 0 (2*m+1) = 2*a*(2*(m:ℝ)+1)*((2*(m:ℝ)+1)^2-1)*e^2/3 -
      2*(2*(m:ℝ))*(a-e)*e^2 := by
  rw [middle_aux, even_closed]
  ring

end
end WaveLib.NMR.Edge
