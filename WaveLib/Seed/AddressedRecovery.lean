-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.Seed.AdaptiveRecovery

/-!
# Where adaptation helps

The Fourier bins can be coupled. The first bin records the address of the
only nonzero payload, which has unit modulus. Querying that address after
reading the header suffices. Every fixed design needs all n payload bins
for exact recovery, and the squared loss below this budget is sharp.
-/

@[expose] public noncomputable section
namespace WaveLib.Spectrum.Recovery.Addressed
open scoped Classical

variable {n : ℕ}

/-- Bin zero stores the address. The payload is at its successor. -/
def packet (i : Fin n) (b : ℂ) : Fin (n+1) → ℂ :=
  Fin.cons (i.val : ℂ) (fun j => if j = i then b else 0)

theorem header (i : Fin n) (b : ℂ) : packet i b 0 = (i.val : ℂ) := by
  simp [packet]

theorem payload (i j : Fin n) (b : ℂ) :
    packet i b j.succ = if j = i then b else 0 := by
  simp [packet]

theorem read_payload (i : Fin n) (b : ℂ) : packet i b i.succ = b := by
  rw [payload, ite_eq_left rfl]

/-- Physical samples whose DFT is exactly the packet. -/
def trace (i : Fin n) (b : ℂ) : Fin (n+1) → ℂ := idftBin (packet i b)

theorem spectrum (i : Fin n) (b : ℂ) : dftBin (trace i b) = packet i b :=
  funext fun _ => dftBin_idftBin _ _

/-- The address is an injective complex encoding of a finite index. -/
def address [NeZero n] : ℂ → Fin n :=
  Function.invFun (fun i : Fin n => (i.val : ℂ))

theorem address_correct [NeZero n] (i : Fin n) : address (i.val : ℂ) = i := by
  have h : Function.Injective (fun j : Fin n => (j.val : ℂ)) := by
    intro j k hjk
    change (j.val : ℂ) = (k.val : ℂ) at hjk
    apply Fin.ext
    exact_mod_cast hjk
  exact Function.leftInverse_invFun h i

def interrogate (n : ℕ) [NeZero n] : Policy (n+1) :=
  .query 0 (fun a => .query (address (n := n) a).succ
    (fun b => .finish (trace (address a) b)))

/-- Every noiseless run reads two distinct bins and recovers the trace.
The payload need not have unit magnitude in this direction. -/
theorem adaptive_exact [NeZero n] (i : Fin n) (b : ℂ)
    {s : Finset (Fin (n+1))} {z : Fin (n+1) → ℂ}
    (h : Runs (fun _ => 0) (trace i b) (interrogate n) s z) :
    s.card = 2 ∧ z = trace i b := by
  rw [interrogate] at h
  cases h with
  | @query _ _ a _ _ ha rest =>
    rw [spectrum, header, norm_le_zero_iff, sub_eq_zero] at ha
    subst a
    simp only [address_correct] at rest
    cases rest with
    | @query _ _ v _ _ hv last =>
      rw [spectrum, read_payload, norm_le_zero_iff, sub_eq_zero] at hv
      subst v
      cases last
      have hz : (0 : Fin (n+1)) ∉ ({i.succ} : Finset (Fin (n+1))) := by
        rw [Finset.mem_singleton]
        intro he
        have hv := congrArg Fin.val he
        change 0 = i.val + 1 at hv
        omega
      refine ⟨?_, rfl⟩
      change (insert 0 ({i.succ} : Finset (Fin (n+1)))).card = 2
      rw [Finset.card_insert_of_notMem hz, Finset.card_singleton]

/-- A fixed decoder may use any function of the entries it requests. -/
def Fixed (m : ℕ) (n : ℕ) (C : ℝ) : Prop :=
  ∃ s : Finset (Fin (n+1)), s.card ≤ m ∧
    ∃ D : (Fin (n+1) → ℂ) → Fin (n+1) → ℂ,
      (∀ y y', (∀ k ∈ s, y k = y' k) → D y = D y') ∧
      ∀ i : Fin n, ∀ b : ℂ, ‖b‖ = 1 → loss (trace i b) (D (packet i b)) ≤ C

/-- The set of all payload locations, omitting the header. -/
def slots (n : ℕ) : Finset (Fin (n+1)) :=
  Finset.univ.image Fin.succ

theorem slots_card (n : ℕ) : (slots n).card = n := by
  rw [slots, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro i j hij
  apply Fin.ext
  exact Nat.succ.inj (congrArg Fin.val hij)

theorem missing {s : Finset (Fin (n+1))} (hs : s.card < n) :
    ∃ i : Fin n, i.succ ∉ s := by
  by_contra h
  have hsub : slots n ⊆ s := by
    intro k hk
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
    exact Classical.byContradiction fun hi => h ⟨i,hi⟩
  exact hs.not_ge ((slots_card n).symm.le.trans (Finset.card_le_card hsub))

theorem missed_equal (i : Fin n) (a b : ℂ) (k : Fin (n+1)) (h : k ≠ i.succ) :
    packet i a k = packet i b k := by
  revert h
  refine Fin.cases (by intro; rw [header, header]) (fun j hj => ?_) k
  rw [payload, payload, ite_eq_right (fun e => hj (congrArg Fin.succ e)),
    ite_eq_right (fun e => hj (congrArg Fin.succ e))]

theorem unit_separation (w : ℂ) : 1 ≤ max (binEnergy (1 - w)) (binEnergy (-1 - w)) := by
  have eq : binEnergy (1 - w) + binEnergy (-1 - w) = 2 + 2 * binEnergy w := by
    simp only [binEnergy, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
      Complex.one_re, Complex.one_im]
    ring
  have h1 := le_max_left (binEnergy (1 - w)) (binEnergy (-1 - w))
  have h2 := le_max_right (binEnergy (1 - w)) (binEnergy (-1 - w))
  linarith only [h1, h2, eq, binEnergy_nonneg w]

theorem fixed_lower {m : ℕ} {C : ℝ} (hm : m < n) (h : Fixed m n C) :
    1 / ((n+1 : ℕ) : ℝ) ≤ C := by
  obtain ⟨s,hs,D,hD,ok⟩ := h
  obtain ⟨i,hi⟩ := missing (hs.trans_lt hm)
  let z := D (packet i 1)
  have point (b : ℂ) (hb : ‖b‖ = 1) :
      binEnergy (b - dftBin z i.succ) ≤ ((n+1 : ℕ) : ℝ) * C := by
    have he : D (packet i b) = z :=
      hD _ _ fun k hk => missed_equal i b 1 k (fun e => hi (e ▸ hk))
    have good := ok i b hb
    rw [he] at good
    have scaled := mul_le_mul_of_nonneg_left good (show (0 : ℝ) ≤ ((n+1 : ℕ) : ℝ) from Nat.cast_nonneg _)
    rw [← loss_parseval, spectrum] at scaled
    have one := Finset.single_le_sum (f := fun k => binEnergy (packet i b k - dftBin z k))
      (fun _ _ => binEnergy_nonneg _) (Finset.mem_univ i.succ)
    rw [read_payload] at one
    exact one.trans scaled
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((n+1 : ℕ) : ℝ)), mul_comm C]
  exact (unit_separation _).trans (max_le (point 1 (by simp)) (point (-1) (by simp)))

/-- The header alone leaves one unit-modulus payload of uncertainty. -/
theorem header_error (i : Fin n) (b : ℂ) (hb : ‖b‖ = 1) :
    loss (trace i b) (trace i 0) = 1 / ((n+1 : ℕ) : ℝ) := by
  rw [eq_div_iff (by positivity : ((n+1 : ℕ) : ℝ) ≠ 0), mul_comm,
    ← loss_parseval, spectrum, spectrum, loss, Finset.sum_eq_single i.succ]
  · rw [read_payload, read_payload, sub_zero, binEnergy, hb, one_pow]
  · intro k _ hk
    rw [missed_equal i b 0 k hk, sub_self]
    simp [binEnergy]
  · simp

/-- Below n fixed measurements, all positive budgets have the same optimal loss. -/
theorem fixed_iff [NeZero n] {m : ℕ} (hm : 1 ≤ m) (hlt : m < n) (C : ℝ) :
    Fixed m n C ↔ 1 / ((n+1 : ℕ) : ℝ) ≤ C := by
  refine ⟨fixed_lower hlt, fun h => ?_⟩
  refine ⟨{0}, by simpa using hm, fun y => trace (address (n := n) (y 0)) 0, ?_, ?_⟩
  · intro y y' he
    simp only [he 0 (Finset.mem_singleton_self _)]
  · intro i b hb
    simpa only [header, address_correct, header_error i b hb] using h

/-- Reconstruct the address from the unique nonzero payload location. -/
def unpack (y : Fin (n+1) → ℂ) : Fin (n+1) → ℂ :=
  idftBin (Fin.cons (∑ j : Fin n, if y j.succ = 0 then 0 else (j.val : ℂ))
    (fun j => y j.succ))

theorem unpack_correct (i : Fin n) (b : ℂ) (hb : b ≠ 0) :
    unpack (packet i b) = trace i b := by
  unfold unpack trace
  congr 1
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · rw [Fin.cons_zero, header, Finset.sum_eq_single i]
    · rw [read_payload, ite_eq_right hb]
    · intro j _ hj
      rw [payload, ite_eq_right hj, ite_eq_left rfl]
    · simp
  · rw [Fin.cons_succ]

theorem fixed_exact_iff (m n : ℕ) : Fixed m n 0 ↔ n ≤ m := by
  constructor
  · intro h
    by_contra! hm
    exact (not_lt.mpr (fixed_lower hm h)) (by positivity)
  · intro hm
    refine ⟨slots n, (slots_card n).le.trans hm, unpack, ?_, ?_⟩
    · intro y y' he
      have hv : (fun j : Fin n => y j.succ) = (fun j => y' j.succ) := by
        funext j
        exact he j.succ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
      have hw (j : Fin n) : y j.succ = y' j.succ := congrFun hv j
      simp only [unpack, hw]
    · intro i b hb
      have hn : b ≠ 0 := by intro h; simp [h] at hb
      rw [unpack_correct i b hn]
      exact ((loss_eq_zero_iff _ _).mpr rfl).le

end WaveLib.Spectrum.Recovery.Addressed
