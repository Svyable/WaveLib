-- SPDX-License-Identifier: 0BSD
module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith

/-!
# Repeat a reading only when the readings disagree

Several quantities are read one at a time, and the next step may depend on what came before. A good
reading is off by at most `ε`. A few readings may be wrong, which means off by more, by any amount,
and nobody is told which. How many readings does it take to know every quantity within `C`?

* `exists_plan_two_mul`: read each quantity until `k + 1` of its readings lie within `ε` of some
  value, and report that value. It is within `2 * ε`, and a quantity with `e` wrong readings has
  been read at most `k + 1 + e` times. `exists_reads_ge`: no plan with any finite guarantee does
  better, for any pattern of wrong readings. So a third reader is needed only where two disagree.
* `exists_plan_one_mul` and `two_mul_add_one_le_reads`: for any guarantee below `2 * ε` the saving
  is gone. Every quantity has to be read `2 * k + 1` times, even in a run without a single wrong
  reading, and that many readings give `ε`.
* `tolerance_le`: no number of readings gives less than `ε`.
* `isLeast_total` and `isLeast_total_tight`: when at most `k` readings are wrong in all, `m`
  quantities take `m * (k + 1) + k` readings in the worst case for a guarantee of `2 * ε` or more,
  and `m * (2 * k + 1)` for a guarantee from `ε` up to `2 * ε`.
* `two_mul_add_one_le_of_fixed`: a plan that fixes the number of readings in advance needs
  `2 * k + 1` of each quantity whatever the guarantee.

Voting among `2 * k + 1` copies, and stopping the vote early, are old. For readings with a tolerance
see K. Marzullo, *Tolerating failures of continuous-valued sensors*, ACM TOCS 8 (1990). The shared
count `m * (k + 1) + k` has the form of the count for finding a maximum with `k` wrong comparisons:
B. Ravikumar, K. Ganesan, K. B. Lakshmanan, *On selecting the largest element in spite of erroneous
information*, STACS 1987. On tests with wrong answers see C. Kenyon, A. C. Yao, *On evaluating
boolean functions with unreliable tests*, 1990, and A. Pelc, *Searching games with errors*, 2002.
-/

@[expose] public section

open Finset

namespace WaveLib.Recovery

noncomputable section

variable {ι : Type*} [DecidableEq ι] {ε C : ℝ}

/-- A plan for reading quantities one at a time: stop and report a value for each, or read
quantity `i` once more and go on as the reading says. -/
inductive Plan (ι : Type*) where
  | stop (report : ι → ℝ)
  | read (i : ι) (next : ℝ → Plan ι)

/-- `Run ε x p b n g`: with true values `x`, the plan `p` may end with the report `g` after reading
quantity `i` exactly `n i` times, of which `b i` readings were off by more than `ε`. -/
inductive Run (ε : ℝ) (x : ι → ℝ) : Plan ι → (ι → ℕ) → (ι → ℕ) → (ι → ℝ) → Prop
  | stop (g : ι → ℝ) : Run ε x (.stop g) 0 0 g
  | good {i : ι} {next : ℝ → Plan ι} {a : ℝ} {b n : ι → ℕ} {g : ι → ℝ} (ha : |a - x i| ≤ ε)
      (h : Run ε x (next a) b n g) : Run ε x (.read i next) b (n + Pi.single i 1) g
  | wrong {i : ι} {next : ℝ → Plan ι} {a : ℝ} {b n : ι → ℕ} {g : ι → ℝ} (ha : ε < |a - x i|)
      (h : Run ε x (next a) b n g) :
      Run ε x (.read i next) (b + Pi.single i 1) (n + Pi.single i 1) g

/-- Whenever the numbers of wrong readings are among those in `S`, every reported value is within
`C` of the truth. -/
def Right (ε : ℝ) (S : Set (ι → ℕ)) (C : ℝ) (p : Plan ι) : Prop :=
  ∀ x b n g, Run ε x p b n g → b ∈ S → ∀ i, |g i - x i| ≤ C

theorem Right.mono {S T : Set (ι → ℕ)} {p : Plan ι} {D : ℝ} (h : Right ε S C p) (hT : T ⊆ S)
    (hD : C ≤ D) : Right ε T D p :=
  fun x b n g hr hb i => (h x b n g hr (hT hb) i).trans hD

/-! ## Any plan against readings fixed in advance -/

/-- The number of the first `n` readings in `s` that are wrong for the value `x`. -/
def wrongs (ε : ℝ) (s : ℕ → ℝ) (x : ℝ) (n : ℕ) : ℕ := #{t ∈ range n | ε < |s t - x|}

theorem wrongs_succ (s : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    wrongs ε s x (n + 1) = wrongs ε (fun t => s (t + 1)) x n + if ε < |s 0 - x| then 1 else 0 := by
  simp only [wrongs, card_filter]
  exact sum_range_succ' _ n

theorem wrongs_le (s : ℕ → ℝ) (x : ℝ) (n : ℕ) : wrongs ε s x n ≤ n :=
  (card_filter_le _ _).trans_eq (card_range n)

/-- Fix what each quantity shows at its first, second, … reading. Then the plan takes one path,
whatever the true values are. -/
theorem exists_path (ε : ℝ) (p : Plan ι) (s : ι → ℕ → ℝ) :
    ∃ n g, ∀ x, Run ε x p (fun i => wrongs ε (s i) (x i) (n i)) n g := by
  induction p generalizing s with
  | stop g => exact ⟨0, g, fun x => .stop g⟩
  | read i next ih =>
    obtain ⟨n, g, h⟩ := ih (s i 0) (Function.update s i fun t => s i (t + 1))
    refine ⟨n + Pi.single i 1, g, fun x => ?_⟩
    have key : (fun j => wrongs ε (s j) (x j) ((n + Pi.single i 1 : ι → ℕ) j)) =
        (fun j => wrongs ε (Function.update s i (fun t => s i (t + 1)) j) (x j) (n j)) +
          Pi.single i (if ε < |s i 0 - x i| then 1 else 0) := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp [wrongs_succ]
      · simp [Pi.single_eq_of_ne hj, Function.update_of_ne hj]
    rw [key]
    by_cases ha : ε < |s i 0 - x i|
    · rw [ite_eq_left ha]
      exact .wrong ha (h x)
    · rw [ite_eq_right ha, Pi.single_zero, add_zero]
      exact .good (not_lt.mp ha) (h x)

/-! ## What no plan can avoid -/

/-- **No guarantee beats the tolerance.** -/
theorem tolerance_le [Nonempty ι] {S : Set (ι → ℕ)} (hS : 0 ∈ S) (hε : 0 ≤ ε) {p : Plan ι}
    (hp : Right ε S C p) : ε ≤ C := by
  obtain ⟨n, g, h⟩ := exists_path ε p fun _ _ => 0
  have hz : ∀ v : ℝ, |v| ≤ ε → ∀ i, |g i - v| ≤ C := fun v hv => by
    refine hp (fun _ => v) _ n g (h _) ?_
    convert hS using 1
    funext i
    simp [wrongs, hv]
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h1 := abs_le.mp (hz ε (abs_of_nonneg hε).le i)
  have h2 := abs_le.mp (hz (-ε) (by rw [abs_neg, abs_of_nonneg hε]) i)
  linarith [h1.1, h2.2]

/-- **Below twice the tolerance, agreement does not help.** In some run without a wrong reading
every quantity is read at least `2 * k + 1` times. -/
theorem two_mul_add_one_le_reads {S : Set (ι → ℕ)} {k : ι → ℕ}
    (hS : ∀ i, ∀ e ≤ k i, Pi.single i e ∈ S) (hε : 0 < ε) (hC : C < 2 * ε) {p : Plan ι}
    (hp : Right ε S C p) : ∃ x n g, Run ε x p 0 n g ∧ ∀ i, 2 * k i + 1 ≤ n i := by
  -- The readings swing between `ε` and `-ε` around zero.
  set s : ℕ → ℝ := fun t => if Even t then ε else -ε with hs
  have hs0 : ∀ n, wrongs ε s 0 n = 0 := fun n => by
    rw [wrongs, card_eq_zero, filter_eq_empty_iff]
    intro t _
    by_cases ht : Even t <;> simp [hs, ht, abs_of_pos hε]
  -- For `2 * ε` only the low readings are wrong, and for `-2 * ε` only the high ones.
  have hup : ∀ n, 2 * wrongs ε s (2 * ε) n ≤ n ∧ 2 * wrongs ε s (-(2 * ε)) n ≤ n + 1 := by
    have h1 : ¬ ε < |ε - 2 * ε| := by rw [abs_sub_comm, abs_of_pos] <;> linarith
    have h2 : ε < |-ε - 2 * ε| := by rw [abs_sub_comm, abs_of_pos] <;> linarith
    have h3 : ε < |ε - -(2 * ε)| := by rw [abs_of_pos] <;> linarith
    have h4 : ¬ ε < |-ε - -(2 * ε)| := by rw [abs_of_pos] <;> linarith
    have hcount : ∀ n, wrongs ε s (2 * ε) n = n / 2 ∧ wrongs ε s (-(2 * ε)) n = (n + 1) / 2 := by
      intro n
      induction n with
      | zero => simp [wrongs]
      | succ n ih =>
        have hsplit : ∀ x, wrongs ε s x (n + 1) = wrongs ε s x n + if ε < |s n - x| then 1 else 0 :=
          fun x => by simp only [wrongs, card_filter, sum_range_succ]
        rw [hsplit, hsplit, ih.1, ih.2]
        by_cases hn : Even n
        · have hv : s n = ε := by simp [hs, hn]
          rw [hv, ite_eq_right h1, ite_eq_left h3]
          obtain ⟨r, rfl⟩ := hn
          omega
        · have hv : s n = -ε := by simp [hs, hn]
          rw [hv, ite_eq_left h2, ite_eq_right h4]
          obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp hn
          omega
    exact fun n => by rw [(hcount n).1, (hcount n).2]; omega
  obtain ⟨n, g, h⟩ := exists_path ε p fun _ => s
  refine ⟨0, n, g, ?_, fun i => ?_⟩
  · convert h 0 using 1
    funext i
    exact (hs0 _).symm
  by_contra hi
  have hv : ∀ v : ℝ, wrongs ε s v (n i) ≤ k i → |g i - v| ≤ C := fun v hv => by
    have := hp (Pi.single i v) _ n g (h _) ?_ i
    · rwa [Pi.single_eq_same] at this
    convert hS i _ hv using 1
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [Pi.single_eq_of_ne hj, hs0]
  have hn := hup (n i)
  have h1 := abs_le.mp (hv (2 * ε) (by omega))
  have h2 := abs_le.mp (hv (-(2 * ε)) (by omega))
  linarith [h1.1, h2.2]

/-- **The cost of each wrong reading.** Take any numbers `b` of wrong readings such that the plan
must still be right if quantity `i` had up to `k i` of them. Whatever the guarantee, in some run
with exactly `b` wrong readings quantity `i` is read at least `k i + 1 + b i` times. -/
theorem exists_reads_ge {S : Set (ι → ℕ)} {k b : ι → ℕ} (hε : 0 ≤ ε) (hb : b ≤ k)
    (hS : ∀ i, ∀ e ≤ k i, Function.update b i e ∈ S) (hS' : IsLowerSet S) {p : Plan ι}
    (hp : Right ε S C p) : ∃ x n g, Run ε x p b n g ∧ ∀ i, k i + 1 + b i ≤ n i := by
  -- Quantity `i` shows zero `b i` times and then a far value `v`.
  obtain ⟨v, hv, hvC⟩ : ∃ v : ℝ, ε < v ∧ 2 * C < v :=
    ⟨max ε (2 * C) + 1, by linarith [le_max_left ε (2 * C)], by linarith [le_max_right ε (2 * C)]⟩
  have hv0 : 0 < v := hε.trans_lt hv
  set s : ι → ℕ → ℝ := fun i t => if t < b i then 0 else v with hs
  have hfar : ∀ i n, wrongs ε (s i) v n = min n (b i) := fun i n => by
    have : ({t ∈ range n | ε < |s i t - v|} : Finset ℕ) = range (min n (b i)) := by
      ext t
      by_cases ht : t < b i <;> simp [hs, ht, abs_of_pos hv0, hv, hε.not_gt]
    rw [wrongs, this, card_range]
  have hnear : ∀ i n, wrongs ε (s i) 0 n = n - b i := fun i n => by
    have : ({t ∈ range n | ε < |s i t - 0|} : Finset ℕ) = Ico (b i) n := by
      ext t
      rcases lt_or_ge t (b i) with ht | ht
      · simp [hs, ht, ht.not_ge, hε.not_gt]
      · simp [hs, ht, ht.not_gt, abs_of_pos hv0, hv]
    rw [wrongs, this, Nat.card_Ico]
  obtain ⟨n, g, h⟩ := exists_path ε p s
  have hlow : (fun i => wrongs ε (s i) v (n i)) ≤ b := fun i => by
    change wrongs ε (s i) v (n i) ≤ b i
    rw [hfar]
    exact min_le_right _ _
  have hn : ∀ i, k i + 1 + b i ≤ n i := fun i => by
    by_contra hi
    have h1 := hp _ _ n g (h fun _ => v)
      (hS' hlow (by simpa using hS i (b i) (hb i))) i
    have h2 := hp _ _ n g (h (Function.update (fun _ => v) i 0)) ?_ i
    · rw [Function.update_self] at h2
      have h1 := abs_le.mp h1
      have h2 := abs_le.mp h2
      linarith [h1.1, h2.2]
    refine hS' ?_ (hS i (n i - b i) (by omega))
    intro j
    rcases eq_or_ne j i with rfl | hj
    · simp only [Function.update_self]
      exact (hnear _ _).le
    · simp only [Function.update_of_ne hj]
      exact hlow j
  refine ⟨fun _ => v, n, g, ?_, hn⟩
  convert h fun _ => v using 1
  funext i
  rw [hfar, min_eq_right]
  exact le_of_add_le_right (hn i)

/-- **Numbers of readings fixed in advance save nothing.** If the plan reads quantity `i` the same
number of times in every run, that number is at least `2 * k i + 1`, whatever the guarantee. -/
theorem two_mul_add_one_le_of_fixed {S : Set (ι → ℕ)} {k : ι → ℕ} (hε : 0 ≤ ε)
    (hS : ∀ i, ∀ e ≤ k i, Pi.single i e ∈ S) {p : Plan ι} (hp : Right ε S C p) {r : ι → ℕ}
    (hr : ∀ x b n g, Run ε x p b n g → n = r) (i : ι) : 2 * k i + 1 ≤ r i := by
  -- Only quantity `i` may be wrong here.
  have hT : Right ε {b | b ≤ Pi.single i (k i)} C p := by
    refine fun x b n g h hb => hp x b n g h ?_
    have : b = Pi.single i (b i) := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · rw [Pi.single_eq_same]
      · have := hb j
        rw [Pi.single_eq_of_ne hj] at this ⊢
        exact Nat.le_zero.mp this
    rw [this]
    exact hS i _ (by simpa using hb i)
  have hT' : ∀ j, ∀ e ≤ (Pi.single i (k i) : ι → ℕ) j,
      Function.update (Pi.single i (k i)) j e ∈ {b : ι → ℕ | b ≤ Pi.single i (k i)} := by
    intro j e he l
    rcases eq_or_ne l j with rfl | hl
    · rwa [Function.update_self]
    · rw [Function.update_of_ne hl]
  obtain ⟨x, n, g, h, hn⟩ := exists_reads_ge hε le_rfl hT' (fun a b hab hb => hab.trans hb) hT
  have := hn i
  rw [hr _ _ _ _ h, Pi.single_eq_same] at this
  omega

/-! ## Two plans that reach these numbers -/

/-- Read quantity `i` until the readings so far meet `q`, at most `f` more times, and go on with
the value `pick` makes of them. -/
def readUntil (i : ι) (q : List ℝ → Prop) (pick : List ℝ → ℝ) (next : ℝ → Plan ι) :
    ℕ → List ℝ → Plan ι
  | 0, l => next (pick l)
  | f + 1, l => open Classical in
      if q l then next (pick l) else .read i fun a => readUntil i q pick next f (a :: l)

/-- The number of readings in a list that are off by more than `ε`. -/
def wrongIn (ε x : ℝ) (l : List ℝ) : ℕ := open Classical in l.countP fun a => ε < |a - x|

/-- The number of readings in a list within `ε` of `x`. -/
def near (ε x : ℝ) (l : List ℝ) : ℕ := open Classical in l.countP fun a => |a - x| ≤ ε

theorem near_add_wrongIn (ε x : ℝ) (l : List ℝ) : near ε x l + wrongIn ε x l = l.length := by
  classical
  rw [near, wrongIn, List.length_eq_countP_add_countP (fun a => decide (|a - x| ≤ ε))]
  congr 1
  exact List.countP_congr fun a _ => by simp

theorem near_cons (ε x a : ℝ) (l : List ℝ) :
    near ε x (a :: l) = near ε x l + if |a - x| ≤ ε then 1 else 0 := by
  classical
  simp [near, List.countP_cons]

theorem wrongIn_cons (ε x a : ℝ) (l : List ℝ) :
    wrongIn ε x (a :: l) = wrongIn ε x l + if ε < |a - x| then 1 else 0 := by
  classical
  simp [wrongIn, List.countP_cons]

/-- What a run of `readUntil` looks like: it hands over a list of readings that meets `q` or is
full, and the list was short of `q` one reading earlier. -/
theorem run_readUntil {i : ι} {q : List ℝ → Prop} {pick : List ℝ → ℝ} {next : ℝ → Plan ι}
    {x : ι → ℝ} {f : ℕ} {l : List ℝ} {b n : ι → ℕ} {g : ι → ℝ}
    (h : Run ε x (readUntil i q pick next f l) b n g) :
    ∃ l' b' n', Run ε x (next (pick l')) b' n' g ∧ (q l' ∨ l'.length = l.length + f) ∧
      (l' = l ∨ ∃ a t, l' = a :: t ∧ ¬ q t) ∧ (∀ j ≠ i, b j = b' j ∧ n j = n' j) ∧
      wrongIn ε (x i) l' + b' i = wrongIn ε (x i) l + b i ∧
      l'.length + n' i = l.length + n i := by
  induction f generalizing l b n with
  | zero => exact ⟨l, b, n, h, .inr rfl, .inl rfl, fun _ _ => ⟨rfl, rfl⟩, rfl, rfl⟩
  | succ f ih =>
    rw [readUntil] at h
    by_cases hq : q l
    · rw [ite_eq_left hq] at h
      exact ⟨l, b, n, h, .inl hq, .inl rfl, fun _ _ => ⟨rfl, rfl⟩, rfl, rfl⟩
    rw [ite_eq_right hq] at h
    cases h with
    | @good _ _ a b n _ ha h =>
      obtain ⟨l', b', n', h1, h2, h3, h4, h5, h6⟩ := ih h
      refine ⟨l', b', n', h1, h2.imp_right fun e => ?_, .inr ?_, fun j hj => ?_, ?_, ?_⟩
      · rw [e, List.length_cons]; omega
      · exact h3.elim (fun e => ⟨a, l, e, hq⟩) id
      · simpa [Pi.single_eq_of_ne hj] using h4 j hj
      · rw [h5, wrongIn_cons, ite_eq_right ha.not_gt, add_zero]
      · rw [h6, List.length_cons, Pi.add_apply, Pi.single_eq_same]; omega
    | @wrong _ _ a b n _ ha h =>
      obtain ⟨l', b', n', h1, h2, h3, h4, h5, h6⟩ := ih h
      refine ⟨l', b', n', h1, h2.imp_right fun e => ?_, .inr ?_, fun j hj => ?_, ?_, ?_⟩
      · rw [e, List.length_cons]; omega
      · exact h3.elim (fun e => ⟨a, l, e, hq⟩) id
      · simpa [Pi.single_eq_of_ne hj] using h4 j hj
      · rw [h5, wrongIn_cons, ite_eq_left ha, Pi.add_apply, Pi.single_eq_same]; omega
      · rw [h6, List.length_cons, Pi.add_apply, Pi.single_eq_same]; omega

/-- Treat the quantities in `L` one after the other. -/
def sweep (q : ι → List ℝ → Prop) (pick : ι → List ℝ → ℝ) (f : ι → ℕ) :
    List ι → (ι → ℝ) → Plan ι
  | [], g => .stop g
  | i :: L, g =>
    readUntil i (q i) (pick i) (fun t => sweep q pick f L (Function.update g i t)) (f i) []

/-- After a sweep each quantity in `L` has its own list of readings, as `run_readUntil` says. -/
theorem run_sweep {q : ι → List ℝ → Prop} {pick : ι → List ℝ → ℝ} {f : ι → ℕ} {x : ι → ℝ}
    {L : List ι} (hL : L.Nodup) {g₀ g : ι → ℝ} {b n : ι → ℕ}
    (h : Run ε x (sweep q pick f L g₀) b n g) :
    (∀ i ∉ L, g i = g₀ i ∧ b i = 0 ∧ n i = 0) ∧ ∀ i ∈ L, ∃ l, g i = pick i l ∧
      (q i l ∨ l.length = f i) ∧ (l = [] ∨ ∃ a t, l = a :: t ∧ ¬ q i t) ∧
      wrongIn ε (x i) l = b i ∧ l.length = n i := by
  induction L generalizing g₀ b n with
  | nil =>
    rw [sweep] at h
    cases h
    exact ⟨fun _ _ => ⟨rfl, rfl, rfl⟩, fun i hi => absurd hi List.not_mem_nil⟩
  | cons i L ih =>
    obtain ⟨hi, hL⟩ := List.nodup_cons.mp hL
    rw [sweep] at h
    obtain ⟨l, b', n', h1, h2, h3, h4, h5, h6⟩ := run_readUntil h
    obtain ⟨hout, hin⟩ := ih hL h1
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · obtain ⟨hji, hjL⟩ := not_or.mp (List.mem_cons.not.mp hj)
      obtain ⟨e1, e2, e3⟩ := hout j hjL
      rw [Function.update_of_ne hji] at e1
      exact ⟨e1, (h4 j hji).1.trans e2, (h4 j hji).2.trans e3⟩
    rcases List.mem_cons.mp hj with rfl | hjL
    · obtain ⟨e1, e2, e3⟩ := hout j hi
      rw [Function.update_self] at e1
      refine ⟨l, e1, h2.imp_right fun e => by simpa using e, h3, ?_, ?_⟩
      · simpa [e2, wrongIn] using h5
      · simpa [e3] using h6
    · have hji : j ≠ i := fun e => hi (e ▸ hjL)
      rw [(h4 j hji).1, (h4 j hji).2]
      exact hin j hjL

/-- If more readings lie near `t` than are wrong for `x`, one of them lies near both. -/
theorem exists_near_both {k : ℕ} {t x : ℝ} {l : List ℝ} (h : k + 1 ≤ near ε t l)
    (hw : wrongIn ε x l ≤ k) : ∃ a, |a - t| ≤ ε ∧ |a - x| ≤ ε := by
  classical
  by_contra! hno
  have : near ε t l ≤ wrongIn ε x l := by
    rw [near, wrongIn]
    exact List.countP_mono_left fun a _ ha => by simpa using hno a (by simpa using ha)
  omega

/-- **Repeat until `k + 1` readings agree.** The report is within `2 * ε`, and each wrong reading
costs at most one reading more. -/
theorem exists_plan_two_mul [Fintype ι] (ε : ℝ) (k : ι → ℕ) :
    ∃ p : Plan ι, Right ε {b | b ≤ k} (2 * ε) p ∧
      ∀ x b n g, Run ε x p b n g → b ≤ k → ∀ i, n i ≤ k i + 1 + b i := by
  classical
  set q : ι → List ℝ → Prop := fun i l => ∃ t, k i + 1 ≤ near ε t l with hq
  set pick : ι → List ℝ → ℝ := fun i l => if h : q i l then h.choose else 0 with hpick
  have key : ∀ x b n g, Run ε x (sweep q pick (fun i => 2 * k i + 1) univ.toList 0) b n g →
      b ≤ k → ∀ i, |g i - x i| ≤ 2 * ε ∧ n i ≤ k i + 1 + b i := by
    intro x b n g h hb i
    obtain ⟨l, h1, h2, h3, h4, h5⟩ := (run_sweep (nodup_toList _) h).2 i (by simp)
    have hbi : b i ≤ k i := hb i
    have hsum := near_add_wrongIn ε (x i) l
    have hl : q i l := h2.elim id fun e => ⟨x i, by rw [h4, e] at hsum; omega⟩
    constructor
    · have hc : k i + 1 ≤ near ε (pick i l) l := by
        rw [hpick]
        beta_reduce
        rw [dite_eq_left hl]
        exact hl.choose_spec
      obtain ⟨a, ha, ha'⟩ := exists_near_both hc (h4.trans_le hbi)
      rw [h1]
      have h6 := abs_le.mp ha
      have h7 := abs_le.mp ha'
      exact abs_le.mpr ⟨by linarith [h6.2, h7.1], by linarith [h6.1, h7.2]⟩
    · rcases h3 with rfl | ⟨a, t, rfl, ht⟩
      · rw [← h5, List.length_nil]
        exact Nat.zero_le _
      · have hlt : near ε (x i) t ≤ k i := by
          by_contra hlt
          exact ht ⟨x i, not_le.mp hlt⟩
        rw [near_cons] at hsum
        have : (if |a - x i| ≤ ε then 1 else 0) ≤ 1 := by split_ifs <;> omega
        omega
  exact ⟨_, fun x b n g h hb i => (key x b n g h hb i).1, fun x b n g h hb i =>
    (key x b n g h hb i).2⟩

/-- A list of `2 * k + 1` numbers has a middle one: `k + 1` are at most `t` and `k + 1` at least. -/
theorem exists_middle {k : ℕ} {l : List ℝ} (hl : l.length = 2 * k + 1) :
    ∃ t, k + 1 ≤ l.countP (fun a => decide (a ≤ t)) ∧
      k + 1 ≤ l.countP (fun a => decide (t ≤ a)) := by
  classical
  set T := {a ∈ l.toFinset | k + 1 ≤ l.countP (fun c => decide (c ≤ a))} with hT
  have hne : l.toFinset.Nonempty := by
    rw [List.toFinset_nonempty_iff]
    rintro rfl
    simp at hl
  have hTne : T.Nonempty := by
    refine ⟨l.toFinset.max' hne, mem_filter.mpr ⟨max'_mem _ _, ?_⟩⟩
    rw [List.countP_eq_length.mpr fun a ha => by
      simpa using le_max' _ a (List.mem_toFinset.mpr ha)]
    omega
  refine ⟨T.min' hTne, (mem_filter.mp (min'_mem T hTne)).2, ?_⟩
  by_contra hlt
  set t := T.min' hTne with ht
  have hsum := List.length_eq_countP_add_countP (fun a => decide (t ≤ a)) (l := l)
  have hlow : k + 1 ≤ l.countP (fun a => decide (a < t)) := by
    have : l.countP (fun a => decide (a < t)) = l.countP fun a => ¬ (decide (t ≤ a)) = true :=
      List.countP_congr fun a _ => by simp
    omega
  obtain ⟨a, ha, hat⟩ := List.countP_pos_iff.mp (Nat.succ_pos k |>.trans_le hlow)
  set U := {a ∈ l.toFinset | a < t} with hU
  have hUne : U.Nonempty := ⟨a, mem_filter.mpr ⟨List.mem_toFinset.mpr ha, by simpa using hat⟩⟩
  have hm := mem_filter.mp (max'_mem U hUne)
  have : U.max' hUne ∈ T := by
    refine mem_filter.mpr ⟨hm.1, hlow.trans (List.countP_mono_left fun c hc hct => ?_)⟩
    simpa using le_max' U c (mem_filter.mpr ⟨List.mem_toFinset.mpr hc, by simpa using hct⟩)
  exact absurd (min'_le T _ this) (not_le.mpr hm.2)

/-- **Read `2 * k + 1` times and report the middle reading.** It is within `ε`. -/
theorem exists_plan_one_mul [Fintype ι] (ε : ℝ) (k : ι → ℕ) :
    ∃ p : Plan ι, Right ε {b | b ≤ k} ε p ∧
      ∀ x b n g, Run ε x p b n g → n = fun i => 2 * k i + 1 := by
  classical
  set pick : ι → List ℝ → ℝ := fun i l =>
    if h : l.length = 2 * k i + 1 then (exists_middle h).choose else 0 with hpick
  have key : ∀ x b n g,
      Run ε x (sweep (fun _ _ => False) pick (fun i => 2 * k i + 1) univ.toList 0) b n g →
      ∀ i, n i = 2 * k i + 1 ∧ (b i ≤ k i → |g i - x i| ≤ ε) := by
    intro x b n g h i
    obtain ⟨l, h1, h2, -, h4, h5⟩ := (run_sweep (nodup_toList _) h).2 i (by simp)
    have hl : l.length = 2 * k i + 1 := h2.elim False.elim id
    refine ⟨h5.symm.trans hl, fun hb => ?_⟩
    have hc : k i + 1 ≤ l.countP (fun a => decide (a ≤ pick i l)) ∧
        k i + 1 ≤ l.countP (fun a => decide (pick i l ≤ a)) := by
      rw [hpick]
      beta_reduce
      rw [dite_eq_left hl]
      exact (exists_middle hl).choose_spec
    -- Among `k + 1` readings on either side of the report, one is good.
    have good : ∀ P : ℝ → Bool, k i + 1 ≤ l.countP P → ∃ a, P a ∧ |a - x i| ≤ ε := by
      intro P hP
      by_contra! hno
      have : l.countP P ≤ wrongIn ε (x i) l := by
        rw [wrongIn]
        exact List.countP_mono_left fun a _ ha => by simpa using hno a ha
      omega
    obtain ⟨a, ha, ha'⟩ := good _ hc.1
    obtain ⟨c, hc', hc''⟩ := good _ hc.2
    have h6 := abs_le.mp ha'
    have h7 := abs_le.mp hc''
    have h8 : a ≤ pick i l := by simpa using ha
    have h9 : pick i l ≤ c := by simpa using hc'
    rw [h1]
    exact abs_le.mpr ⟨by linarith [h6.1], by linarith [h7.2]⟩
  exact ⟨_, fun x b n g h hb i => (key x b n g h i).2 (hb i), fun x b n g h =>
    funext fun i => (key x b n g h i).1⟩

/-! ## A shared number of wrong readings -/

/-- The readings show zero until only one quantity is open and has shown zero `k` times. From then
on that quantity shows `v`, and needs `k + 1` readings more. Here `c i` counts the zeros shown by
quantity `i` before the plan `p` starts. -/
theorem exists_long_run [Fintype ι] {v : ℝ} (hε : 0 ≤ ε) (hv : ε < v) (hvC : 2 * C < v) {k : ℕ}
    (p : Plan ι) (c : ι → ℕ) (hc : ∃ i, c i ≤ k)
    (h0 : ∀ b n g, Run ε 0 p b n g → ∑ i, b i ≤ k → ∀ j, |g j| ≤ C)
    (h1 : ∀ i b n g, Run ε (Pi.single i v) p b n g → c i + ∑ j, b j ≤ k → |g i - v| ≤ C) :
    ∃ i b n g, Run ε (Pi.single i v) p b n g ∧ c i + ∑ j, b j ≤ k ∧
      ∑ j, (k + 1 - c j) + k ≤ ∑ j, n j := by
  have hv0 : 0 < v := hε.trans_lt hv
  have absurd_of : ∀ {r : ℝ}, |r| ≤ C → |r - v| ≤ C → False := fun h h' => by
    have h := abs_le.mp h
    have h' := abs_le.mp h'
    linarith [h.2, h'.1]
  have hone : ∀ i : ι, ∑ j, (Pi.single i 1 : ι → ℕ) j = 1 := fun i => by simp
  induction p generalizing c with
  | stop g =>
    obtain ⟨i, hi⟩ := hc
    exact (absurd_of (h0 0 0 g (.stop g) (by simp) i) (h1 i 0 0 g (.stop g) (by simpa))).elim
  | read i next ih =>
    by_cases hnext : ∃ l, (c + Pi.single i 1 : ι → ℕ) l ≤ k
    · -- Show zero and go on.
      obtain ⟨l, b, n, g, h, hb, hn⟩ := ih 0 (c + Pi.single i 1) hnext
        (fun b n g h hb => h0 b _ g (.good (by simpa) h) hb) fun l b n g h hb => by
          rcases eq_or_ne l i with rfl | hl
          · refine h1 l _ _ g (.wrong (by simpa [abs_of_pos hv0]) h) ?_
            simp only [Pi.add_apply, sum_add_distrib, hone, Pi.single_eq_same] at hb ⊢
            omega
          · refine h1 l _ _ g (.good (by simpa [Pi.single_eq_of_ne hl.symm]) h) ?_
            simpa [Pi.single_eq_of_ne hl] using hb
      have hsum : ∑ j, (k + 1 - c j) ≤ ∑ j, (k + 1 - (c + Pi.single i 1 : ι → ℕ) j) + 1 := by
        have : ∑ j, (k + 1 - c j) ≤
            ∑ j, ((k + 1 - (c + Pi.single i 1 : ι → ℕ) j) + (Pi.single i 1 : ι → ℕ) j) :=
          sum_le_sum fun j _ => by rw [Pi.add_apply]; omega
        rwa [sum_add_distrib, hone] at this
      have hlen : ∑ j, (n + Pi.single i 1 : ι → ℕ) j = ∑ j, n j + 1 := by
        simp only [Pi.add_apply, sum_add_distrib, hone]
      rcases eq_or_ne l i with rfl | hl
      · refine ⟨l, _, _, g, .wrong (by simpa [abs_of_pos hv0]) h, ?_, by omega⟩
        simp only [Pi.add_apply, sum_add_distrib, hone, Pi.single_eq_same] at hb ⊢
        omega
      · refine ⟨l, _, _, g, .good (by simpa [Pi.single_eq_of_ne hl.symm]) h, ?_, by omega⟩
        simpa [Pi.single_eq_of_ne hl] using hb
    · -- Only `i` is open, with `k` zeros. It shows `v` from now on.
      push Not at hnext
      have hother : ∀ l ≠ i, k + 1 - c l = 0 := fun l hl => by
        have := hnext l
        rw [Pi.add_apply, Pi.single_eq_of_ne hl] at this
        omega
      have hi : c i = k := by
        obtain ⟨l, hl⟩ := hc
        have hli : l = i := by
          by_contra hli
          have := hother l hli
          omega
        have := hnext i
        rw [Pi.add_apply, Pi.single_eq_same] at this
        subst hli
        omega
      obtain ⟨n, g, h⟩ := exists_path ε (.read i next) fun j _ => (Pi.single i v : ι → ℝ) j
      have hb1 : (fun j => wrongs ε (fun _ => (Pi.single i v : ι → ℝ) j)
          ((Pi.single i v : ι → ℝ) j) (n j)) = 0 := by
        funext j
        simp [wrongs, hε.not_gt]
      have hb0 : (fun j => wrongs ε (fun _ => (Pi.single i v : ι → ℝ) j)
          ((0 : ι → ℝ) j) (n j)) = Pi.single i (n i) := by
        funext j
        rcases eq_or_ne j i with rfl | hj
        · simp [wrongs, abs_of_pos hv0, hv]
        · simp [wrongs, Pi.single_eq_of_ne hj, hε.not_gt]
      have hr := h (Pi.single i v)
      rw [hb1] at hr
      have hz := h 0
      rw [hb0] at hz
      refine ⟨i, 0, n, g, hr, by simp [hi], ?_⟩
      have hni : k + 1 ≤ n i := by
        by_contra hni
        exact absurd_of (h0 _ _ g hz (by simpa using Nat.le_of_lt_succ (not_le.mp hni)) i)
          (h1 i _ _ g hr (by simp [hi]))
      rw [sum_eq_single i (fun l _ hl => hother l hl) (by simp), hi]
      have := single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (mem_univ i)
      omega

omit [DecidableEq ι] in
theorem total_subset [Fintype ι] (k : ℕ) :
    {b : ι → ℕ | ∑ i, b i ≤ k} ⊆ {b | b ≤ fun _ => k} := fun b hb i =>
  (single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hb

/-- **At most `k` wrong readings in all, and a guarantee of `2 * ε` or more.** Then `m` quantities
take `m * (k + 1) + k` readings in the worst case. -/
theorem isLeast_total [Fintype ι] [Nonempty ι] (hε : 0 ≤ ε) (hC : 2 * ε ≤ C) (k : ℕ) :
    IsLeast {N | ∃ p : Plan ι, Right ε {b | ∑ i, b i ≤ k} C p ∧
      ∀ x b n g, Run ε x p b n g → ∑ i, b i ≤ k → ∑ i, n i ≤ N}
      (Fintype.card ι * (k + 1) + k) := by
  constructor
  · obtain ⟨p, hp, hn⟩ := exists_plan_two_mul ε fun _ : ι => k
    refine ⟨p, hp.mono (total_subset k) hC, fun x b n g h hb => ?_⟩
    calc ∑ i, n i ≤ ∑ i, (k + 1 + b i) := sum_le_sum fun i _ => hn x b n g h (total_subset k hb) i
      _ = Fintype.card ι * (k + 1) + ∑ i, b i := by
        rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul]
      _ ≤ _ := by gcongr
  · rintro N ⟨p, hp, hN⟩
    obtain ⟨v, hv, hvC⟩ : ∃ v : ℝ, ε < v ∧ 2 * C < v :=
      ⟨max ε (2 * C) + 1, by linarith [le_max_left ε (2 * C)], by linarith [le_max_right ε (2 * C)]⟩
    obtain ⟨i, b, n, g, h, hb, hn⟩ := exists_long_run hε hv hvC p 0
      ⟨Classical.arbitrary ι, Nat.zero_le k⟩ (fun b n g h hb j => by simpa using hp 0 b n g h hb j)
      fun i b n g h hb => by simpa using hp _ b n g h (by simpa using hb) i
    have := hN _ b n g h (by simpa using hb)
    simp only [Pi.zero_apply, Nat.sub_zero, sum_const, card_univ, smul_eq_mul] at hn
    exact hn.trans this

/-- **The same with a guarantee below `2 * ε`.** Then it takes `m * (2 * k + 1)` readings, as many
as a plan that never looks at the readings on the way. -/
theorem isLeast_total_tight [Fintype ι] (hε : 0 < ε) (h1 : ε ≤ C) (h2 : C < 2 * ε) (k : ℕ) :
    IsLeast {N | ∃ p : Plan ι, Right ε {b | ∑ i, b i ≤ k} C p ∧
      ∀ x b n g, Run ε x p b n g → ∑ i, b i ≤ k → ∑ i, n i ≤ N}
      (Fintype.card ι * (2 * k + 1)) := by
  constructor
  · obtain ⟨p, hp, hn⟩ := exists_plan_one_mul ε fun _ : ι => k
    refine ⟨p, hp.mono (total_subset k) h1, fun x b n g h _ => ?_⟩
    rw [hn x b n g h, sum_const, card_univ, smul_eq_mul]
  · rintro N ⟨p, hp, hN⟩
    obtain ⟨x, n, g, h, hn⟩ := two_mul_add_one_le_reads (k := fun _ => k)
      (fun i e he => by simpa using he) hε h2 hp
    calc Fintype.card ι * (2 * k + 1) = ∑ _i : ι, (2 * k + 1) := by
          rw [sum_const, card_univ, smul_eq_mul]
      _ ≤ ∑ i, n i := sum_le_sum fun i _ => hn i
      _ ≤ N := hN x 0 n g h (by simp)

end

end WaveLib.Recovery
