-- SPDX-License-Identifier: 0BSD
module

public import WaveLib.OnePole

/-!
# A verified stack compiler for rational sample processors

A graph reads the current input and one feedback register. A shared node
is evaluated once and can feed arbitrarily many uses in its body. Wire
indices count outward from the innermost binding, with zero for an unbound
wire. Output and next-state graphs both read the *old* register.

The target is an executable list of instructions. Its checked entry point
rejects underflow, unbalanced bindings and extra stack values. The proof
covers this interpreter and exact rational arithmetic. It makes no claim
about floating point, emitted native code, hardware or analog peaks.
-/

@[expose] public section

namespace WaveLib.GraphCompiler

/-- Acyclic combinational graph with scoped common subexpressions. -/
inductive Expr where
  | input
  | reg
  | lit (q : ℚ)
  | wire (i : ℕ)
  | plus (a b : Expr)
  | times (a b : Expr)
  | share (node body : Expr)

/-- Mathematical semantics for one sample. -/
def denote (x z : ℚ) : Expr → List ℚ → ℚ
  | .input, _ => x
  | .reg, _ => z
  | .lit q, _ => q
  | .wire i, env => env[i]?.getD 0
  | .plus a b, env => denote x z a env + denote x z b env
  | .times a b, env => denote x z a env * denote x z b env
  | .share node body, env => denote x z body (denote x z node env :: env)

/-- Separate output and feedback assignments for a synchronous update. -/
structure Processor where
  output : Expr
  update : Expr

/-- First component is emitted, second component is retained. -/
def source (p : Processor) (x z : ℚ) : ℚ × ℚ :=
  (denote x z p.output [], denote x z p.update [])

/-- The target has a data stack and a scoped wire stack. -/
inductive Op where
  | readInput
  | readReg
  | push (q : ℚ)
  | fetch (i : ℕ)
  | add
  | mul
  | save
  | release

/-- Execute the instruction list, returning both stacks on success. -/
def execute (x z : ℚ) : List Op → List ℚ → List ℚ → Option (List ℚ × List ℚ)
  | [], env, ds => some (env, ds)
  | .readInput :: k, env, ds => execute x z k env (x :: ds)
  | .readReg :: k, env, ds => execute x z k env (z :: ds)
  | .push q :: k, env, ds => execute x z k env (q :: ds)
  | .fetch i :: k, env, ds => execute x z k env (env[i]?.getD 0 :: ds)
  | .add :: k, env, b :: a :: ds => execute x z k env ((a + b) :: ds)
  | .mul :: k, env, b :: a :: ds => execute x z k env ((a * b) :: ds)
  | .save :: k, env, a :: ds => execute x z k (a :: env) ds
  | .release :: k, _ :: env, ds => execute x z k env ds
  | _, _, _ => none

/-- Continuation-passing emission avoids appending intermediate programs. -/
def emit : Expr → List Op → List Op
  | .input, k => .readInput :: k
  | .reg, k => .readReg :: k
  | .lit q, k => .push q :: k
  | .wire i, k => .fetch i :: k
  | .plus a b, k => emit a (emit b (.add :: k))
  | .times a b, k => emit a (emit b (.mul :: k))
  | .share node body, k => emit node (.save :: emit body (.release :: k))

/-- Instruction count. Each shared node is charged once, plus a save and release. -/
def cost : Expr → ℕ
  | .input => 1
  | .reg => 1
  | .lit _ => 1
  | .wire _ => 1
  | .plus a b => cost a + cost b + 1
  | .times a b => cost a + cost b + 1
  | .share node body => cost node + cost body + 2

theorem emit_length (e : Expr) (k : List Op) :
    (emit e k).length = cost e + k.length := by
  induction e generalizing k with
  | input | reg | lit _ | wire _ => simp only [emit, cost, List.length_cons]; omega
  | plus a b ha hb | times a b ha hb | share a b ha hb =>
    simp only [emit, cost, ha, hb, List.length_cons]
    omega

/-- Arbitrary surrounding stacks and continuation, including one that fails.
The generated code restores the environment and pushes precisely one value. -/
theorem emit_correct (x z : ℚ) (e : Expr) (k : List Op) (env ds : List ℚ) :
    execute x z (emit e k) env ds =
      execute x z k env (denote x z e env :: ds) := by
  induction e generalizing k env ds with
  | input | reg | lit _ | wire _ => rfl
  | plus a b ha hb | times a b ha hb =>
    rw [emit, ha, hb]
    rfl
  | share node body hn hb =>
    rw [emit, hn]
    change execute x z (emit body (.release :: k)) (denote x z node env :: env) ds = _
    rw [hb]
    rfl

/-- Emit a complete tick as a single linear instruction stream. -/
def compile (p : Processor) : List Op := emit p.output (emit p.update [])

theorem compile_length (p : Processor) :
    (compile p).length = cost p.output + cost p.update := by
  rw [compile, emit_length, emit_length, List.length_nil, Nat.add_zero]

/-- Enforce the calling convention before returning the output and next state. -/
def checked (code : List Op) (x z : ℚ) : Option (ℚ × ℚ) :=
  match execute x z code [] [] with
  | some ([], [zNew, out]) => some (out, zNew)
  | _ => none

theorem checked_compile (p : Processor) (x z : ℚ) :
    checked (compile p) x z = some (source p x z) := by
  unfold checked compile
  rw [emit_correct, emit_correct]
  rfl

/-- Total wrapper for stream processing. The fallback is unreachable on compiled graphs. -/
def tick (code : List Op) (x z : ℚ) : ℚ × ℚ := (checked code x z).getD (0, 0)

theorem tick_compile (p : Processor) : tick (compile p) = source p := by
  funext x z
  rw [tick, checked_compile]
  rfl

/-- Process one finite block and return both its samples and its final register. -/
def render (step : ℚ → ℚ → ℚ × ℚ) : List ℚ → ℚ → List ℚ × ℚ
  | [], z => ([], z)
  | x :: xs, z =>
    let a := step x z
    let b := render step xs a.2
    (a.1 :: b.1, b.2)

theorem render_compile (p : Processor) (xs : List ℚ) (z : ℚ) :
    render (tick (compile p)) xs z = render (source p) xs z := by
  rw [tick_compile]

/-- Arbitrary block boundaries are transparent when the register is carried. -/
theorem render_append (step : ℚ → ℚ → ℚ × ℚ) (xs ys : List ℚ) (z : ℚ) :
    render step (xs ++ ys) z =
      let a := render step xs z
      let b := render step ys a.2
      (a.1 ++ b.1, b.2) := by
  induction xs generalizing z with
  | nil => simp [render]
  | cons x xs ih => simp only [List.cons_append, render, ih]

/-- Register before sample n. -/
def registerAt (step : ℚ → ℚ → ℚ × ℚ) (x : ℕ → ℚ) (z : ℚ) : ℕ → ℚ
  | 0 => z
  | n + 1 => (step (x n) (registerAt step x z n)).2

/-- The emitted sample, with the register read before the update. -/
def sample (step : ℚ → ℚ → ℚ × ℚ) (x : ℕ → ℚ) (z : ℚ) (n : ℕ) : ℚ :=
  (step (x n) (registerAt step x z n)).1

theorem sample_compile (p : Processor) (x : ℕ → ℚ) (z : ℚ) (n : ℕ) :
    sample (tick (compile p)) x z n = sample (source p) x z n := by
  rw [tick_compile]

/-- The WaveLib one-pole recurrence with an independent output gain. -/
def feedback (a g : ℚ) : Processor where
  output := .times (.lit g) .reg
  update := .plus (.times (.lit a) .reg) .input

theorem feedback_tick (a g x z : ℚ) :
    tick (compile (feedback a g)) x z = (g * z, a * z + x) := by
  rw [tick_compile]
  rfl

theorem feedback_register (a g : ℚ) (x : ℕ → ℚ) (z : ℚ) (n : ℕ) :
    registerAt (tick (compile (feedback a g))) x z n = onePole a x z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [registerAt, feedback_tick, ih, onePole_succ]

theorem feedback_sample (a g : ℚ) (x : ℕ → ℚ) (z : ℚ) (n : ℕ) :
    sample (tick (compile (feedback a g))) x z n = g * onePole a x z n := by
  rw [sample, feedback_tick, feedback_register]

/-- Reuse WaveLib's invariant certificate directly on the executed register. -/
theorem feedback_invariant {a M B z : ℚ} {x : ℕ → ℚ} (g : ℚ)
    (hx : ∀ n, |x n| ≤ M) (hz : |z| ≤ B) (hstep : |a| * B + M ≤ B) (n : ℕ) :
    |registerAt (tick (compile (feedback a g))) x z n| ≤ B := by
  rw [feedback_register]
  exact abs_onePole_le_of_invariant hx hz hstep n

/-- A no-clipping certificate for the output of the actual instruction stream. -/
theorem feedback_no_clip {a g M : ℚ} {x : ℕ → ℚ} (ha : |a| < 1)
    (hM : 0 ≤ M) (hg : 0 ≤ g) (hx : ∀ n, |x n| ≤ M)
    (hgain : g * M ≤ 1 - |a|) (n : ℕ) :
    |sample (tick (compile (feedback a g))) x 0 n| ≤ 1 := by
  rw [feedback_sample]
  exact scaled_onePole_no_clip ha hM hg hx hgain n

/-! ## Executable regressions -/

/-- Square a shared sum, then use nested bindings to update the register. -/
def sharedDemo : Processor where
  output := .share (.plus .input .reg) (.times (.wire 0) (.wire 0))
  update := .share .input (.share (.times (.wire 0) (.lit 2)) (.plus (.wire 1) (.wire 0)))

theorem shared_example : checked (compile sharedDemo) 2 3 = some (25, 6) := by
  rw [checked_compile]
  norm_num [source, sharedDemo, denote]

example : checked [.add] 1 2 = none := rfl

example : checked [.push 1, .push 2, .push 3] 0 0 = none := rfl

example : checked [.push 1, .save, .push 2, .push 3] 0 0 = none := rfl

-- 0, 3, 0, -3/2 with a final register of 1/2.
#eval render (tick (compile (feedback (-1/2) (3/2)))) [2, 1, -1, 0] 0

end WaveLib.GraphCompiler
