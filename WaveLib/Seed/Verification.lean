/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: 0BSD
Authors: Sven Hardy Benson
-/
module

public import WaveLib.Seed.Sampling

/-!
# Cascades & verification contracts

Exact mathematical signal models. Amplitude variables are real unless the
declaration specifies complex samples, integer codes, or a proposition.
Physical domains are documented; totalized field division does not certify
out-of-domain inputs. These definitions are not hardware guarantees.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace WaveLib.Verification

/-- Universal peak gain contract for equal-unit discrete real signal transformation. -/
def gainContract (T : (ℕ → ℝ) → (ℕ → ℝ)) (gain : ℝ) : Prop :=
  ∀ x B, 0 ≤ B → (∀ n, |x n| ≤ B) → ∀ n, |T x n| ≤ gain * B

/-- Causality from agreement of input prefixes through output sample n. -/
def causalContract (T : (ℕ → ℝ) → (ℕ → ℝ)) : Prop :=
  ∀ x y n, (∀ k ≤ n, x k = y k) → T x n = T y n

/-- Causal zero-padded shift-equivariance contract on a natural-time origin. -/
def timeInvariantContract (T : (ℕ → ℝ) → (ℕ → ℝ)) : Prop :=
  ∀ x d n, T (WaveLib.Sampling.delay d x) n = WaveLib.Sampling.delay d (T x) n

/-- Real linear signal transformer contract (pointwise). -/
def linearContract (T : (ℕ → ℝ) → (ℕ → ℝ)) : Prop :=
  ∀ x y a b n, T (fun k => a*x k+b*y k) n = a*T x n+b*T y n

/-- Serial application of finite list of transformers in listed order. -/
def cascade (stages : List ((ℕ → ℝ) → (ℕ → ℝ))) (x : ℕ → ℝ) : ℕ → ℝ :=
  stages.foldl (fun y stage => stage y) x

/-- Product of certified nonnegative peak gains across a serial pipeline. -/
def cascadeBudget (gains : List ℝ) : ℝ :=
  gains.prod

/-- Total serial latency in samples for aligned fixed delays. -/
def latencyBudget (latencies : List ℕ) : ℕ :=
  latencies.sum

/-- Uniform additive amplitude-error contract for all input sequences. -/
def errorContract (reference candidate : (ℕ → ℝ) → (ℕ → ℝ)) (ε : ℝ) : Prop :=
  ∀ x n, |candidate x n - reference x n| ≤ ε

/-- Uniform peak Lipschitz gain for input perturbations (not merely zero-input gain). -/
def lipschitzContract (T : (ℕ → ℝ) → (ℕ → ℝ)) (gain : ℝ) : Prop :=
  ∀ x y Δ, 0 ≤ Δ → (∀ n, |x n-y n| ≤ Δ) → ∀ n, |T x n-T y n| ≤ gain * Δ

/-- Universal end-to-end peak safety for explicitly modeled exact samples. -/
def safePipeline (stages : List ((ℕ → ℝ) → (ℕ → ℝ))) (inputLimit outputLimit : ℝ) : Prop :=
  ∀ x, (∀ n, |x n| ≤ inputLimit) → ∀ n, |cascade stages x n| ≤ outputLimit

end WaveLib.Verification
