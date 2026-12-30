<!-- SPDX-License-Identifier: CC0-1.0 -->
# Five experiments in signal recovery and decision making

[Run the experiments](https://svyable.github.io/WaveLib/programs/) · [Explore the proof inventory](https://svyable.github.io/WaveLib/#catalog) · [Design discussion](https://github.com/Svyable/WaveLib/issues/29)

Start with 32 possible signal levels. A comparator returns one bit. Bisection takes five questions. A bank of comparators fixed in advance needs 31, because every pair of adjacent levels has only one separating threshold. Keep the same 32 states and read their binary coordinates instead. Now both costs are five. The choice of measurement matters as much as the number of states.

The examples below link to Lean modules. The interactive page uses bounded JavaScript examples and rounds some displayed numbers. Theorems about the rational interpreter apply to Lean's exact semantics.

## 1. How many linear measurements identify every sparse signal?

[Power moments](../../WaveLib/Seed/SparseRecovery.lean) · [Try the collision](https://svyable.github.io/WaveLib/programs/#sparse)

In `WaveLib.SparseRecovery` an $s$-sparse real vector of length $N$ has at most $s$ nonzero coordinates. A decoder can depend on the sensor and need not be linear. For a real linear map $A:\mathbb R^N\to\mathbb R^M$, `recovers_iff_kernel` says that exact recovery holds iff its kernel contains no nonzero vector supported on at most $2s$ indices. The difference of two sparse signals realizes every such vector.

`measurement_count_iff` and `moments_recover_iff` give the optimal count and a concrete attaining sensor.

$$
M_{\min}=\min(N,2s), \qquad (Ax)_k=\sum_{i=0}^{N-1} x_i i^k,\quad 0\le k<M.
$$

The zeroth moment includes index zero. On a support of size $r$, vanishing of the first $r$ moments forces the signal to vanish. Multiplying the samples by $i-j$ removes one support point and uses one moment. Conversely the linear restriction to each support of size at most $2s$ must be injective.

For $s=2$ the signals $(1,-3,0,0)$ and $(0,0,-3,1)$ agree at powers 0, 1 and 2. Their third moments differ by 6. This example illustrates the necessity for this sensor. The dimension argument applies to every linear sensor.

For $K\ge0$, `stable_iff_noisy_diameter` equates the restricted inverse bound $\|z\|_2^2\le K\|Az\|_2^2$ on $2s$-sparse differences with the following uniform bound. Whenever $s$-sparse $x,y$ both fit an observation $u$ within **squared** error $\varepsilon$,

$$
\|x-y\|_2^2\le4K\varepsilon .
$$

The midpoint observation proves the converse. Opposite units under the identity sensor attain the factor four. The count result alone gives neither a numerical conditioning estimate nor an efficient decoder.

## 2. How much energy can a Haar threshold discard?

[Dyadic Haar transform](../../WaveLib/Seed/Haar.lean) · [Try a tie at every scale](https://svyable.github.io/WaveLib/programs/#haar)

Each node stores the half-difference of its child means. A block of depth $d$ has $2^d$ ordered samples. Theorems `reconstruct` and `realize` prove the two inverse laws between a block and its root mean plus detail tree. `parseval` splits mean squared error into squared mean error plus squared detail errors, weighted by $2^{-j}$ at distance $j$ from the root.

Drop each detail with $|h|\le\tau$ and keep the mean. For $\tau\ge0$, `compress_bound` and `compress_sharp` prove that at **every prescribed mean** the greatest possible MSE is $d\tau^2$. Put every detail at the threshold to attain it. With input $(4,0,0,-4)$ and $\tau=2$ the output is zero and MSE is 8.

`compress_optimal` also proves this rule minimizes

$$
\operatorname{MSE}(x,y)+\tau^2\,\mathbb E[\text{number of nonzero details on a uniform root-to-leaf path in }y].
$$

The penalty weights coarse details more heavily. A fixed bit budget or a fixed global number of coefficients is a different objective.

## 3. Which families admit unbounded adaptive savings?

[Binary plans](../../WaveLib/Seed/BinaryDesign.lean) · [Reference states](../../WaveLib/Seed/ConflictAnchors.lean) · [Compare both test families](https://svyable.github.io/WaveLib/programs/#design)

The state space may be infinite. Tests are noiseless and binary. Cost means worst-case path length for a tree and number of distinct tests for a fixed design. The requested target may be a statistic instead of full state recovery.

For a pair with different targets write $D(x,y)$ for the set of queries on which its readings differ. A fixed mask succeeds exactly when it hits all such sets. Define a depth-$k$ split recursively. A constant target needs no split. Otherwise choose a query and require both restricted models to split at depth $k-1$.

For a sequence of model classes with common tests and a nonempty target alphabet, `unbounded_iff` gives an exact criterion. For every integer multiplier $c$, some class splits at some depth $k$ **and** every mask of size at most $ck$ misses a conflict. This eliminates the decoder quantifiers. It can still be expensive to evaluate the split recursion.

| Structure | Consequence | Declaration |
| --- | --- | --- |
| Any depth-$k$ plan | At most $2^k-1$ fixed queries | `simulate_fixed` |
| Thresholds on $2^k$ levels | Exactly $k$ adaptive versus $2^k-1$ fixed | `levels_adaptive_iff`, `levels_fixed_iff` |
| $r$ reference states covering all conflicts | At most $rk$ fixed queries | `Anchors.fixed` |
| Binary code containing zero and closed under XOR | No worst-case adaptive gain for coordinate recovery | `xor_no_advantage` |
| Thresholds on $2n$ levels | Exactly $n$ reference states needed | `threshold_anchors_iff` |

A reference set covers conflicts if every $D(x,y)$ contains a conflict set $D(a,b)$ with $a$ a reference state. Fix the tests along each reference state's path. Some test along that path must distinguish $a$ from $b$, hence $x$ from $y$. For binary codes translate a pair to zero and its XOR. For the chain every adjacent pair needs one endpoint represented, and all even levels suffice. A bounded reference count is a sufficient condition for bounded advantage. The general equivalence uses both splitting and missed conflicts.

## 4. What does lossless mean for decisions?

[Decision compression](../../WaveLib/Seed/DecisionCompression.lean) · [MathEconLib adapter](../../integration/DecisionBridge.lean) · [Try merging reports](https://svyable.github.io/WaveLib/programs/#decision)

For deterministic reports $r$ and $s$, `Refines r s` says $r(x)=r(y)$ implies $s(x)=s(y)$. This is equivalent to implementing every binary rule on $s$ from $r$. For nonempty target alphabet it is also equivalent to an exact decoder. The same relation connects `Covers` in the design problem to decision theory.

The adapter builds finite deterministic experiments using [MathEconLib's actual Blackwell module](https://github.com/Svyable/matheconlib/blob/aeb20b405adcb2c4cd15592a401380b142e36958/MathEconLib/Decision/BlackwellGarbling.lean). For finite states and report alphabets with nonempty target alphabet, `refines_iff_garbling`, `value_mono`, `prediction_iff` and `blackwell_iff` connect four tests.

- $r$ refines $s$.
- $s$ is a garbling of $r$.
- Observing $r$ does at least as well as observing $s$ on every finite decision task with nonempty action space. Testing all payoffs on the target alphabet suffices.
- With weight one per state and reward one for correctly predicting $s$, the optimal score from $r$ equals the number of states.

For a compression of the report itself, `compression_iff` tests value equality using the original alphabet as actions. `mask_iff` gives a direct design test. The converse proved here concerns deterministic reports. General stochastic channels need a separate converse.

## 5. Does execution preserve the bound?

[Graph compiler](../../WaveLib/Seed/GraphCompiler.lean) · [Adjust the pole and gain](https://svyable.github.io/WaveLib/programs/#compiler)

A processor has an output expression and a register update, both reading the old register. Scoped wires permit shared expressions. Unbound wires read zero. The interpreter checks stack balance and the result shape. `emit_correct` works for every continuation and both initial stacks, `checked_compile` rules out execution failure on compiler output, and `render_compile` preserves every output and the final register. `render_append` permits arbitrary block boundaries with register carry.

```lean
import WaveLib.Seed.GraphCompiler
open WaveLib.GraphCompiler

#eval render (tick (compile (feedback (-1/2) (3/2)))) [2, 1, -1, 0] 0
-- ([0, 3, 0, -3/2], 1/2)
#print axioms feedback_no_clip
```

This trace deliberately exceeds unit magnitude. For $z_0=0$, $z_{n+1}=az_n+x_n$, $\lvert x_n\rvert\le M$, $\lvert a\rvert<1$, $g\ge0$ and $gM\le1-\lvert a\rvert$, `feedback_no_clip` proves every executed output $gz_n$ lies in $[-1,1]$. The target is WaveLib's rational bytecode interpreter. Floating-point operations, native machine code and analog peaks are outside the claim.

## Reproduce

Run from a clean checkout with the pinned toolchain.

```sh
lake update
lake exe cache get
lake build WaveLib WaveLib.Seed.Regression
node scripts/audit-seed.mjs
lake env leanchecker --verbose --fresh WaveLib
python3 docs/research/check-sparse.py
python3 docs/research/check-haar.py
python3 docs/research/check-design.py
python3 docs/research/check-compiler.py
node --test docs/programs/model.test.mjs
```

The [core workflow](../../.github/workflows/lean.yml) checks the dependency closure and audits the exported declarations. The [adapter workflow](../../.github/workflows/decision-bridge.yml) separately pins the MathEconLib commit, toolchain and source blob, compiles the imported module, audits every adapter declaration and replays its imports from an empty kernel environment. The standard WaveLib build retains its Mathlib dependency alone. The arithmetic scripts give independent finite cross-checks. Only the compiler script invokes the Lean interpreter.
