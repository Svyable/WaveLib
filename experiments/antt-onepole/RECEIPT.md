<!-- SPDX-License-Identifier: CC0-1.0 -->
# Portable AnTT pilot receipt

- Source repository: Svyable/WaveLib
- Exact checked commit: `84201da36a3ddf0d5d698497082c885d02d7f527`
- Source: `experiments/antt-onepole/src/Lib.antt` (unchanged from that commit)
- Upstream checker: anthropics/rattle at `3237c1496bb7566637d2bacf51c67d8c984d4e56`
- Rust toolchain upstream pin: nightly-2026-08-15
- Actual run: https://github.com/Svyable/WaveLib/actions/runs/52344658361/job/161896534256
- Checker + slow core release build: 17m52s
- `antt check src`: 6 accepted declarations, zero rejected, zero holes; 0.48s
- Fresh cache, `antt-core --allow-native-ext nat --kernel both --show WaveAntt.numerator-bound`: both new and proved kernels checked 9 modules / 1280 items. Named theorem 136 dependencies; 7 native-extension answers in its transitive reach; no axioms. Final verdict passed.

## Exact statement

```antt
pub numerator-bound : (input : ℕ → Bool) (n : ℕ) → numerator input n ≤ 5 * scale n
```

The source recurrence uses numerator N, scale P, Boolean inputs 0 or 1, P₀=1, N₀=0, Pₙ₊₁=5Pₙ and Nₙ₊₁=4Nₙ+5Pₙbₙ. Decoding Nₙ/(10Pₙ) gives the nonnegative 4/5 one-pole under inputs 0 or 1/10 and bound 1/2. Native second sample numerator 45 is also checked. This is a mathematical correspondence, not a checked translation to the general signed rational Lean theorem. Both kernels share native arithmetic and software infrastructure. The `nat` extension is explicitly trusted; no axioms are allowed. No Rattle compiler/MIR/x86/actual executable proof, no production assurance. Candidate step contract remains unverified. See upstream exact [core checker](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/docs/core-checker.md) and [threat model](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/THREAT_MODEL.md).

## Source snapshot

```antt
-- SPDX-License-Identifier: 0BSD
-- Experimental independent natural-number model of the rational 4/5 one-pole.
-- Decode sample n as numerator input n / (10 * scale n).
-- input n = false means 0, true means 1/10.
from Prim.Native.Nat use ℕ, suc, zero, ◌+◌, ◌*◌, ◌≤◌
from std.Bool use Bool, false, true
from std.Path use refl, ◌≡◌

abbrev pub scale : ℕ → ℕ
scale zero = 1
scale (suc n) = 5 * scale n

abbrev pub step : Bool → ℕ → ℕ → ℕ
step false y p = 4 * y
step true y p = 4 * y + 5 * p

abbrev pub numerator : (ℕ → Bool) → ℕ → ℕ
numerator input zero = 0
numerator input (suc n) = step (input n) (numerator input n) (scale n)

pub step-bound : (b : Bool) (y p : ℕ) → y ≤ 5 * p → step b y p ≤ 5 * (5 * p)
step-bound false y p h = omega
step-bound true y p h = omega

pub numerator-bound : (input : ℕ → Bool) (n : ℕ) → numerator input n ≤ 5 * scale n
numerator-bound input zero = omega
numerator-bound input (suc n) = step-bound (input n) (numerator input n) (scale n) (numerator-bound input n)

pub reference-two : numerator (λ n. true) 2 ≡ 45
reference-two = refl
```

[Exact checker stdout excerpt](CHECKER-OUTPUT.txt) preserves the full theorem and dependency print, independent of future Actions log retention. This receipt branch is a read-only archive, not a new proof revision.
