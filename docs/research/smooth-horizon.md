# Smooth histories and sharp future uncertainty

For a signed scalar deviation with an entire zero past, infinite differentiability
does not force the future. The global first-derivative bound L changes that:
at positive horizon h the exact uniform minimax scalar prediction radius is Lh.
Every boundary derivative of the admissible continuations vanishes, and for
each positive e there is a pair of such continuations with endpoint separation
greater than 2Lh−e. The zero prediction attains the optimal guarantee; the
pairwise endpoint lower bound is supremal, not a claim that smooth witnesses
realize both extreme endpoints exactly.

- Native source: [SmoothHorizon.lean](../../WaveLib/Forecasting/SmoothHorizon.lean)
- Focused verified source: [exact commit e382028c](https://github.com/Svyable/WaveLib/blob/e382028c756ac0123fee8d3dbc725eac31abf039/WaveLib/Forecasting/SmoothHorizon.lean)
- [Exact native verification job](https://github.com/Svyable/WaveLib/actions/runs/53231710177/job/164846095003) completed successfully: 7,085 build jobs,
  warning-fatal leaf with autoImplicit disabled, all 19 source declarations and
  six Mathlib donor declarations named and checked against the standard three
  axioms, independent fresh kernel replay. 37,200 exact rational controls check
  transition-width witness arithmetic, not calculus.
- Lean 4.36.0; complete Mathlib closure pinned in [receipts.json](../receipts.json).

The witness is the integral of a classical scaled `Real.smoothTransition`
(Sébastien Gouëzel, Yury Kudryashov's Mathlib source). The mean-value theorem
gives the secant envelope. This is an elementary deterministic measurement
model motivated by the smooth-continuation phenomenon discussed in OpenAI
math family 390; it is not a theorem about Cauchy horizons in general relativity,
not a forecast validation, and not a priority claim. The formal source uses
C∞, not Mathlib's analytic order. Energy, economic and geophysical clients
are prospective until separately compiled against this exact native API.

To independently replay this leaf on the pinned native package:

```sh
lake update
lake exe cache get
lake build +WaveLib.Forecasting.SmoothHorizon
lake env lean -DautoImplicit=false -DwarningAsError=true WaveLib/Forecasting/SmoothHorizon.lean
lake env leanchecker --verbose --fresh WaveLib.Forecasting.SmoothHorizon
```

Full integrated-library CI is distinct from the historical focused receipt.
