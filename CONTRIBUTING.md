<!-- SPDX-License-Identifier: CC0-1.0 -->
# Contribute to WaveLib

WaveLib uses exact real or complex sample models to build useful, reviewable
DSP mathematics in Lean. Check a proof, explain its engineering assumptions,
or help make an instrument easier to audit. You do not need to be a musician,
an electrical engineer or an experienced Lean user to start.

## 1. Pick a task and check whether someone is doing it

Start at the [live 100-task catalog](https://svyable.github.io/WaveLib/tasks/),
the [proof inventory](https://svyable.github.io/WaveLib/#catalog), or the
[machine-readable seed](docs/tasks.json). Search by W ID or theorem name.

**Open is a receipt status, not an availability claim.** The raw seed keeps
all W001–W100 tasks open. The deployed view overlays verified status only for
an explicitly mapped solution theorem with a current source/dependency-matched
named audit. It does not discover every theorem proving a related result.
A definition audit, source-only theorem, passing numerical example or old
receipt is not a task closure. A merged theorem can still lack that mapping.

Before claiming any task:

1. Read its statement, dependencies and acceptance criteria, then search
   the exact declaration in the source inventory.
2. Check [open pull requests](https://github.com/Svyable/WaveLib/pulls),
   [issues](https://github.com/Svyable/WaveLib/issues) and
   [research branches](https://github.com/Svyable/WaveLib/branches).
   Look for the W ID **and** the mathematical mechanism or theorem name.
   Existing discussions, drafts and merged source may already solve it.
3. Comment on the existing issue or PR if you can extend or help review it.
   If you find no overlap and plan substantial work, open one scoped issue
   (or discussion if enabled) with the W ID, intended theorem, prerequisites
   and one concrete engineering client. Do not generate a claim issue for
   every seed entry. For a small correction, one focused PR is enough.

Known overlap to check: W033's [held FIR draft #4](https://github.com/Svyable/WaveLib/pull/4),
W068's native Fourier solution, recurrence/residual modules, clipping, signed
noise, multipath, overlap-save, and the merged Chain Desk. Do not restart
those proofs merely because a raw seed row says open.

## 2. Choose the right first contribution

These are starting points from the existing catalog, not permanently
reserved or guaranteed-unclaimed jobs. Recheck the live work queue first.

| Path | Suggested starting points | Make it useful |
|---|---|---|
| First Lean proof | [W004](https://svyable.github.io/WaveLib/tasks/#W004) decimation composition; [W080](https://svyable.github.io/WaveLib/tasks/#W080) signed fixed-point decode | Prove the stated identity and one exact edge case. |
| Intermediate | [W005](https://svyable.github.io/WaveLib/tasks/#W005) recovery after zero insertion | Coordinate with W004; show factor 2 and an off-grid zero sample, retain positivity. |
| Advanced | [W069](https://svyable.github.io/WaveLib/tasks/#W069) bin-energy product, then [W070](https://svyable.github.io/WaveLib/tasks/#W070) spectral centroid support | Check the existing DFT/window APIs; demonstrate a single active bin and an empty/zero-spectrum boundary. |
| DSP/engineering professional, no Lean installation | [Silent feedback desk](https://svyable.github.io/WaveLib/), [Window Desk](https://svyable.github.io/WaveLib/windows/), [Chain Desk](https://svyable.github.io/WaveLib/chain/) | Test units, zero amplitude, signed coefficient, boundary equality, and a deliberately out-of-bound setting; report exact inputs and expectations. |
| Review or documentation | [Open PRs](https://github.com/Svyable/WaveLib/pulls) and [current proof inventory](https://svyable.github.io/WaveLib/#catalog) | Reproduce a proof receipt, strengthen a counterexample, check prerequisites, or explain a missing physical assumption. |

Use original synthetic step, impulse, ramp, alternating or analytic sine
samples. Do not upload commercial recordings, protected compositions,
private measurement data or audio you do not have permission to share.
A silent visual trace and exact parameters are enough.

A useful no-install report includes the desk URL, input parameters and
units, what the displayed model predicted, what you observed, whether the
setting is outside the proved domain, and a short reproducible example.
Numerical or browser checks are welcome as checks; they are not proofs of
a universal Lean theorem or certified hardware behavior.

## 3. Reproduce the pinned Lean environment

Install [Elan](https://github.com/leanprover/elan) using its official
instructions. The repository's `lean-toolchain` selects the exact Lean
version; `lakefile.toml` pins Mathlib. Do not silently upgrade either pin.

Fork and clone WaveLib, then start a narrow branch from current main.
For a clean checkout:

```sh
git clone https://github.com/YOUR-GITHUB-NAME/WaveLib.git
cd WaveLib
git switch -c research/w004-decimation
lake update
lake exe cache get
lake build
```

Reuse the native `WaveLib/Seed/` definitions rather than creating a
competing sequence model. Prefer an independently importable theorem
module plus small regression examples. Export the theorem module in
`WaveLib.lean`; keep the theorem's hypotheses explicit. A numerical
example or a proposition stated without proof does not satisfy a proof task.

For the existing W068 example, the following are reproducible reference
commands. Substitute your new module and actual named declarations:

```sh
lake build WaveLib WaveLib.Seed.NativeFourier
lake env lean -DwarningAsError=true WaveLib/Seed/NativeFourier.lean
cat >/tmp/WaveAudit.lean <<'LEAN'
import WaveLib.Seed.NativeFourier
#print axioms WaveLib.Spectrum.idftBin_dftBin
LEAN
lake env lean -DwarningAsError=true /tmp/WaveAudit.lean
lake env leanchecker --fresh WaveLib.Seed.NativeFourier
```

Audit every new named public declaration. Only `propext`,
`Classical.choice` and `Quot.sound` are allowed; a theorem with no
axioms also passes. No placeholders, unchecked native evaluation axioms,
or new axioms. Test the smallest counterexample that breaks a stated
assumption. A full build checks elaboration; fresh independent kernel
replay is a separate gate.

## 4. Test the website or instrument without Lean

For docs-only or practitioner contributions, use Node.js (with the
built-in `node:test` runner), Python 3 and a local browser. These are the
same lightweight checks as the Pages inventory job; no Lean installation
or audio assets are required.

```sh
node --test docs/model.test.mjs docs/catalog.test.mjs docs/tasks.test.mjs
mkdir -p /tmp/wavelib-site
cp -a docs/. /tmp/wavelib-site/
node docs/generate-catalog.mjs . /tmp/wavelib-site/catalog.json "$(git rev-parse HEAD)"
python3 -m http.server 8000 --directory /tmp/wavelib-site
```

Visit http://localhost:8000/tasks/ and verify the catalog filters,
source/receipt links and claim-first guidance. Check the default feedback
desk, negative coefficient, zero amplitude, and one out-of-bound gain.
Use a narrow viewport as well as a desktop window. Do not commit the
generated inventory just to make a source-only declaration appear verified:
the Pages workflow produces it automatically.

## 5. Submit a focused, evidence-backed PR

One mathematical mechanism or closely related proof-and-client batch per
PR. Include:

- W ID or scope link, exact theorem and engineering interpretation.
- Prior art, native API reuse and why overlapping work is not duplicated.
- Explicit mathematical hypotheses, attaining example where relevant,
  and a falsifier/edge test for a missing assumption.
- Lean version, dependency pins, exact head SHA and build, warning-fatal
  compilation, named audit and independent replay output; documentation or
  site checks when touched.
- A clear limitation (for example, exact sampled peaks are not analog
  true peaks or fixed-point hardware verification).
- AI disclosure when substantially assisted. Human review is still needed.

Start a draft if a gate is pending; label it pending rather than verified.
Do not edit another contributor's branch, mark your own review as approval
or reuse a receipt from a changed source/dependency context.

Code and tests must not claim that a floating-point/reference model is an
actual DSP implementation certificate without a proved compiler, sampling
or error bridge. Credit sources and check code licenses before adapting them.
Follow [LibLicense](LIBLICENSE.md): original code 0BSD and original
documentation/data CC0-1.0. Third-party rights remain unaffected.
