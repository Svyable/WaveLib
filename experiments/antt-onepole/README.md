<!-- SPDX-License-Identifier: CC0-1.0 -->
# Experimental second-prover lane

Status: unverified until both AnTT checking and a fresh slow-kernel replay complete. This branch does not change WaveLib's Lean proof or site claims.

**Pinned upstream:** [Anthropic Rattle and AnTT](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56). Native natural-number arithmetic only, no classical axioms requested. The checker build is documented as about 15 minutes / 9 GiB; the full Rattle compiler bootstrap is four to six hours / 32 GiB, and currently targets x86-64 Linux only.

## Meaning of the pilot

Take the exact one-pole coefficient 4/5 and binary nonnegative input samples 0 or 1/10. Use unbounded natural numerators N_n and scale P_n=5^n. Decode y_n=N_n/(10P_n). The recurrence is N_{n+1}=4N_n+5P_n b_n, P_{n+1}=5P_n, b_n∈{0,1}. Thus the natural-number invariant N_n≤5P_n is the exact rational bound y_n≤1/2 if P_n>0. The second sample with constant maximum input has N_2=45 and denominator 250, giving 9/50. This is only a finite-input-alphabet, nonnegative specialization of the original signed rational theorem; the cross-language semantic correspondence is reasoned here, not a proved translator.

## Check

Use the exact pinned upstream source in `.rattle-upstream/` at WaveLib's root, then follow the official build instructions in its antt/README.md. From this directory, with `antt` and `antt-core` built from that source:
```sh
export ANTT_CACHE_DIR=$(mktemp -d)
antt check src
antt-core --allow-native-ext nat --kernel both --show WaveAntt.numerator-bound "$ANTT_CACHE_DIR"
```
Both the local instructions and CI use a fresh empty cache so the exported core terms are available for replay. The second check is not fully independent: it shares software and native-extension trust and the proved kernel was ported from the main kernel. No production guarantee or translation equivalence. See upstream [trusted base](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/README.md#trusted-base), [core checker](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/docs/core-checker.md), and [Rattle threat model](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/THREAT_MODEL.md).

The optional candidate Rattle crate in `rattle-step/` is a machine-integer one-step interface, **not checked** by the AnTT workflow. It limits input scale explicitly to prevent u32 overflow, so it does not implement unbounded natural-time evolution. A future full Rattle proof must close the actual generated goals, use the proved build (not `--unproved` or `proved=False`), and separately prove the source-to-MIR and mathematical rational decoding obligations where applicable. Backend theorems target a model of x86/Linux, not every real processor or floating-point environment. Upstream is a research preview, not maintained, not security audited, and not accepting contributions. No external outreach intended.
