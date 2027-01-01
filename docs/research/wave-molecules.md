# WaveLib original molecules — 100 proposed targets

Native source revision [`04fcbd6f9b7675c4abf537b453a7a9e771b7eb74`](https://github.com/Svyable/WaveLib/tree/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74). The [machine-readable ledger](wave-molecules.json) records all 100 stable IDs, each with two exact native declaration headers and blob pins, stated premises, proposed claim, falsifier, and existing desk consumer.

**100 proposed · 0 verified.** The existing seed tasks W001–W100 and the separate ATC-W paper-inspired cohort are not counted here. These are original combinations to investigate in this program, not claims of mathematical priority. No new theorem or physical performance claim is being made.

Open/draft PRs checked at the source snapshot: #4 (FIR peak), #31 and #35 (CPMG/joint recovery/mixtures), #40 (periodic mean), #41 (geometric clock), #42 (expanding detector). Keep these heads and the held odd-replicate design independent. Paper-port owner coordinated exact overlap: general spectral convolution and orthogonal projection may supply dependencies for narrower native consumers; no duplicate theorem counts.

## First ten to investigate

### MOL-W008: Bias-corrected rail loss

Given finite nonempty x and clipped c, best constant correction to c in squared loss equals mean(x−c); exact residual energy is centeredEnergy(x−c).

**Native prerequisites:** [`loss_exact`](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/ClipRound.lean) · [`optimal_offset_iff`](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/Seed/EnergyBounds.lean).

**Proof obligation:** Define r_i=x_i−clip_L(x_i). Compare Σ(r_i−c)² against c=mean(r) using native offset_loss; prove translated reconstruction exact iff centeredEnergy r=0. Add c=2 for x=(3,3), L=1; explicitly separate software correction from requiring corrected values to remain inside rail.

**Dropped-premise control:** x=(3,3),L=1: uncorrected error 8, corrected zero; correction may exceed physical rail.

**Potential client:** [docs/clip/index.html](../clip/index.html).

### MOL-W011: Sharp FIR timing transfer

For bounded-slew sequence S per tick and common time offset Δ at sampling period T>0, FIR evaluated on linear holds differs by ≤tapBudget(h)·S|Δ|/T at settled indices (all lags valid). One tap and ramp attain.

**Native prerequisites:** [`tapOutput_slew_bound`](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/FIR/Slew.lean) · [`linearHold_clock_bound`](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/Sampling/Slew.lean).

**Proof obligation:** Define H_x at fractional time using native linearHold and restrict to valid settled lag indices. Show H_{x}(j+α)−H_x(j+β) bound across clock intervals via linearHold_global_difference, then sum |h_j| times S|Δ|/T. For one nonzero tap and unbounded ramp equality; finite rail needs a sufficiently long local ramp.

**Dropped-premise control:** Independent per-tap clock offsets no longer cancel even for zero DC.

**Potential client:** [docs/chain/index.html](../chain/index.html).

### MOL-W021: Window normalization exact noise factor

For N>0, nonzero coherent gain g, real window w and noise x, DFT of normalized windowed x has energy NΣ|w_i x_i/g|²; exact worst under Σ|x|²≤E is N E max_i(w_i/g)².

**Native prerequisites:** [`coherentGain_normalize`](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/Seed/WindowBounds.lean) · [`dftBin_energy`](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/Seed/NativeFourier.lean).

**Proof obligation:** At N>0 and g=coherentGain w≠0, extend real error to ℂ, apply dftBin_energy to (w/g)·e. Use finite max over |w_i/g|², derive exact sup by mass √E at maximizing index; E=0 gives zero. Explicit Hann N=2 rejects normalization.

**Dropped-premise control:** Hann g=0 at N=2: normalization invalid.

**Potential client:** [docs/recovery/index.html](../recovery/index.html).

### MOL-W032: Haar best-k exact pruning

Under ≤k retained detail nodes, minimizing native Haar MSE with free mean keeps k largest depth-weighted squared details 2^(−depth)·detail² (ties arbitrary); prove swap certificate and reconstruct.

**Native prerequisites:** [`energy_split`](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/Seed/Haar.lean) · [`compress_mse`](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/Seed/Haar.lean).

**Proof obligation:** Enumerate detail nodes with depth and weight 2^(−depth), prove detailEnergy equals finite weighted sum. For k≤#nodes, exchange unselected larger weighted square with selected smaller one; reconstruction preserves mean. Return all optimal sets, including equal weighted scores and k=0/full.

**Dropped-premise control:** A deep detail of equal magnitude has smaller weighted energy; raw-magnitude ranking may select wrong nodes.

**Potential client:** [docs/recovery/index.html](../recovery/index.html).

### MOL-W050: Gain and intercept uncertainty ellipse

With E-bounded errors and a feasible affine data trace, exact compatibility ellipse in (g,b) centered at LS fit: centeredEnergy(y)(g−ĝ)²+N(b−mean x+g mean y)²≤E−minLoss. Empty if RHS<0.

**Native prerequisites:** [`loss_split`](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/Seed/AffineRecovery.lean) · [`gain_penalty`](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/Seed/AffineRecovery.lean).

**Proof obligation:** Use native loss_identity at nonconstant y,N>0. Re-express offset x y g as mean(x)−g·mean(y); compatibility with observation equation and total squared error E iff residual loss ≤E. Derive joint ellipse and empty case; exhibit point obeying separate coordinate bounds yet failing ellipse.

**Dropped-premise control:** Independent rectangular error bars include incompatible corners.

**Potential client:** [docs/recovery/index.html](../recovery/index.html).

### MOL-W060: NMR two-level robust feasibility interval

For fixed ordered b and bounded independent log errors, compatibility interval for D is estimate±(ε1+ε2)/Δb intersect D≥0, attained by explicit residuals and intercept. Positivity truncation can shrink radius.

**Native prerequisites:** [`error_identity`](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/NMR/Recovery.lean) · [`radius_lower`](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/Seed/DriftRecovery.lean).

**Proof obligation:** Use native estimate identity for b1>b2, no assumed prior distribution. For given readings y1,y2, interval D∈[(y2−y1−ε1−ε2)/Δb,(y2−y1+ε1+ε2)/Δb]∩[0,∞). Derive exact suff via intersection of two intercept intervals, choose any common intercept; test ε_i=0 and empty interval.

**Dropped-premise control:** Unconstrained interval has negative endpoint even when physical D≥0.

**Potential client:** [docs/nmr/index.html](../nmr/index.html).

### MOL-W061: Adaptive calibration with corrupted one-bit readings

For finite live Θ, exact target and at most e adversarial bit flips among fixed queries, decoder exists iff every distinct-target pair has Hamming distance>2e. Use ambiguous-ball collision and allocation of flips.

**Native prerequisites:** [`splits_iff`](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/Seed/BinaryDesign.lean) · [`fixed_decoder_iff`](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/Seed/DecisionCompression.lean).

**Proof obligation:** Finite queries s with binary observation vectors. Under ≤e corrupted bits, prove two Hamming balls intersect iff distance≤2e by partition of differing coordinates, then decoder iff all unequal-target state pairs separated by >2e. Finite construction; no stochastic flip assumption.

**Dropped-premise control:** Distance2e admits shared corrupted report.

**Potential client:** [docs/programs/index.html](../programs/index.html).

### MOL-W075: Pruning after an exact suffix merge

When two states have identical all-suffix response at remaining horizon h, keep one if both realizable; exact objective set preserved, then dominance trim safe. Need same future input alphabet.

**Native prerequisites:** [`refine_iff`](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/MinimalWindows.lean) · [`trim_sound`](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/OnlineWindows.lean).

**Proof obligation:** Use fixed horizon h and identical suffix-response functions. Prove quotient representative preserves attainable objective set by explicit suffix witness, then compose with Covers dominance at verified incumbent. Test equal current output but distinct next-cell responses; reject merging these at h=1.

**Dropped-premise control:** Equal current output at h=0 does not guarantee h=1 equality.

**Potential client:** [docs/windows/index.html](../windows/index.html).

### MOL-W081: Exact finite-horizon residual envelope

Real recurrence error e_{n+1}=a e_n+r_n, |r_n|≤M, |e0|≤B: exact worst |a|^n B+MΣ_{j<n}|a|^j, attain sign-aligned residual and initial; no asymptotic stability needed.

**Native prerequisites:** [`trace_error`](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/Seed/Residual.lean) · [`abs_onePole_le_of_invariant`](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/OnePole.lean).

**Proof obligation:** Unroll native real residual recurrence to exact e_n=a^n e0+Σ_{j<n}a^(n−1−j)r_j. Triangle gives finite envelope, choose independent e0/residual signs matching each coefficient at n; include a=0, |a|=1, negative a and n=0. No infinite-series stability assumption; rational case cross-check.

**Dropped-premise control:** Infinite geometric formula invalid at |a|=1; finite sum still valid.

**Potential client:** [docs/chain/index.html](../chain/index.html).

### MOL-W095: Lag grouping under slew constraints

Convert supplied finite delayed multipath to dense tap vector over max lag+1 (zero absent taps), then use native lag polytope for exact bounded-slew peak. Equal-lag combine before LP.

**Native prerequisites:** [`multipath_grouped`](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/Multipath.lean) · [`lagLP_attains`](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/FIR/Slew.lean).

**Proof obligation:** For arbitrary finite lags, let K=maxLag+1 (empty case zero); set dense coefficient at each lag to gainAtDelay. Use grouped equivalence, native lagObjective/realizeLags to transport exact compact maximum under amplitude B and slew S, including startup. Test opposite same lag cancel and d>n startup.

**Dropped-premise control:** Path-wise independent sign alignment can be unrealizable under common slew.

**Potential client:** [docs/echo/index.html](../echo/index.html).

## All 100 target IDs

### Clipping, energy and headroom

- MOL-W001 — Rail-error exact finite budget
- MOL-W002 — Rounding energy at a saturated rail
- MOL-W003 — Mean-bias calibration after clipping
- MOL-W004 — Residual peak from energy and rail
- MOL-W005 — Noise-aware gain inversion under quantizer
- MOL-W006 — Shared-input cancellation through independent noise
- MOL-W007 — Clip-before-gain versus gain-before-clip
- MOL-W008 — Bias-corrected rail loss
- MOL-W009 — Quantized finite alphabet output moments
- MOL-W010 — Gain sign and clipping residual parity

### Sampling, multirate and finite slew

- MOL-W011 — Sharp FIR timing transfer
- MOL-W012 — Decimated slew certificate
- MOL-W013 — Phase offset recovery from slew
- MOL-W014 — Bracket interpolation from two noisy phase endpoints
- MOL-W015 — Zero-stuff slew inflation
- MOL-W016 — Delay startup boundary under slew
- MOL-W017 — Finite truncation versus decimation commute
- MOL-W018 — Hold interpolation midpoint sharp uncertainty
- MOL-W019 — Telescoping ramp energy certificate
- MOL-W020 — Phase-subset energy minimax

### Spectral transforms and windows

- MOL-W021 — Window normalization exact noise factor
- MOL-W022 — DC removal via Parseval
- MOL-W023 — Spectral loss from window mismatch
- MOL-W024 — Sharp coefficient noise-to-time pointwise bound
- MOL-W025 — Spectral energy projection versus peak
- MOL-W026 — Noise amplification in windowed DFT bin
- MOL-W027 — Disjoint spectral bands add exact error
- MOL-W028 — Windowed tone leakage identity
- MOL-W029 — Spectral centroid stability with total energy floor
- MOL-W030 — Windowed inverse identifiability

### Haar, sparse representations and measurement

- MOL-W031 — Weighted hard-threshold optimality
- MOL-W032 — Haar best-k exact pruning
- MOL-W033 — Haar omitted-detail energy floor
- MOL-W034 — Peak error from Haar coefficient perturbations
- MOL-W035 — Haar two-phase mean invariant
- MOL-W036 — Haar peak versus MSE countercertificate
- MOL-W037 — Sparse linear recovery with affine observation offset
- MOL-W038 — Sparse recovery under quantized measurements
- MOL-W039 — Sparse support weighted probes
- MOL-W040 — Haar compression then sparse recovery loss split

### Calibration and affine inversion

- MOL-W041 — Affine residual projector certificate
- MOL-W042 — Calibrated gain after common-mode perturbation
- MOL-W043 — Affine gain recovery after clipping
- MOL-W044 — Weighted replicate calibration
- MOL-W045 — Gain uncertainty after spectral removal
- MOL-W046 — Exact two-block calibration aggregation
- MOL-W047 — Offset uncertainty at fixed gain
- MOL-W048 — Two-output calibration reuse
- MOL-W049 — Template scaling and calibration uncertainty
- MOL-W050 — Gain and intercept uncertainty ellipse

### Drift, timing and NMR recovery

- MOL-W051 — Drift invariance of calibrated template
- MOL-W052 — Two-run differential drift
- MOL-W053 — Endpoint placement under quadratic template
- MOL-W054 — Drift template scale sensitivity
- MOL-W055 — NMR repeated reading averaging, bounded errors
- MOL-W056 — NMR asymmetric error bars
- MOL-W057 — Drift-safe pre-differencing
- MOL-W058 — Three-reading slope under curvature drift limit
- MOL-W059 — Log-ratio common calibration cancellation
- MOL-W060 — NMR two-level robust feasibility interval

### Finite information and adaptive decisions

- MOL-W061 — Adaptive calibration with corrupted one-bit readings
- MOL-W062 — Costed adaptive support union
- MOL-W063 — Adaptive path certificate under partial observability
- MOL-W064 — Two-target joint report alphabet
- MOL-W065 — Repeated-probe redundancy
- MOL-W066 — Weighted conflict anchors
- MOL-W067 — Target coarsening cannot increase query budget
- MOL-W068 — Exact adaptive probe composition
- MOL-W069 — Adaptive stop under target equality
- MOL-W070 — Half-grid robust packet address

### Nonlinear windows and certified search

- MOL-W071 — Tolerance accumulation across bounded stages
- MOL-W072 — Online pruning bound monotonicity
- MOL-W073 — Anytime capacity inversion
- MOL-W074 — Anytime interval intersection across solvers
- MOL-W075 — Pruning after an exact suffix merge
- MOL-W076 — Monotone search over nested alphabets
- MOL-W077 — Certified two-objective frontier
- MOL-W078 — Suffix witness transforms to counterexample
- MOL-W079 — Robust incumbent score under bounded evaluation
- MOL-W080 — Finite threshold classification with shared witness

### Recurrence, residual and verified compiler

- MOL-W081 — Exact finite-horizon residual envelope
- MOL-W082 — Burn-in to a certified rail
- MOL-W083 — Recurrence restart error composition
- MOL-W084 — Feedback compiler exact error audit
- MOL-W085 — Parameter drift recurrence difference
- MOL-W086 — Finite recurrence mean telescope
- MOL-W087 — One-pole response to clipped input
- MOL-W088 — Stable recurrent gain with downstream noise
- MOL-W089 — Finite state checkpoint replay equivalence
- MOL-W090 — Compiler substitution preserves output and next state

### Multipath, cascades and constrained taps

- MOL-W091 — Two-path delay separation under slew
- MOL-W092 — Cascaded slew propagation
- MOL-W093 — Order two commutative stages by internal rail demand
- MOL-W094 — Quantization error under overlap-save
- MOL-W095 — Lag grouping under slew constraints
- MOL-W096 — Noise budget after cascade and decoder
- MOL-W097 — Fir response versus time-domain grouped peak
- MOL-W098 — Robust drive uncertainty at opposite endpoints
- MOL-W099 — Input overlap means noise correlation
- MOL-W100 — Tap-cascade cancellation factor witness

## Verification gate

Confirm live scope/owner and actual native declaration signatures/units; pin source and dependencies, prove exact math and dropped-premise control in Lean with warning-fatal focused build, named standard-only axiom audits and independent fresh kernel replay. Distinguish witness, universal upper, equality/attainment, and practical illustration; no eligibility count until actual evidence. Review full theorem-text duplicates across both cohorts; use shared dependency rather than double count. Mechanisms may be revised or retired.

Native declaration presence is a source fact, not a substitute for an independent proof receipt. Dependencies and desk integrations are planned, not added by this ledger.
