# WaveLib: arithmetic-tensor transfer research ledger (100 proposed targets)

**Disposition: 100 proposed, 0 compiled, 0 independently verified, 0 accepted.** This is a
finite analysis and implementation backlog, not a proof ledger and not a statement of
worldwide novelty. IDs ATC-W001 through ATC-W100 are separate from the original MOL-W001–100
WaveLib molecule cohort. Reuse a stock native theorem instead of proving it again, and retire
a proposal if exact statement-level comparison reveals an existing endpoint. Count a common
theorem only once even if it has many scientific clients.

## Provenance and boundary

- Exact WaveLib main: [04fcbd6f9b7675c4abf537b453a7a9e771b7eb74](https://github.com/Svyable/WaveLib/tree/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74);
  0BSD native repository, Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
  Lakefile blob 5233d15dbc9643805cde86542ecf46607089641a; toolchain blob
  00f848359b1cdaf7c12cd6b7acc5b4364752e154; public import root blob fe6bc669a64d58b616acb1b1ed332c286c1da841.
- Primary inspiration: OpenAI, [arithmetic tensor curve reading guide](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/guide/README.md),
  exact repository c2ab1aacf3956511db957253dc2a81f987ce529a, guide blob d9d57a91a842a9f0279486e94d7a169bac27b0d6.
  All 39 individual abstract README files were read at that pin. The abstract-level ideas
  (spectral pairings, local factors, tensor products, restrictions, signed determinant orientations,
  moment identities and finite tests) inspire independent finite DSP targets below. Neither any
  claimed arithmetic result nor its validity is a premise. No donor Lean code, manuscript
  proof or claimed GRH, Langlands, Fontaine–Mazur or Bloch–Kato conclusion is imported.
  The paper identifiers are thematic provenance, not theorem citations for the finite targets.
- Each target names a proposed WaveLib/ATC leaf; these do not yet exist. Existing native file
  anchor means an actual checked declaration at the pin, not proof of the proposed target.
  A consumer is an intended actual native subsystem/instrument, not a claim that it already uses the new theorem.
- Native reconnaissance read the 45-module public import index and exact imported source declaration
  inventories. Current open PR titles for expanding detector/minimax forecast, geometrically refined
  sampling clock, noisy periodic mean, global CPMG jitter, adversarial timing and log-amplitude NMR
  design, and FIR peak/silent tap instrument were inspected. No new duplicate of these targets.
- Coordinated comparison with the original MOL-W001–100 owner replaced three direct-risk proposals
  (nested spectral deletion, generic scalar interval center, generic projection minimizer) with cyclic
  rank/nullity, contaminated interval union and idempotent contraction characterization.
  ATC-W029's general support-convolution theorem is distinct from MOL-W28's single-bin leakage case;
  ATC-W064 is error-space support, not MOL-W50's parameter compatibility ellipse; ATC-W065 is full
  vector normal equations, not MOL-W45's scalar template fit. Revised MOL-W041's affine least-squares
  residual projector (kernel span{1,y}) is a particular client of ATC-W069, not its converse theorem.
  Register a shared declaration dependency, not two proof credits, if ATC-W029 supplies MOL-W028. Native FIR amplitude, sparse-recovery
  uniqueness, Haar pruning, and simple Parseval identities are donor APIs rather than new counts.
  This is a bounded scope comparison, not a globally exhaustive semantic duplicate search.

## First calibration batch (ten precise release gates)

1. **ATC-W001**: over characteristic zero, degree-finite P, (z−1)^r ∣ P iff r jets vanish.
   Start with polynomial root multiplicity/Taylor and native FIR coefficient indexing. r=0 vacuous,
   r>degree forces P=0; zero polynomial convention explicit. Exact signed coefficient regression.
2. **ATC-W002**: real matrix V_{ij}=x_j^i, 0≤i<r, pairwise distinct x_j, rank(V)=min(r,n),
   nullity n−rank, even for dense signed traces. Use existing native moment definitions and
   Mathlib square Vandermonde nonzero determinant for the leading square minor; no sparse proof duplicate.
3. **ATC-W003**: finite Euclidean/complex column frame U isometric; sup-norm is NOT the norm here.
   If ||(A−U)x||₂≤δ||x||₂ for every x and 0≤δ<1, sharp (1−δ)||x||₂≤||Ax||₂≤(1+δ)||x||₂.
   A=(1±δ)U attains. Recover native Fourier/Haar norm convention before coding.
4. **ATC-W004**: for finite positive definite Hermitian H and real λ, determinant update
   det(H+λvv*)=det(H)(1+λv*H⁻¹v). The inverse update requires the scalar factor nonzero.
   Use Mathlib native matrix determinant lemma and inverse API; if completely covered,
   implement only the covariance-update consumer, not another generic determinant result.
5. **ATC-W005**: mutually orthogonal self-adjoint projectors P_j and sum P_j=I imply
   Σ||P_j e||²=||e||²; for incomplete orthogonal family use ≤ and exact equality iff residual
   (I−ΣP_j)e=0. Depend on finite inner product identities and native energy API.
6. **ATC-W006**: zero-extended real/complex Toeplitz finite convolution across selected n inputs
   and m outputs, adjoint coefficient conjugate h_{k−j} with outside-range h=0; identity
   ⟨Tx,y⟩=⟨x,T*y⟩. Use native tap indexing and finite sum swap; no circular wrap.
7. **ATC-W007**: complex cyclic length n>0; rank(C_h)=#{k:X_h(k)≠0}, nullity complement.
   Depends **ATC-W022** circular convolution multiplication and current DFT isomorphism;
   W022 is a supporting theorem prerequisite, not a second proof of rank.
8. **ATC-W008**: finite linear A:X→Y, B:X→Z, C:X→W over a field;
   ker A∩ker B≤ker C iff C factors linearly through joint observation range. Quotient
   by kernel, range lift and rank-nullity; no assumption of injectivity of each individual sensor.
9. **ATC-W009**: exact Kronecker Gram product first, then positive lower/upper squared
   frame bounds a,b multiply. Use finite tensor/matrix stock operations without new representation;
   positivity transferred by row/column sequential norm sums; zero rank witness.
10. **ATC-W010**: orthogonal P,Q; PQ is orthogonal projector onto ran(P)∩ran(Q) iff PQ=QP.
    Necessity adjoint symmetry, sufficiency idempotence and range inclusion. Native graph compiler
    consumes a verified equality rather than heuristic stage reorder.

Any first batch work begins with current upstream and held-branch overlap checks, exact semantic
statement, hypotheses and falsifier, isolated direct native import, finite arithmetic controls.
Require a native warning-fatal build, named axiom audit (only propext, Classical.choice, Quot.sound),
fresh independent kernel replay and exact-head CI before marking verified. Only then consider
root imports, consumer integration, or upstream; report public integration separately. Use
50/100 calibration batches only after these first ten actually pass; not a quota.

## Proposed mechanisms

| ID | Proposed native leaf | Existing source anchor | Papers | Precise finite mechanism and hypotheses | Boundary/falsifier | Intended consumer |
|---|---|---|---|---|---|---|
| ATC-W001 | WaveLib/ATC/JetCancellation.lean | Seed/FIR.tapOutput | I IV IX | For P(z)=Σ h_j z^j, (z−1)^r divides P iff Σ h_j (j)_k=0 for all k<r, over ℚ/ℝ; falling factorial jets, not merely DC zero. | r=2 h=(1,−1) has DC zero but first jet −1. | DC-blocking differentiator acceptance tests |
| ATC-W002 | WaveLib/ATC/LiftedMomentNull.lean | Seed/SparseRecovery.moments | VII.A VII.B XVI | For distinct x_j, rank of r×n Vandermonde jets is min(r,n); kernel dimension n−min(r,n), even for dense signed traces; use stock Mathlib Vandermonde. | x=(0,0), r=2 has rank1. | Moment sensor calibration: report blind-subspace dimension, not sparse recovery again |
| ATC-W003 | WaveLib/ATC/TwoFramePerturbation.lean | Seed/SpectralRecovery.projection_split | II XIV XVIII | For finite complex orthonormal frame U, full-column A with ‖(A−U)x‖₂≤δ‖x‖₂, δ<1, (1−δ)‖x‖₂≤‖Ax‖₂≤(1+δ)‖x‖₂; exact reconstruction stability via lower bound. | A=(1−δ)I attains lower; δ=1 A=0. | Calibrated FFT/Haar frame certification |
| ATC-W004 | WaveLib/ATC/RankOneNotch.lean | Seed/NativeFourier.dftBin_energy | IV XV | If positive definite H and v finite, det(H+λ vv*)=det H·(1+λ v*H⁻¹v), inverse update only for nonzero factor; use Mathlib determinant lemma. | H=[1], v=1, λ=−1 singular. | Single-bin covariance update, avoid new determinant machinery |
| ATC-W005 | WaveLib/ATC/OrthogonalResidualLedger.lean | Seed/EnergyBounds.crossInner_sq_le | XIV XVIII | For mutually orthogonal subspaces with orthogonal projectors P_j summing I, energy of error decomposes Σ‖P_j e‖²=‖e‖². For incomplete resolution, ≤; equality iff missing residual zero. | Two copies of same projector double-count x nonzero. | Multiband codec error ledger, complements Haar pair-only energy |
| ATC-W006 | WaveLib/ATC/FIRToeplitzAdjoint.lean | Seed/FIR.tapOutput | II VIII XIV | Finite zero-extended convolution T_h:ℝⁿ→ℝᵐ, T_h* y has coordinate Σ_k h_{k−j} y_k (real; conjugate for complex); exact inner product identity and commuted Gram. | Circular transpose used on truncated h=(1,1) produces wrong boundary. | Matched-filter adjoint correctness in FIR overlap-save |
| ATC-W007 | WaveLib/ATC/CirculantRankNullity.lean | Seed/NativeFourier.dftBin_injective | IV XIII | On a nonempty cyclic group complex circular convolution is Fourier-diagonal; rank is number of nonzero response bins and nullity is number of zero bins, with exact kernel basis via inverse DFT (depends ATC-W022). | A nonzero FIR with one zero Fourier bin is not invertible; h=(1,−1) kills DC. | Invertibility and exact blind modes in cyclic filter replacement |
| ATC-W008 | WaveLib/ATC/TwoSensorCommonNull.lean | Seed/DecisionCompression.Refines | XI XII XVII XVI.B | Finite linear A,B,C with ker A∩ker B⊆ker C iff there exists linear L on joint observation range satisfying C=L∘(A,B); dimension formula for jointly recovered subspace via rank-nullity. | A=[1,0],B=[0,0],C=[0,1] fails. | Joint instrument identifiability, general linear latent space distinct from finite partition |
| ATC-W009 | WaveLib/ATC/TensorGramCondition.lean | Seed/AddressedRecovery.fixed_lower | I VII.A VIII XVI.C | For finite matrices U,V, (U⊗V)* (U⊗V)=(U*U)⊗(V*V); squared frame lower bounds a,b>0 multiply to ab, with the same product rule for upper bounds; use separable sums on tensor arrays. | If U=0 lower frame constant vanishes; factorwise rank assumptions essential. | Separable time×frequency measurement design |
| ATC-W010 | WaveLib/ATC/TwoPassResidualMask.lean | Seed/GraphCompiler.checked_compile | IX XII XXIV | Given linear P,Q orthogonal projectors, PQ is orthogonal projector onto range intersection iff PQ=QP; norm of one pass ≤1, two noncommuting masks not generally exact. | P onto e₁ and Q onto (1,1) yields nonsymmetric PQ and PQ²≠PQ. | Compiler optimization for commuting denoise passes |
| ATC-W011 | WaveLib/ATC/DerivativeZeroOrder.lean | Seed/Frequency.firResponse | I IV | Polynomial order at z₀ equals first nonzero derivative order under char0 and nonzero P; Taylor exact leading coefficient. | P=0 no finite order; omit nonzero fails. | Notch multiplicity and frequency-response diagnostics |
| ATC-W012 | WaveLib/ATC/CascadedNotchOrder.lean | Cascade.run_series | IV IX | For nonzero finite FIR polynomials P,Q, ord_z0(PQ)=ord(P)+ord(Q), with exact leading coefficient product and finite convolution map. | A zero factor has no finite order. | Cascade notch depth certification |
| ATC-W013 | WaveLib/ATC/CancellationAtRepeatedRoot.lean | Seed/FIR.tapOutput | I IX | Given nonzero P,Q sharing local order r and nonzero P+Q, ord(P+Q)≥r and equals r iff leading coefficients do not sum to zero. | P=z−1,Q=−(z−1)+(z−1)² gives order2. | Parallel anti-notch cancellation model |
| ATC-W014 | WaveLib/ATC/RootFactorResidual.lean | Seed/Frequency.firResponse | IV | If P(z)=(z−a)^r Q(z) and \|Q(z)\|≤M on \|z−a\|≤ε, then \|P(z)\|≤M ε^r; exact pointwise equality when \|Q\|=M and radius ε. | Single DC zero only yields first-order bound. | Bandwidth tolerance calculator |
| ATC-W015 | WaveLib/ATC/CoefficientTailProduct.lean | Cascade.run_series | IV XV | Truncated products of polynomials modulo z^r depend only on first r coefficients; dropped tail cannot leak into low powers for causal indices. | Negative-power term z⁻¹ times tail z^r leaks. | Causal partial-impulse compiler |
| ATC-W016 | WaveLib/ATC/FiniteDelayFactor.lean | Seed/FIR.prefixConvolution | I III | If first d impulse coefficients vanish, convolution has delay ≥d; first nonzero coefficient at d iff order at z=0=d. | All-zero filter no unique finite exact delay. | Latency budget adapter |
| ATC-W017 | WaveLib/ATC/ReciprocalPolynomial.lean | Seed/Frequency.firResponse | IV XV.A XV.B | For degree-exact n real polynomial, reversal z^nP(1/z) preserves magnitude on unit circle, roots invert away from zero; conjugate complex variant. | At z=2, P=1+2z and reversed differ. | Magnitude-preserving FIR redesign |
| ATC-W018 | WaveLib/ATC/AllPassFiniteFactor.lean | Seed/Frequency.iirResponse | IV VIII | For \|a\|<1, \|(z−a)/(1−conj(a)z)\|=1 for \|z\|=1; denominator nonzero; algebraic phase-only correction. | At z=0 magnitude=\|a\|≠1. | Phase calibration without energy change |
| ATC-W019 | WaveLib/ATC/ConjugateRootSymmetry.lean | Seed/Frequency.firResponse | II XV.A | Real coefficients imply P(conj z)=conj P(z), multiplicities equal under conjugation; real root handled independently. | P=z−i lacks conjugate root. | Real-signal notch pairing |
| ATC-W020 | WaveLib/ATC/FiniteProductNoise.lean | Chain.error_after | I IV | For complex factors a_j,b_j with \|a_j\|,\|b_j\|≤M_j, \|Π a−Π b\|≤Σ \|a_j−b_j\|Π_{k≠j}M_k; telescoping over factors, allows zeros. | M=1, one changed factor, others1 gives equality. | Frequency-bin cascade coefficient uncertainty |
| ATC-W021 | WaveLib/ATC/RealSpectrumPairing.lean | Seed/NativeFourier.dftBin_eq_native | II XV.A | Real x on cyclic finite group gives X(−k)=conj X(k) and one-sided energy exact with DC/Nyquist singleton weights. | Complex x breaks pairing; odd n has no Nyquist singleton. | Real FFT compressed storage |
| ATC-W022 | WaveLib/ATC/CircularConvolutionTheorem.lean | Seed/FIR.tapOutput | I XIX | Full cyclic convolution over Fin n, n>0, transforms to pointwise DFT multiplication with exact existing normalization. | Linear convolution without padding aliases tail. | FFT fast convolution contract |
| ATC-W023 | WaveLib/ATC/CircularCorrelationTheorem.lean | Seed/FIR.firAutocorrelation | II XIV | Cyclic cross-correlation Fourier bins equal conj(X)·Y (fix sign convention); autocorrelation bins ≥0. | Omitting conjugate flips imaginary phase on nonreal traces. | Matched-filter spectral implementation |
| ATC-W024 | WaveLib/ATC/CorrelationPeakIdentity.lean | Seed/Metrics.crossInner | XIV XVIII | For cyclic shift U and nonzero x, \|⟨x,Ux⟩\|≤‖x‖², equality iff Ux=λx for scalar \|λ\|=1; equality identifies periodic/phase ambiguity. | x=(1,0), shift1 gives zero not equality. | Period-search ambiguity certificate |
| ATC-W025 | WaveLib/ATC/TranslationPhaseCovariance.lean | Seed/NativeFourier.dftBin_eq_native | VIII XIX | On Fin n cyclic shift s multiplies bin k by corresponding root of unity; energy invariant; sign tied to native forward convention. | Zero-fill rather than wrap changes energy at boundary. | Delay-tolerant energy features |
| ATC-W026 | WaveLib/ATC/DecimationAliasComplex.lean | Seed/Multirate.decimate_comp | VIII XIX | When N=dm, DFT of every dth sample equals 1/d sum of d bins k+jm (unnormalized forward); exact coherent phase addition. | A tone above m aliases to same bin; cannot sum powers generally. | Multirate spectral alias ledger |
| ATC-W027 | WaveLib/ATC/ZeroStuffImages.lean | Seed/Multirate.zeroStuff_decimate_iff | VIII XXIII | Upsample by d with zeros: length dm DFT repeats length m transform d times; normalization in inverse remains 1/(dm). | Interpolating nonzero values changes images. | Anti-imaging filter planner |
| ATC-W028 | WaveLib/ATC/BlockDFTChineseRemainder.lean | Seed/NativeFourier.idftBin_dftBin | VIII XIX | For coprime m,n, cyclic group Z_mn≃Z_m×Z_n; properly permuted length mn DFT equals tensor product of shorter DFTs; specify characters. | m=n=2 not cyclic-product isomorphism. | Verified CRT FFT factorization |
| ATC-W029 | WaveLib/ATC/BandedWindowMixing.lean | Seed/WindowBounds.applyWindow_energy_le | IV XIX | Windowed DFT equals normalized circular convolution of window and signal spectra; support sum bound, zero bands when no shifts intersect. Distinct from single-bin window leakage: general pair-support theorem. | Window spectrum with offzero bin causes leakage. | Spectral leakage instrument |
| ATC-W030 | WaveLib/ATC/FiniteFourierUncertainty.lean | Seed/NativeFourier.dftBin_energy | I XX | Nonzero trace on cyclic group obeys \|supp x\|·\|supp X\|≥n by max-bin Cauchy and Parseval; delta equality. | Zero trace excluded; either support empty. | Sparse time/frequency support budget |
| ATC-W031 | WaveLib/ATC/GramNullSpan.lean | Seed/SparseRecovery.recovers_iff_kernel | XI XII | For finite real/complex matrix A, ker(A* A)=ker A, since ⟨x,A*Ax⟩=‖Ax‖²; exact rank equality. | Indefinite signed W in A*WA may cancel nonzero Ax. | Sensor Gram singularity diagnosis |
| ATC-W032 | WaveLib/ATC/GershgorinFrame.lean | Seed/EnergyBounds.crossInner_sq_le | II XXI | If Gram G has diagonal≥d and row offdiag absolute sums≤r<d, x*Gx≥(d−r)‖x‖² by symmetric cross terms; upper companion. | Two identical unit columns give d=r=1, singular. | Coherence-conditioned sensor selection |
| ATC-W033 | WaveLib/ATC/CoherenceSparseLower.lean | Seed/SparseRecovery.Stable | II XXI | Unit-column dictionary with maximal coherence m, any k-sparse x has ‖Ax‖²≥(1−(k−1)m)‖x‖²; positive margin required for stable difference 2k. | Identical columns m=1, 2-sparse (+1,−1) null. | Quantitative sparse recovery route rather than existing spark criterion |
| ATC-W034 | WaveLib/ATC/WeightedFrameRescaling.lean | Seed/AffineRecovery.loss_identity | XIV XV | For positive weights a≤w_i≤b and frame A≤Σ\|⟨x,u_i⟩\|²≤B, weighted bounds aA,bB; zero weight can erase direction. | Orthonormal two vectors, w=(0,1) loses e1. | Noise-adaptive weighted sensor fusion |
| ATC-W035 | WaveLib/ATC/GramDetVolume.lean | Seed/AffineRecovery.center_energy | IV XV | Square real measurement matrix with independent rows has det(AᵀA)=det(A)²>0; dependent rows equivalent zero determinant. | Rectangular matrix determinant of A undefined, use actual Gram rank. | Sensor design volume metric |
| ATC-W036 | WaveLib/ATC/MinorRankRecovery.lean | Seed/AddressedRecovery.fixed_lower | VII.A VII.B | If designated r×r submatrix invertible, those selected outputs uniquely recover unknown coefficients on r selected columns when others fixed; exact extension blind outside block. | Uncontrolled other columns contaminate outputs. | Channel-local instrument calibration |
| ATC-W037 | WaveLib/ATC/BlockDiagonalNullity.lean | Seed/DecisionCompression.factor_iff | VIII XII | Block-diagonal independent maps have direct-sum kernels; nullity sum, rank sum and unique recovery iff each injective. | Cross-block cancellation invalidates rank sum. | Multi-band independent recovery |
| ATC-W038 | WaveLib/ATC/RowDuplicationSpan.lean | Seed/DecisionCompression.Refines | XII XXII | Repeating a row with arbitrary nonzero scalar adds no information, rank unchanged; duplicate measurements can reduce stochastic noise only under separate model. | Replacing unique row with duplicate can lose rank. | Deduplicated sensor inventory |
| ATC-W039 | WaveLib/ATC/KnownNuisanceProjection.lean | Seed/AffineRecovery.offset | XI XVI | Orthogonal projection onto nuisance-complement gives quotient identification iff projected signal map injective, with explicit reconstruction on range; parameters y=Aθ+Bη. | Signal column equals nuisance column; impossible. | Baseline and drift rejection, not #NMR active lane |
| ATC-W040 | WaveLib/ATC/NoiseCovarianceTrace.lean | Seed/EnergyBounds.sampleEnergy_scale | XIV XVIII | For finite zero-mean noise vector with covariance C, expected ‖A e‖²=tr(A C A*) via finite sums; independent variance simplification requires zero covariances. | e=(Z,Z), covariance offdiag contributes. | DSP uncertainty propagation |
| ATC-W041 | WaveLib/ATC/AffineFixedPointConjugacy.lean | Seed/Recurrence.realOnePole | XI XVI.D | For affine map f(x)=Ax+b, translate by u to remove b iff (I−A)u=b; fixed-point uniqueness iff ker(I−A)=0 under existence. | A=I,b≠0 no fixed point. | Stable bias recentering in recurrence graph |
| ATC-W042 | WaveLib/ATC/TwoAffineTranslationCancel.lean | Seed/Residual.identify_trace | XI XIII | Difference f(x)−f(y)=A(x−y) independent of common b; two different biases leave b−c; exact n-step homogeneous error law for fixed A. | Different b breaks cancellation. | Calibration contrast monitor |
| ATC-W043 | WaveLib/ATC/AffineCocycleComposition.lean | Seed/Recurrence.twoStateStep | XI XVI.D | Composition (A,b)∘(C,d)=(AC,Ad+b), n-fold bias sum; associative and identity, no new recurrence carrier. | Dropping A multiplier wrong e.g. A=2,d=1. | Graph compiler state transition fusion |
| ATC-W044 | WaveLib/ATC/CommutingFeedbackMerge.lean | Seed/GraphCompiler.feedback | VIII X | Two linear finite updates commute iff AC=CA, their affine variants commute iff additionally Ad+b=Cb+d. | Same A,C but distinct b,d need not commute. | Reorder feedback blocks safely |
| ATC-W045 | WaveLib/ATC/NilpotentFiniteMemory.lean | Seed/Recurrence.twoStateStep | IX XVI.A | A^r=0 implies states after r steps independent of initial state, finite impulse tail ends (no infinite convergence argument). | A=0.1I decays but never exactly zero. | Finite-memory controller simplification |
| ATC-W046 | WaveLib/ATC/JordanTransient.lean | Seed/Recurrence.secondOrder | V IX | For A=λI+N with N²=0, A^k=λ^kI+kλ^{k−1}N for k≥1, exact nonnormal transient witness. | Eigenvalue modulus alone doesn't bound one-step norm for N large. | Transient stability certificate |
| ATC-W047 | WaveLib/ATC/FiniteObservabilityKernel.lean | Seed/Residual.trace_bound | XI XII | For observability rows CA^k (k<n), rank=n iff state uniquely determined from n noiseless outputs; Cayley–Hamilton makes all later rows redundant. | C=0 loses all states. | State-space sensor observability |
| ATC-W048 | WaveLib/ATC/ControllabilitySpan.lean | Seed/GraphCompiler.feedback | VII.A XVI | Reachable states from zero after n steps span columns A^kB, 0≤k<n; Cayley–Hamilton stabilizes span at state dimension. | B in one invariant line cannot reach other. | Actuator coverage distinction from observability |
| ATC-W049 | WaveLib/ATC/LyapunovDifferenceSum.lean | Seed/Recurrence.recurrenceEnergyLeak | II XIV | If positive quadratic V and V(Ax)−V(x)≤−q(x), telescope Σ q≤V(x₀)−V(x_T); no stability inference without coercivity. | q≡0 gives no decay bound. | Feedback energy ledger |
| ATC-W050 | WaveLib/ATC/PeriodicMatrixMonodromy.lean | Seed/Recurrence.twoStateStep | V XVIII | For k-periodic linear recurrence, full-cycle map M=A_{k−1}…A₀, x_{nk}=M^n x₀; correct order, sub-cycle bound separately. | Noncommuting A,B reversed product changes trajectory. | Periodic switched DSP |
| ATC-W051 | WaveLib/ATC/SymmetryAverageProjection.lean | Seed/DecisionCompression.Refines | III X.A | For finite group acting by orthogonal maps, average operator idempotent/selfadjoint onto invariant subspace (real characteristic0). | Sum instead of average: P²=\|G\|P. | Remove phase/orientation nuisance |
| ATC-W052 | WaveLib/ATC/OrbitEnergyConservation.lean | Seed/EnergyBounds.sampleEnergy_scale | III VIII | Permutation of finite sample coordinates preserves Euclidean energy, support size and max; orbit averaging nonexpansive, strict unless fixed. | Noninjective indexing duplicates energy. | Phase-rotation normalization |
| ATC-W053 | WaveLib/ATC/FixedSubspaceIntersection.lean | Seed/DecisionCompression.Covers | X XII | Vector fixed by finite generators is fixed by subgroup they generate; solve generator equations only, not all words. | If missing generator, larger invariant subspace. | Symmetry constraint compression |
| ATC-W054 | WaveLib/ATC/GroupCharacterOrthogonality.lean | Seed/NativeFourier.dftBin_energy | II VIII XXII | For distinct finite cyclic characters, sum of character product with conjugate is zero; same character gives n; not generic Parseval restatement but cross-mode witness. | Wrong normalization gives n not1. | Orthogonality check for custom pilot tones |
| ATC-W055 | WaveLib/ATC/OrbitReportLoss.lean | Seed/DecisionCompression.factor_iff | III XIV | For finite permutation group, any group-invariant report identifies only orbit equivalence classes; a decoder of arbitrary x exists iff orbits singleton on admissible family. | x=(1,0),(0,1), swap same report. | Safe metadata anonymization with signal ambiguity |
| ATC-W056 | WaveLib/ATC/EquivariantConvolution.lean | Seed/FIR.tapOutput | VIII XIX | Cyclic convolution commutes with cyclic shifts exactly, and any linear map commuting with generator shift is circulant (derive from shifted basis). | A diagonal nonconstant gain fails equivariance. | Compiler identifies valid time-invariant blocks |
| ATC-W057 | WaveLib/ATC/SimultaneousDiagonalization.lean | Seed/Frequency.firResponse | II V | Commuting Hermitian A,B preserve each other's eigenspaces and admit common orthonormal eigenbasis using finite spectral theorem; noncommuting boundary. | 2×2 Pauli real X,Z do not commute. | Shared modal analysis |
| ATC-W058 | WaveLib/ATC/RestrictionInvariantBasis.lean | Seed/GraphCompiler.denote | VIII XXIII | If U embeds reduced space and A U=U B, A^n U=U B^n and restriction simulation exact; no claim on ambient states. | If invariant relation fails once, repeated simulation fails. | Reduced-order filter verification |
| ATC-W059 | WaveLib/ATC/ConjugacySameTrace.lean | Seed/Recurrence.twoStateStep | X XXIX | For invertible change of basis P, tr((PAP⁻¹)^k)=tr(A^k), determinant invariant, transfer state trajectories with P. | Singular P erases states; no inverse. | Coordinate-independent certification |
| ATC-W060 | WaveLib/ATC/SignPhaseAmbiguity.lean | Seed/SpectralBounds.binEnergy_mul | XV.A XXIX | For real vectors, full rank-one Gram xxᵀ=yyᵀ implies y=±x (zero separate); complex analogue phase unit scalar; coordinatewise energies alone insufficient. | x=(1,1), y=(1,−1) same coordinate powers but different Gram. | Phase retrieval with pair correlations |
| ATC-W061 | WaveLib/ATC/ContaminatedIntervalFeasibility.lean | Seed/DriftRecovery.recover | VII.B XXIV | With n≥1 closed scalar reading intervals and at most k<n arbitrary corrupted readings, feasible θ iff it is in at least n−k intervals. Exact feasible set equals finite union of nonempty intersections over all size n−k subsets; if nonempty, global radius is half its extreme width, not proof all intermediate values feasible. | n=2,k=1, intervals [0,1],[3,4] give disconnected feasible set. | Outlier-tolerant bounded-error sensor fusion |
| ATC-W062 | WaveLib/ATC/ProjectionIntersectionBox.lean | Seed/SpectralRecovery.radius | VII.B XII | Finite feasible coordinate intervals, squared loss minimax center coordinates midpoints; radius²=sum halfwidth² when independent rectangular uncertainty. | Coupled constraints exclude corner; formula overestimates. | Quantization uncertainty box |
| ATC-W063 | WaveLib/ATC/ZeroSumResidualBoxDual.lean | Seed/AffineRecovery.gain_radius | VII.B XIV | For n equal error caps ε≥0 and ∑e_i=0, exact peak \|∑ c_i e_i\| equals ε times (sum of largest floor(n/2) c minus sum of smallest floor(n/2) c); prove via median shift and attaining opposite signs (middle zero for odd n). | Without zero-sum constraint c=(1,1) and e=(ε,ε) gives positive error versus zero. | Common-offset constrained measurement error dashboard |
| ATC-W064 | WaveLib/ATC/CorrelatedEllipsoidRadius.lean | Seed/SpectralRecovery.radius | XIV XV | For e=Lz with ‖z‖₂≤1, exact sup \|c·e\|=‖Lᵀc‖₂, attainment by normalized adjoint unless zero. This is an error-space support-function certificate, not parameter compatibility ellipse. | Using diagonal covariance ignores correlations. | Elliptical calibration uncertainty |
| ATC-W065 | WaveLib/ATC/WeightedLeastSquaresNormal.lean | Seed/AffineRecovery.fit_best | XIV XV | For vector model Ax, weighted positive rows W, x minimizes squared residual iff AᵀW(Ax−y)=0; proof exact squared expansion, singular nonunique allowed. Full vector normal equations, not scalar projected-template fit. | Negative weights break minimization. | Multi-parameter fitting API |
| ATC-W066 | WaveLib/ATC/RidgeResidualIdentity.lean | Seed/AffineRecovery.loss_split | XIV XV | λ>0 yields unique ridge minimizer (AᵀA+λI)⁻¹Aᵀy and excess objective quadratic in displacement; λ=0 rank may fail. | A=0 λ=0 every parameter minimizes. | Regularized calibration |
| ATC-W067 | WaveLib/ATC/TwoStageNoiseOrthogonality.lean | Seed/EnergyBounds.centeredEnergy_decomp | XIV XVIII | Orthogonal errors e⊥f yield exact ‖e+f‖²=‖e‖²+‖f‖², independent zero mean expectation variant separate. | e=f unit gives factor4 not2. | Pipeline noise budget without false RSS |
| ATC-W068 | WaveLib/ATC/WeightedMeanBiasVariance.lean | Seed/Metrics.meanSquaredError | XIV XV | Finite weights p_i≥0 sum1, expected squared error around t equals variance around weighted mean+(mean−t)², exact unique minimizer; use existing Mathlib expectation if possible. | Signed weights can make curvature negative. | Heteroscedastic repeated sample fit |
| ATC-W069 | WaveLib/ATC/ContractiveIdempotent.lean | Seed/AffineRecovery.mean_residual | XI XIV | Finite real Euclidean idempotent E is norm-nonincreasing iff range and kernel orthogonal. Necessity test u+t v for u in range,v in kernel, all real t; sufficiency Pythagoras. No minimizer/LS duplicate. | E(x,y)=(x+y,0) idempotent but amplifies (1,1) by √2. | Compiler distinguishes orthogonal from oblique projection |
| ATC-W070 | WaveLib/ATC/TwoInstrumentContrastVariance.lean | Seed/AffineRecovery.gain_bound | XIV XVIII | For unbiased estimates with covariance a,b,c, variance of tU+(1−t)V quadratic with minimizer (b−c)/(a+b−2c), denominator>0; convex weights clamp if needed. | U=V denominator0 any t; cannot divide. | Two independent/correlated instrument fusion |
| ATC-W071 | WaveLib/ATC/FiniteLosslessAlphabetRank.lean | Seed/DecisionCompression.alphabet_lower | VII.A XII | For linear reports over finite field F_q of rank r, range cardinality q^r and exact decodability iff full rank; known finite vector-space cardinality. | Over ℝ infinite alphabets; cannot use q^r. | Bit budget for finite-field DSP packets |
| ATC-W072 | WaveLib/ATC/LinearSyndromeCollision.lean | Seed/AddressedRecovery.address_correct | XII XXV | Distinct linear errors e,f have identical syndrome iff e−f∈ker H; unique correction up to t iff minimum nonzero kernel weight>2t. Distinct finite-field Hamming setting from real sparse recovery. | Kernel weight2 permits single-error collision. | Packet parity correction |
| ATC-W073 | WaveLib/ATC/SystematicParityErasure.lean | Seed/AddressedRecovery.fixed_iff | VII.A XXV | In systematic finite linear code, erased-coordinate recovery iff restricted check columns independent; known unerased terms subtract. | Duplicate parity columns make two erasures ambiguous. | Partial sensor packet recovery |
| ATC-W074 | WaveLib/ATC/ConcatenatedCodeDistance.lean | Seed/GraphCompiler.checked_compile | VIII XXII | For codeword block encoding outer alphabet and injective inner code with min distances d_out,d_in, distinct concatenated codewords separate by ≥d_out*d_in. | Inner code not injective can collapse blocks. | Hierarchical packet robustness |
| ATC-W075 | WaveLib/ATC/FiniteFieldCRTReconstruct.lean | Seed/Quantization.quantizedValue | VIII XXVI | For pairwise coprime integer moduli, residues reconstruct uniquely in [0,M), product modulus M; one missing modulus yields multiple lifts. | Moduli 2,4 not coprime, max unique space4 not8. | Multi-resolution encoder counters |
| ATC-W076 | WaveLib/ATC/FixedPointRoundingCommutator.lean | Seed/Quantization.quantizationError | XXV XXVI | For consistent nearest rounding Q_δ to δℤ, δ>0, \|Q_δ(x+y)−Q_δ(x)−Q_δ(y)\|≤δ: triangle ≤3δ/2 and discrepancy a lattice multiple. | x=y=0.4δ attains δ; allow inconsistent grid and lattice upgrade fails. | Compiler accumulate vs quantize scheduling |
| ATC-W077 | WaveLib/ATC/IntegerLatticeScaledMap.lean | Seed/Quantization.mantissaGrid | XXV XXVI | Integer matrix maps δ-scaled integer lattice into itself; inverse preserves lattice iff determinant ±1 for square integral bijection. | Multiply by2 gives only even lattice points. | Exact fixed-point reversible mixing |
| ATC-W078 | WaveLib/ATC/MultilevelRoundingError.lean | ClipRound.rounding_window | XXV XXVII | Nested lattices fine δ, coarse mδ: coarse rounding of fine rounded value differs from direct coarse by ≤mδ, exact ties needing convention; show explicit double-rounding counterexample. | m=10, x just below coarse half threshold fine-rounds to tie. | Mixed precision conversion |
| ATC-W079 | WaveLib/ATC/FiniteGridCellCount.lean | Windows.codes | VII.A XXV | For quantizer cells determined by half-open rational intervals of widths δ, count attainable codes intersecting [a,b] exactly via floor endpoints, with strict endpoint convention. | Closed both endpoints counts overlap twice. | ADC code capacity beyond existing window code reachability |
| ATC-W080 | WaveLib/ATC/QuantizedOrthogonalLoss.lean | Seed/Haar.detailError | XIV XXV | Orthonormal transform coefficient rounding with each \|e_i\|≤δ_i/2 gives reconstruction error²≤Σδ_i²/4 and equality when all half-step errors possible. | Nonorthogonal synthesis needs frame bound. | Transform codec integer precision design |
| ATC-W081 | WaveLib/ATC/FiniteBlockRankSweep.lean | Seed/GraphCompiler.emit_length | VII.A XX | For finite linear graph nodes, final transfer rank at most cut sum of intermediate interface dimensions; actual cut factorization, no universal equality. | All transfers zero despite wide cut. | Compiler bottleneck diagnostics |
| ATC-W082 | WaveLib/ATC/LinearDAGJacobianChain.lean | Seed/GraphCompiler.compile | VIII XVI.D | For affine DAG compute exact input-output linear coefficient by summing path products, induction topological order; cycles excluded. | Feedback loop invalidates finite path sum. | Compiled transfer sensitivity |
| ATC-W083 | WaveLib/ATC/ParallelPathCancellationRank.lean | Multipath.multipath_grouped | XI XIII | For linear paths sharing input/output spaces, A+B may rank0 despite both rank full; rank ≤rank A+rank B, lower ≥abs(rank A−rank B). | B=−A kills full map. | Safe path dedup/grouping beyond scalar echo |
| ATC-W084 | WaveLib/ATC/SchurComplementElimination.lean | Seed/GraphCompiler.checked_compile | VII.B XV | For block A invertible, eliminate x from Ax+By=u,Cx+Dy=v; Schur complement D−CA⁻¹B exact, determinant factorization via Mathlib. | A singular no such pivot; full system may invertible. | State-space elimination compiler; no EnergyLib star duplicate |
| ATC-W085 | WaveLib/ATC/BlockTriangularSpectrum.lean | Seed/Recurrence.secondOrder | V IV | Characteristic polynomial of block triangular matrix factors into diagonal char polys; off-diagonal affects eigenvectors/transients despite same eigenvalues. | General full blocks violate factorization. | Cascade stability with hidden transient |
| ATC-W086 | WaveLib/ATC/FiniteHankelRankBound.lean | Seed/Recurrence.twoStateStep | I IV XII | Impulse response h_k=C A^k B, finite Hankel H_{ij}=h_{i+j} factors O_i R_j, rank ≤state dimension; rank lower bound for any realization. | Rank deficiency not full minimality without control/observe. | Model order identification |
| ATC-W087 | WaveLib/ATC/DisplacementRankToeplitz.lean | Seed/FIR.prefixConvolution | I VII.A | Toeplitz matrix T, shift Z: T−ZTZᵀ supported first row/column, rank≤2 (square finite); boundary row/column explicit. | Arbitrary matrix not Toeplitz. | Fast convolution structure certificate |
| ATC-W088 | WaveLib/ATC/FiniteKrylovMomentClosure.lean | Seed/Residual.identify_trace | V XX | If A satisfies monic polynomial degree r, sequences C A^k B obey r-term linear recurrence. Cayley–Hamilton gives r≤state dimension, no spectral inference. | Arbitrary h not satisfying recurrence. | Impulse extrapolation certificate |
| ATC-W089 | WaveLib/ATC/SparseMatrixProductSupport.lean | Seed/GraphCompiler.emit_correct | VII.A XVI | support(AB)⊆relational composition of supports, exact equality only with no cancellation (e.g. nonnegative entries); paths create possible dependency. | A=(1,1), B=(1,−1) kills output. | Compiler dependency graph provenance |
| ATC-W090 | WaveLib/ATC/DeadCodeViaAdjoint.lean | Seed/GraphCompiler.denote | XII XVI | For scalar output row c through A, input direction x irrelevant iff x⊥Aᵀc. Deleting a node correct only if downstream linear map annihilates its entire possible change. | Zero on one trace doesn't imply universal deletion. | Auditable declaration-style DSP pruning |
| ATC-W091 | WaveLib/ATC/DiscreteGradientEnergy.lean | LocalNoiseCone.mass_cover | II XIV | For finite cycle, Δx_i=x_{i+1}−x_i, Δ*Δ energy = Σ drop², null iff constant on cyclic connected graph; Fourier symbol 2−2cos angle with native DFT. | Noncyclic zero-fill yields boundary term. | Smoothness regularizer calibration |
| ATC-W092 | WaveLib/ATC/DiscreteSummationByParts.lean | Seed/Multirate.difference_sum | XIV XIX XXVIII | Finite interval Σ u_k(v_{k+1}−v_k)=boundary −Σ v_{k+1}(u_{k+1}−u_k), explicitly index endpoints. | Dropping boundary for nonperiodic ramp false. | Finite finite-difference adjoint |
| ATC-W093 | WaveLib/ATC/PoincareCycleSharp.lean | Seed/NativeFourier.dftBin_energy | II XXI | For n≥2 real mean-zero cycle traces, Σ\|Δx\|²≥4 sin²(π/n)Σ\|x\|² via exact finite Fourier symbol, first harmonic equality. | Constant mode invalidates positive bound. | Sharp drift-smoothing conditioning |
| ATC-W094 | WaveLib/ATC/DiscretePoissonCompatibility.lean | Seed/Recurrence.feedbackResidual | XII XIII XIX | Finite cyclic Laplacian equation Lx=b solvable iff Σ b=0, mean-zero solution unique; kernel constants, use finite Fourier or rank-nullity. | Nonzero total source impossible. | Baseline trend repair |
| ATC-W095 | WaveLib/ATC/RayleighQuotientRange.lean | Seed/EnergyBounds.crossInner_sq_le | II XVIII VII | For symmetric finite operator with supplied orthonormal diagonalization, min eigenvalue≤Rayleigh≤max, equality iff support only extremal eigenspaces. | Nonsymmetric operator can't assert same real eigensystem. | Modal amplifier sanity bounds |
| ATC-W096 | WaveLib/ATC/SpectralGapPerturbation.lean | Seed/SpectralRecovery.project_bin | II XVIII | For selfadjoint A,E, if x unit and A quadratic form ≥a, then (A+E) quadratic form ≥a−‖E‖op; strict a>‖E‖op ensures positivity. | Perturbation norm equal a can zero mode. | Certified filter stability under model error |
| ATC-W097 | WaveLib/ATC/RankOneResolventPole.lean | Seed/Recurrence.onePoleDCGain | IV XI | For diagonalizable A with supplied left/right factors, (zI−A)⁻¹ expansion over eigenprojections away from spectrum, each distinct nonzero projector yields simple pole; Jordan block can higher. | Nonsemisimple A with N≠0 pole order2. | Transfer pole multiplicity diagnostics |
| ATC-W098 | WaveLib/ATC/FiniteMomentSpectrumIdent.lean | Seed/SpectralRecovery.decode | IV XX XXVI.A | For n supplied complex modes with multiplicities, first n power sums determine elementary symmetric coefficients by Newton identities (char0), hence characteristic polynomial; no inference to true physical eigenvalues absent mapping. | Only n−1 power moments may miss constant term (n=2 ±1 vs ±2 share sum0). | Spectral inventory fingerprint |
| ATC-W099 | WaveLib/ATC/FramePotentialGap.lean | Seed/EnergyBounds.crossInner_sq_eq_iff | XIV XXII | For unit vectors u_i in d-dimensional real space, frame potential Σ\|⟨u_i,u_j⟩\|²≥n²/d, equality iff Gram operator scalar I (d>0), via trace-square and tight-frame criterion. | Repeated vector in d>1 gives strict gap. | Sensor diversity quantitative score |
| ATC-W100 | WaveLib/ATC/StableCertificateTransport.lean | Seed/Verification.safePipeline | VIII XXIX VI | If isometries U,V conjugate linear stages A and B by V A=B U, then input-output residual norms and gain bounds transport exactly; without isometry multiply condition factors explicitly. | Scaling U by2,V by1 breaks equal norms. | Cross-library signal proof migration |

## Native anchor receipts

Every anchor above was found by exact declaration name in the following immutable files.
All other current public imports were read in the reconnaissance; this table lists used modules only.

| Existing module | Git blob |
|---|---|
| [WaveLib/Cascade.lean](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/Cascade.lean) | `c83eeeb46b9a280f101c13e6abc3ffb95b6a8dc1` |
| [WaveLib/Chain.lean](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/Chain.lean) | `1809a7257a12e7387ce9b08f1506e01a77d91583` |
| [WaveLib/ClipRound.lean](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/ClipRound.lean) | `1b190dc3fad73ffee907a1d7f398df342de46ba1` |
| [WaveLib/LocalNoiseCone.lean](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/LocalNoiseCone.lean) | `3699de857dc08ebc54b78957b9858e7b5d19f275` |
| [WaveLib/Multipath.lean](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/Multipath.lean) | `1c13965d1dbe616db37fb69e76cb1305259fa713` |
| [WaveLib/Seed/AddressedRecovery.lean](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/Seed/AddressedRecovery.lean) | `5bc901fc3a2ab8a5c9b9af0cf62266247e836477` |
| [WaveLib/Seed/AffineRecovery.lean](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/Seed/AffineRecovery.lean) | `88f6729b62a7ae0718ff3d630a8dcd063af1ab23` |
| [WaveLib/Seed/DecisionCompression.lean](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/Seed/DecisionCompression.lean) | `2eaf019aa86a65a8e40843e1a7cb1bb880ed77c5` |
| [WaveLib/Seed/DriftRecovery.lean](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/Seed/DriftRecovery.lean) | `76833da47d21da263899cc02e1641b876f2508aa` |
| [WaveLib/Seed/EnergyBounds.lean](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/Seed/EnergyBounds.lean) | `ca6f6ac175de5c495a0a79c661050d494e9e4406` |
| [WaveLib/Seed/FIR.lean](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/Seed/FIR.lean) | `55ca8b8da6392a1cad4bbfe3131a600314204c21` |
| [WaveLib/Seed/Frequency.lean](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/Seed/Frequency.lean) | `80089defc927a3dd9d448a3639c2208720a8ef8b` |
| [WaveLib/Seed/GraphCompiler.lean](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/Seed/GraphCompiler.lean) | `c3b37533afcca5e6d78a72ed5beb6cbc2cafe5b6` |
| [WaveLib/Seed/Haar.lean](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/Seed/Haar.lean) | `f4bf539672b4bb95f81b6b927b1c9845d9beea2b` |
| [WaveLib/Seed/Metrics.lean](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/Seed/Metrics.lean) | `f8cfd4939b754a71d2305fccc2ed383339dd0a26` |
| [WaveLib/Seed/Multirate.lean](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/Seed/Multirate.lean) | `34e0ab32b99f1824bc5392a713873c6c579ba172` |
| [WaveLib/Seed/NativeFourier.lean](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/Seed/NativeFourier.lean) | `48b774666aa874b75db95590d79ffe3dd6bde775` |
| [WaveLib/Seed/Quantization.lean](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/Seed/Quantization.lean) | `0e6c0db5522ee53bb1c7faee215d69afd9cb74d7` |
| [WaveLib/Seed/Recurrence.lean](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/Seed/Recurrence.lean) | `9e98b55df62cda05f814ec3752387e518e7d90f4` |
| [WaveLib/Seed/Residual.lean](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/Seed/Residual.lean) | `ec3edbe1f9c17c581d405383f4fdb44acdb152d5` |
| [WaveLib/Seed/SparseRecovery.lean](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/Seed/SparseRecovery.lean) | `42eda5009ad1c930a71a0f160b19bd40e258ec06` |
| [WaveLib/Seed/SpectralBounds.lean](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/Seed/SpectralBounds.lean) | `0821879a61eb0a5835c4b6e8f763448b710e8d2e` |
| [WaveLib/Seed/SpectralRecovery.lean](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/Seed/SpectralRecovery.lean) | `bfaadc4377473dd7001915879233c890466b31b6` |
| [WaveLib/Seed/Verification.lean](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/Seed/Verification.lean) | `73142ae38a9f0661b23a58f2dde8050025aa81ff` |
| [WaveLib/Seed/WindowBounds.lean](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/Seed/WindowBounds.lean) | `1f95e7e9185c8803501b738e1a0c6153063be0b6` |
| [WaveLib/Windows.lean](https://github.com/Svyable/WaveLib/blob/04fcbd6f9b7675c4abf537b453a7a9e771b7eb74/WaveLib/Windows.lean) | `51d4b9c51db92a25dbc50b5fe8b98c3d395b5c82` |

## Paper-abstract receipts (all 39)

Each paper README is independently pinned below; this is a source-reading receipt, not proof certification.
The source links are to abstracts, not redistributed papers.

| Paper | Exact abstract blob |
|---|---|
| [I](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/I/README.md) | `9faf3e0cac4f7d6e1e32464b2c3df63a4b5c6725` |
| [II](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/II/README.md) | `72dd9f04360d76a90ac275fa3c23327f989a8940` |
| [III](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/III/README.md) | `aad1cd6f4c766f2ab1d214e668d7cb874f505232` |
| [IV](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/IV/README.md) | `8aac7fc6c970eca30934786de588025fb98b45aa` |
| [V](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/V/README.md) | `bb147c4c13ff8dc2f31a44e93a1852fb9f9f266a` |
| [VI](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/VI/README.md) | `fb60b3199ed044c53dfe7c0f38494a51e64a49ad` |
| [VII.A](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/VII.A/README.md) | `d168647a438fdba693522de8ebcb276951ff9630` |
| [VII.B](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/VII.B/README.md) | `32d1456e691a34f0573b354a919c0f762a69b714` |
| [VII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/VII/README.md) | `800c3d7423e606d3d052827302942b2da19392a5` |
| [VIII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/VIII/README.md) | `e9a14bd0e6082c3b611f4f551f2a64b026127ce3` |
| [IX](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/IX/README.md) | `42fab1bf29bbc35c3241de8798a5442744b495d2` |
| [X.A](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/X.A/README.md) | `8e5e46a21c3a953490b5f2af7ac354546df6730c` |
| [X](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/X/README.md) | `8fa9040b93ac983836b9754d0cc9ac06e82b5c3b` |
| [XI](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XI/README.md) | `ff5f0b128bf550331076f176ade8ee8d752b19bc` |
| [XII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XII/README.md) | `46533e362df9feffb8664ce3efdde72418af2cec` |
| [XIII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XIII/README.md) | `13f57c395e4c8f24c49ab079e487b2595995f9cc` |
| [XIV](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XIV/README.md) | `dac876e490c1f875a0b993564a5c63be19c27eee` |
| [XV](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XV/README.md) | `35209c9124df13d1b1e15a84fe261f8678b823ad` |
| [XV.A](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XV.A/README.md) | `3107680a45dbf235df222a58c64fad2ff3c17f17` |
| [XV.B](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XV.B/README.md) | `ba53a747f9e65916887928561dcd2910582fc9d3` |
| [XVI](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XVI/README.md) | `88e37a8f599108b8c4f0018dace0436bb1e0c2cd` |
| [XVI.A](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XVI.A/README.md) | `e95cba34c01aee40258fa7143ee9c683784ce538` |
| [XVI.B](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XVI.B/README.md) | `7debcae33b9a9cf27bd2dcac3bc8daa87f7cf88a` |
| [XVI.C](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XVI.C/README.md) | `ccad1e2b67dff7bfd83d906db53852caee30cd84` |
| [XVI.D](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XVI.D/README.md) | `0aaf8361664138255ca1797e513ae2ba1d563a82` |
| [XVII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XVII/README.md) | `a20a855a909e0a8c1b260ad7190e717a0ad427eb` |
| [XVIII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XVIII/README.md) | `df428c402a211fc888a937719a2c382c37d06c84` |
| [XIX](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XIX/README.md) | `12d1b1033a99f8c2366cc792b47f05f150e912a7` |
| [XX](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XX/README.md) | `91f0882fa9da944962ff6bf831a2c05569b16115` |
| [XXI](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXI/README.md) | `e96cd03a2ee625299ef84344118cefbac958c7c1` |
| [XXII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXII/README.md) | `6e8bcd66142d7781a9d290f9d905967d9a269569` |
| [XXIII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXIII/README.md) | `90c99b6bb052714aff8e469ef23805ea85686290` |
| [XXIV](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXIV/README.md) | `1a09010a50e0b62f20178c666c58e69dbc945c70` |
| [XXV](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXV/README.md) | `beb066747020e5c0372db5324b4daa42ad34a972` |
| [XXVI](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXVI/README.md) | `342a7a1921da953cdc1b901ce2ea05700fb2e320` |
| [XXVI.A](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXVI.A/README.md) | `a796ab354c5e0ea611c15588883ee5af48f74d90` |
| [XXVII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXVII/README.md) | `9680ab8b137ac7bd8acd85ae3b5f5532175ef0f4` |
| [XXVIII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXVIII/README.md) | `38c68be01f8402f0a16b19c46402a7a0dd2231ef` |
| [XXIX](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXIX/README.md) | `b66c601b534b3eb7aa9d9f06285d69f741cc7d3e` |

## Machine-count and review contract

A row is a durable research proposal. The table contains exactly 100 stable, unique IDs and
100 proposed leaves. Every row has a checked existing source anchor, primary paper label,
explicit mathematical scope, a negative or boundary control and a concrete native consumer.
Do not change any disposition solely because a file was written or a source abstract asserted
a result. Use exact proof receipts, source identity, dependency tracing and actual consumers.
