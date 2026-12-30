<!-- SPDX-License-Identifier: CC0-1.0 -->
# Choosing measurements under worst-case error

## Unknown gain with a drifting baseline

For a known real template $y$, the observed samples satisfy $x_i = g y_i + b + e_i$.
The gain and constant baseline can be any real numbers. Assume $\sum_i e_i^2 \le E$
and $E\ge 0$. Write $V=\sum_i(y_i-\bar y)^2$.

When $V>0$, the smallest possible uniform absolute gain error is
$\sqrt{E/V}$. Center the template and the observation and divide their inner
product by $V$. The least-squares loss identity certifies the upper bound.
For the lower bound, take opposite gains of the claimed magnitude, cancel
the two means with different offsets and cancel the centered traces with
noise. Both experiments return the same zero trace. A constant template
can hide every gain even at zero noise.

At peak limit $B$, $V\le NB^2$. For positive length, equality requires
a zero mean and saturation of every sample. For example, the pair
$(-1,1)$ has $V=2$. The constant pair $(1,1)$ has the same total energy
and $V=0$. See [energy_minimax_iff and design_ceiling](../../WaveLib/Seed/AffineRecovery.lean).

## Which Fourier bin should the instrument read?

Take any nonempty complex array with unnormalized DFT $X$, bounds
$|X_k|\le A_k$, and absolute measurement error at most $E_k$ on each
query. Both bounds are nonnegative. Every combination of complex values
and perturbations in those discs is allowed. The loss is the **sum**
of squared complex time-sample errors.

If the set of observed bins is $S$, put $r_k=\min(A_k,E_k)$ on $S$
and $r_k=A_k$ elsewhere. The exact worst-case loss is

$$
R(S)=\frac{1}{N}\sum_k r_k^2.
$$

Keep a reading only if its error budget is no larger than the prior
amplitude bound. Set the other coefficients to zero, then apply the
normalized inverse transform. Parseval gives the bound including the
factor $1/N$. On all-zero replies, spectra with coefficients $+r_k$
and $-r_k$ both fit. The average loss against these two signals equals
$R(S)$ plus the energy of the proposed reconstruction. No decoder can
beat the bound on both. See [pair_identity and fixed_iff](../../WaveLib/Seed/SpectralRecovery.lean).

A deterministic decision tree can choose its next bin from all earlier
readings and stop early. A repeated query can have a new admissible error.
Follow its all-zero branch to a leaf. The two spectra above force that
same branch and the same output. Hence **some fixed mask is at least
as good in the worst case**, even for arbitrary constraints on the set
of distinct queried bins. The converse explicitly builds a decision
tree from a list of measurements. See [adaptive_iff](../../WaveLib/Seed/AdaptiveRecovery.lean).

For a cardinality budget, rank bins by $A_k^2-\min(A_k,E_k)^2$.
The threshold certificate allows ties. With one measurement there is
a strict penalty for ranking by amplitude alone.

| Bin | Amplitude cap | Error cap | Squared saving | Worst loss if read alone |
|---|---:|---:|---:|---:|
| 0 | 5 | 5 | 0 | 14 |
| 1 | 4 | 1 | 15 | 9 |
| 2 | 1 | 1/2 | 3/4 | 55/4 |

The examples `three_bins` and `largest_bin_fails` check the optimal
threshold and the loss at bin 0. These results use complex inputs.
A conjugate-symmetric spectrum, stochastic errors, or observations of
linear combinations of bins would require separate arguments.

## When adaptive measurements do help

The conclusion changes when one bin locates another. In the
[addressed family](../../WaveLib/Seed/AddressedRecovery.lean), an array has
one header and $n$ payload positions. The header gives the index of the
unique active position. Its unknown complex value has modulus one. All
other payload bins vanish. These observations are noiseless.

For $n > 2$, read the header and then the indicated bin. Those two
readings recover the whole signal. A fixed schedule has to include every
payload position. If it omits one, putting either sign of a unit value
there gives the same readings. Parseval makes the resulting lower bound
$1/(n+1)$ on total squared sample error. Reading just the header and
predicting a zero payload attains that loss. At $n$ fixed reads, all
payload positions reveal the header as well.

The quantifiers matter. This is a family of coupled spectra. Independent
per-bin magnitude caps alone cannot express the address relation. The two
experiments use the same DFT, loss and query semantics.
