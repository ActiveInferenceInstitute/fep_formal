# From irregular observations to a quadratic decision

Two filters start with the same mean $2/5$ and variances 1 and 9. A
measurement of $11/20$ with unit noise variance and no elapsed time
moves their means to $19/40$ and $107/200$. The first is below $1/2$,
the second above. Two controls with decay $1/2$, centers 0 and $-1$,
common diffusion and zero fees have a risk gap $(1-2\mu)/4$ for a
target of zero. The observers now choose different actions. Changing
the measurement to $3/5$ gives an exact tie for the first observer.

[GaussianActions.lean](GaussianActions.lean) uses the repository's existing
[scalar OU Gaussian filter](../../lean/FepSketches/compositions/gaussian_filter.lean)
and [integrated quadratic loss](../../lean/FepSketches/compositions/gaussian_control.lean).
It complements the [variance study](../ou-filter/README.md) by following both
parameters and the resulting action. The record and its missingness pattern
are shared and fixed. Each step can have its own model and nonnegative
duration. Missing data cause prediction alone. A missingness indicator
that conveys information about the hidden state would need its own model.

## One reference trajectory

Write $a=\exp(-\lambda\Delta t)$ for the OU decay and $Q$ for the process
variance. Let $k$ be the inverse measurement variance, or zero for a
missing observation. For belief $p$ with mean $\mu_p$ and variance $v_p$
the predicted variance is $P_p=a^2 v_p+Q$. Put $D_p=1+kP_p$.
Use primes for updates, and $\delta$ for the other observer $q$ minus
the reference $p$. The exact identities are

$$
D_q\,\delta\mu'=a\,\delta\mu + ka^2\delta v(y-\mu'_p),
\qquad
D_pD_q\,\delta v'=a^2\delta v.
$$

The residual uses the updated **reference** mean. The term containing
$y$ vanishes when $k=0$. To propagate absolute mean and variance radii
$r,s$, use $D_q\geq 1+kQ$. Then `run_cover` bounds both differences after
any finite list by iterating

$$
r'=\frac{ar+ka^2s|y-\mu'_p|}{1+kQ},\qquad
s'=\frac{a^2s}{D_p(1+kQ)}.
$$

If the initial variances agree, `equal_variance` bounds the final mean
difference by its initial value times $\exp(-\sum_i\lambda_i\Delta t_i)$.
No bound on observation values is needed for that result.

## Action margins and an exact corner test

For each action $i$, let $d_i$ be the decay of its downstream OU
transition, $m_i$ the controlled mean from the reference belief, and
$z$ the common target. The integrated loss $R_i$ includes a fixed
action fee. For the gap $G=R_b-R_a$ put

$$
L=2(d_b(m_b-z)-d_a(m_a-z)),\qquad C=d_b^2-d_a^2.
$$

`gap_identity` gives $\delta G=L\delta\mu+C((\delta\mu)^2+\delta v)$.
A reference gap strictly greater than
$|L|r+|C|s+\max(0,-C)r^2$ for every rival certifies action $a$ for the
entire initial uncertainty set covered by the propagated radii.

When all control decays agree, `four_corners` gives a necessary and
sufficient test. A specified action wins strictly for every prior in a
closed rectangle of means and positive variances exactly when it wins
after filtering the four corners. The proof follows parameter segments.
Starting at a fraction $t$ along a segment from $p$ to $q$, the update
lands at fraction $tD_q/((1-t)D_p+tD_q)$ along the updated segment.
Each step preserves this property, and the final risk contrast is
affine when $C=0$. This interpolation concerns Gaussian parameters.
A mixture of Gaussian probability laws is generally outside the family.

The common-decay hypothesis matters. Take centers and target zero,
unit stationary variance, zero fees and decays $1/4$ and $3/4$.
Before any observations the gap is $(\mu^2+v-1)/2$. For means from
$-1$ to $1$ and variances from $1/4$ to $1/2$, the gap is positive
at all four corners and negative along the interior line $\mu=0$.

## Verification scope

From the repository root run `.venv/bin/python -IB specs/filter-actions/check_gaussian.py`.
[The rational checks](check_gaussian.py) compare 405 filtered beliefs
against joint conditioning via a separate block covariance solve. They
check 3,645 risk comparisons, parameter extrema and the examples above.
The four ticks correspond to durations $\log 2$, $\log 4$, zero and
$\log 8$ for unit rate. The checks use exact rational decays.

Use the [study replay](README.md#replay) for Lean. The proofs concern
finite lists of the closed Gaussian update, positive prior and sensor
variances, and a single terminal control. The underlying native posterior
identity holds almost everywhere under the evidence law. There is no
assumption that every singleton reading has positive probability.
