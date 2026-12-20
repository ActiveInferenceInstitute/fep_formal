# How much contamination can a decision tolerate?

With a single uninformative report, the hidden bit is true one quarter
of the time. Predicting false minimizes zero-one loss. Suppose a fraction
$t$ of the joint law is replaced by an arbitrary distribution. How much
could an informed rival save by choosing a different action after the
replacement distribution becomes known?

Even putting all replacement mass on true leaves the original decision
optimal up to $t=1/3$. Its exact worst regret is
$\max(0,(3t-1)/2)$. Below the threshold the original margin protects
the decision. Above it the optimal action can change.

For the distinct problem of improving on a fixed baseline, see
[safe binary decisions](safe-report.md).

## Randomized action overlap

Let $p$ and $q$ assign distributions over a finite action set to each
report $y$. Their signed saving $G_{\mu}(p,q)$ is the expected loss of
$p$ minus that of $q$ under joint state and report law $\mu$. Write

$$
T_y=\frac12\sum_a |p(a\mid y)-q(a\mid y)|.
$$

This is total variation of the two **action** laws at one report.
Assume the loss range across actions at state $x$ is at most $B_x$.
Center the loss at the midpoint of the range. The signed difference
of two probability vectors sums to zero, so centering preserves the
contrast and bounds its magnitude by $T_y B_x$. A zero-one loss on
the actions whose probability decreases attains the row bound.

For a second joint law $\nu$, sum the signed contrasts against the
change of joint mass. This gives

$$
|G_{\nu}(p,q)-G_{\mu}(p,q)|
\le \sum_{x,y}|\nu(x,y)-\mu(x,y)|T_y B_x.
$$

The joint mass change is unhalved. For deterministic rules $T_y$ is
one exactly where the actions differ. This recovers the
[switching bound](switch-report.md) with a constant loss range.
Changing a fair bit to certainly true attains the new bound for every
switch probability when the old policy predicts false and the new one
predicts true with that probability.

Let $E_{\mu}(p)$ be the excess risk of $p$ over the Bayes risk.
Then $G_{\mu}(p,q)=E_{\mu}(p)-E_{\mu}(q)$. The target excess risk
of $p$ is bounded above by its source excess, plus the target excess
of $q$, minus the source excess of $q$, plus the transfer bound.
An upper bound on the comparator's target excess suffices. Dropping
the subtraction of its nonnegative source excess gives a weaker bound.

## Exact worst regret after contamination

Now fix the candidate $p$, a source joint law $\mu$, and a fraction
$0\le t\le1$. The new joint law is $(1-t)\mu+t\xi$ for an arbitrary
probability law $\xi$ on the same state and report pairs. The rival
can reoptimize under the new law. It sees the report before acting,
with no direct observation of the state.

Two numbers determine how a single rival action fares.

- $m(x,y,a)=\sum_b p(b\mid y)L(x,b)-L(x,a)$ is the saving on one cell
  from taking action $a$ instead of using $p$.
- $d(y,a)=\sum_x\mu(x,y)L(x,a)-\min_b\sum_x\mu(x,y)L(x,b)$ is the
  **joint** source regret of using $a$ at report $y$. It is zero at
  a null report. No conditional probability is needed.

The largest saving of any rival over all allowed replacement laws is

$$
(1-t)E_{\mu}(p)+
\max_{x,y,a}\{t\,m(x,y,a)-(1-t)d(y,a)\}.
$$

To see the upper bound, consider a replacement atom $(x,y)$ and an
arbitrary rival. Its source regret at all other reports is nonnegative.
Dropping those penalties leaves an average of the displayed scores over
its action distribution at $y$. Averaging over replacement atoms gives
the same upper bound for any $\xi$.

For equality put all replacement mass on a maximizing cell. Let the
rival use the maximizing action there and a source Bayes action on
every other report. The discarded penalties vanish. Thus a finite scan
certifies the worst case, even when randomized rivals are allowed.

The replacement can change the state marginal, the report marginal
and their dependence. A restriction such as a fixed state marginal
can rule out the maximizing atom. The result assumes an externally
specified contamination fraction and a known source law. It does not
estimate either one from a sample.

## Reproduce the checks

[DriftReport.lean](DriftReport.lean) imports the switching module.
[DriftReportChecks.lean](DriftReportChecks.lean) verifies the examples.

| Claim | Lean declarations |
| --- | --- |
| Action variation and sharpness | `tv_zero_iff`, `tv_bound`, `center`, `variation`, `attains` |
| Expected savings and deterministic restriction | `realized`, `transfer`, `hard_gain`, `hard_tv`, `hard_charge` |
| State-dependent ranges and excess risk | `localized`, `excess_eq`, `gain_excess`, `excess_transfer` |
| Contamination and attainment | `margin_eq`, `affine`, `against_atom`, `upper`, `witness`, `robust_iff`, `worst` |
| Exact examples | `sharp`, `scores`, `exact_budget` |

The [integer checker](check_drift_report.py) uses all 80 nonzero
two-state, two-report count tables with entries from zero through two.
Action probabilities and replacement masses are multiples of one half.
Contamination fractions run from zero to one in quarter steps. The two
loss tables are zero-one loss and the signed rows (3, 6, 4) and
(−4, −9, −7). The direct calculation reuses each deterministic rival's
risk across candidate rules and includes all point masses.

Across 1,440,000 candidate, fraction, replacement and rival combinations
over the source tables, the direct worst cases agree with the finite
scan. Dropping the source penalty strictly raises the predicted worst
case in 3,618 of 18,000 candidate, source and fraction settings.
Exchanging the states at just the second report gives 110,160 separate
randomized transfer comparisons. The nonzero bound is attained in
18,468. These finite grids include repeated laws and ties.

From the repository root with the pinned Mathlib cache available, run

    uv run python -IB specs/mathematical-foundations/check_drift_report.py
    bash specs/mathematical-foundations/verify_decision_policy.sh
