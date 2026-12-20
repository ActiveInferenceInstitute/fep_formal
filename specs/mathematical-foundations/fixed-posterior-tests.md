# How many decisions certify recovery before the channel is known?

Fix a finite state prior and a sensor. Count the **distinct posteriors**
of its positive-probability reports. Call this number $m$. A second device
will process the reports in some unknown way. We want to choose the loss
tables now, then check whether the best expected loss changes for any
of them when the device arrives.

**At most $m-1$ fixed binary decisions suffice, independently of the
device's output alphabet. For a binary hidden state exactly $m-1$ are
necessary.** Both claims allow randomized devices, repeated posteriors
and null reports. In particular a constant posterior needs no tests.
The losses can all take values in $[0,1]$. The lower bound even allows
arbitrary real losses.

This strengthens the [output-specific tests](decision-sufficiency.md),
which remain useful for quantitative estimates when their prices are
easy to compute. Both results assume a known direction of processing
$X\\to Y\\to Z$. They certify recovery on the prior support.

## First characterize every successful test family

Write $b_y$ for the posterior given fine report $y$. A binary test has
conditional loss difference $d(y)$ between its two actions. Call a
family separating when every pair of distinct occupied posteriors has
a test with **strictly opposite signs** at the pair. A tie gives no
separation.

* A test loses value exactly when some output receives positive mass
  from two reports with opposite signs. The optimal action before
  pooling then depends on which report occurred.
* Recovery holds exactly when no output mixes different occupied
  posteriors. In this case a decoder can draw a report according to
  the conditional law of $Y$ given $Z$.
* Thus a separating family works for every device. Conversely, for
  a missed pair, merge just those two reports and keep the rest. That
  device passes the entire family despite losing information.

The converse only needs devices with the original alphabet as codomain.
An audit restricted to one smaller output alphabet may have different
requirements.

## Constructing the family

Pick any two different beliefs in a set of size at least two. Choose a
state where they differ. Pick a price strictly between the two probabilities
that is different from that coordinate of every belief in the set. One
action pays the state indicator, the other the price. Split the set
according to the sign of the conditional loss difference. Both subsets
are nonempty. Recurse on each and keep **all** the tests. This procedure
designs the family before any channel is inspected. For subset sizes
$a,b$, the count is at most $1+(a-1)+(b-1)=a+b-1$.

For a bit, sort the occupied probabilities of state one. Any two-action
loss difference is affine in this probability. It can change sign
strictly across at most one adjacent interval. Every interval needs
a witness because neighboring reports can be merged in isolation.
Tests at all adjacent midpoints meet the lower bound. This argument
also shows why a test priced at an endpoint can miss information loss.

Even a fair hidden bit admits no finite bound independent of the sensor.
Choose an index $i$ uniformly from $0$ through $n$ and output it together
with a bit agreeing with the state with probability $i/(n+1)$.
The reports $(i,1)$ alone yield $n+1$ distinct posteriors of positive
mass. The family must therefore have at least $n$ tests.

In more dimensions the upper bound can be loose. Four pure states admit
two binary tests, one for each bit of an injective two-bit state code.
In general at least $\\lceil\\log_2 m\\rceil$ tests are necessary since
choosing a sign for every tie must leave distinct sign words. Determining
the exact minimum for a given higher-dimensional point set is a separate
geometric optimization problem.

## Converting a small test loss into a risk guarantee

For test $t$ at beliefs $i,j$, define $s_t(i,j)$ to be the smaller
absolute conditional gap when their signs are strictly opposite, and
zero otherwise. Pick nonnegative weights satisfying

$$
\\mathrm{TV}(b_i,b_j)\\le\\sum_t w_t s_t(i,j).
$$

Such weights exist for a finite separating family. Let $T_t$ be the
increase in optimal risk of test $t$. Then

$$
\\mathbb E_{Y,Z}\\,\\mathrm{TV}(b_Y,b_Z)\\le 2\\sum_t w_t T_t.
$$

To see this, condition on an occupied output. Draw $i,j$ independently
from its fine report distribution. The posterior at that output is
the mean of $b_j$, so convexity bounds the mean distance to it by the
mean pair distance. One orientation of the separating margin is
$\\min(d_t(i)^+,d_t(j)^-)$ with $u^-=\\max(0,-u)$. Its expectation
is bounded by the smaller expected positive and negative gap. This
is precisely the conditional pooling loss. The reverse orientation
contributes the same bound. Average over outputs. The left side is
the [local charge](adaptive-recovery.md) used at each node of a
feedback policy and bounds decision regret for losses in $[0,1]$.

### One explicit calibration

The executable checker uses a second construction. Number the state
coordinates from $0$ to $k-1$. Project each posterior onto a statistic
proportional to $(1,r,\\ldots,r^{k-1})$, scaled to $[0,1]$. Try positive
integers $r$ until the projections are distinct. Each pair excludes at
most $k-1$ integers by the polynomial root bound. Sort the beliefs by
their projections $u_i$. For each adjacent gap use the midpoint price
and weight

$$
w_i=\\frac{2\\,\\mathrm{TV}(b_i,b_{i+1})}{u_{i+1}-u_i}.
$$

For a pair straddling that cut the margin is at least half the gap.
Sum over intervening cuts and use the triangle inequality. Small
projection gaps can make this bound weak. For two pure posteriors of
masses $1-\\epsilon$ and $\\epsilon\\le1/2$, complete erasure gives
actual charge $2\\epsilon(1-\\epsilon)$ and bound $2\\epsilon$.
Their ratio tends to one. No smaller universal factor works for this
calibration.

## Proof and verification boundaries

| Statement | Lean source |
| --- | --- |
| Exact separation criterion, single-pair obstruction and overlap bounds | [PosteriorSeparation](PosteriorSeparation.lean) |
| General coordinate split and a fixed family for every finite channel | [PosteriorDesign](PosteriorDesign.lean) |
| Affine crossing and midpoint witnesses | [PosteriorThresholds](PosteriorThresholds.lean) |
| Exact binary count including duplicate and null reports | [BinaryTestCount](BinaryTestCount.lean) |
| Unbounded test counts at a fixed fair prior | [UnboundedTests](UnboundedTests.lean) |
| Conditional dispersion and weighted margin bound | [AuditBudget](AuditBudget.lean) |

The averaging over outputs, sign-word count, projection construction
and sharpness limit above are analytical arguments. The Lean upper
bound uses coordinate splits directly. The [exact checker](check_posterior_tests.py)
tests the alternative projection on 432 experiments. It evaluates 351
binary decisions in total and agrees with a separate reverse-channel
calculation in every case, including 219 recoverable cases. It also
removes one cut at a time in 45 counterexamples and checks four rare-event
ratios.

```bash
bash specs/mathematical-foundations/verify_decision_policy.sh
uv run python -IB specs/mathematical-foundations/check_posterior_tests.py
```
