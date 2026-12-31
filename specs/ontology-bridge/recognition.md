# How far can recognition move the score?

Keep the evidence and future model fixed. Can changing recognition
make a trial and separate optimization favor different models?
In five of the eight [exchange experiments](fixtures/formal-exchange.json)
the answer is yes. Each has an explicit
rational witness. In the remaining three, even a real-valued recognition
law cannot produce a strict reversal.

From the FEP_Formal checkout, run

```sh
uv run --locked python -m specs.ontology-bridge.recognition
uv run --locked pytest -q -n 0 --no-cov tests/test_recognition_range.py
uv run --locked pytest -q -n 0 --no-cov tests/test_state_resolution.py -k 'recognition_range or reversal_endpoint'
```

The first command checks the products and prints JSON. The second checks
the endpoints independently using marginal KL differences. The last
command needs the [Lean workspace](README.md#check-the-examples-in-lean).
It checks 20 general theorems and four distinct witness models.
Two partition cases become identical after replacing recognition.
The [generator](recognition_probe.py) checks this equality before
sharing a proof. Lean checks the six absolute scores, both minimum
bounds and the opposite signs in each model. The test audits all 76
declarations and rejects a change admitting an endpoint tie.
An independent reader asks Lean to check eight tables in each
witness namespace by definitional equality, including the recognition
law, the cell trial and the Bayesian lift. This distinguishes the two
partition trials even though they have the same reversal direction.

## What varies

Use the [one-step conditional GFE comparison](README.md#what-determines-the-sign)
for one policy. Costs are in nats. Each gap is **grouped minus fine**, so
a negative sign favors grouping. The observed joint slice $j$ gives
posterior $p=j/\sum_i j_i$. Only the recognition law $q$ varies, with
$q_i=0$ whenever $p_i=0$. The prediction $r$ can differ from $p$.
Fix the stochastic grouping $C$ from states to cells, the sensor $A$,
preferences $c$, and a trial cell law $b$ supported by $t=rC$.
Preferences must be positive on reports reachable from the prediction.

There are two Bayesian reverses here. $R_p$ conditions the **observed**
posterior on a cell. $R_r$ expands **future** cells using the prediction.
The fine trial is $bR_r$. For independent minima each model may choose
any trial supported by its own prediction. The [minimum comparison](Minimum.lean)
writes the two gaps as

$$
\Delta_{\rm trial}=x-d(q),\qquad
\Delta_{\rm min}=y-d(q),\qquad
d(q)=D(q\Vert p)-D(qC\Vert pC).
$$

The nonnegative future penalties $x$ and $y$ are independent of $q$.
A change of $q$ moves both gaps by the same amount. The interval of
attainable *pairs* is a line segment.

## Compute the endpoints

For each state with $p_i>0$, calculate its expected posterior surprisal

$$
\ell_i=\sum_{z:C_{iz}>0} C_{iz}\log\frac{(pC)_z}{p_i C_{iz}},
\qquad M=\max_{i:p_i>0}\ell_i .
$$

This is exactly $d(\delta_i)$. A null cell has no contribution. Write
$H_q(S\mid Z)$ for conditional entropy under $q_i C_{iz}$. The
[recognition proofs](Recognition.lean.in) give

$$
d(q)+H_q(S\mid Z)=\sum_i q_i\ell_i,\qquad
\{d(q):q\ll p\}=[0,M].
$$

The first equality subtracts the optimal decoding log loss from the
loss of decoding with $R_p$. The upper endpoint is attained precisely
when every recognized state maximizes $\ell_i$ **and** every cell of
positive $qC$ mass identifies one recognized state. For example, when
two maximizing states send mass to a common cell, a mixture of the two
falls short. A supported point mass always attains its own point loss.
The path from $p$ to a maximizing point stays supported. Both marginal
KL terms are continuous along it, including at the endpoints. This
proves attainment of every intermediate loss without a monotonicity
assumption.

Consequently the sharp lower bound on the optimized gap is $y-M$.
A strict reversal exists precisely when

$$
x\ne y \quad\text{and}\quad \min(x,y)<M .
$$

Indeed $d(q)$ must lie strictly between the penalties. When $M$ equals
the smaller penalty there can be a tie at the maximum, and no reversal.
The theorem concerns real laws. A rational value of $\exp(Dd)$ need
not come from a rational law on the path.

## Locate both ties along one segment

Move recognition from the posterior to a fixed supported law $w$.
Write $q_a=(1-a)p+aw$ for $0\le a\le1$ and $D_*=d(w)$.
The [mixture identity](Sensitivity.lean.in) gives, for $0<s<a$,

$$
d(q_s)\le (s/a)d(q_a).
$$

Equality of the forward and recovered laws at any positive parameter is
equivalent to recovery at $w$. Thus if $D_*=0$, the loss is identically
zero. Otherwise it is positive at every positive parameter and increases
strictly. Continuity now gives a unique parameter for each loss in
$[0,D_*]$. This conclusion uses no assumption of full support.

Let $l=\min(x,y)$ and $h=\max(x,y)$. The [interval theorem](Reversal.lean.in)
gives the complete set where the two gaps have opposite signs.

| Condition | Parameters | Endpoints |
| --- | --- | --- |
| $x=y$ or $D_*\le l$ | Empty | A tie cannot reverse a ranking |
| $l<h\le D_*$ | $(a_l,a_h)$ | $d(q_{a_l})=l$ and $d(q_{a_h})=h$ |
| $l<D_*<h$ | $(a_l,1]$ | The larger penalty is never reached |

In the middle case $a_h=1$ precisely when $h=D_*$. The final point
then ties. Every nonempty interval contains a rational parameter strictly
between zero and one. For rational $p$ and $w$ the resulting law is
rational too. This gives a rational witness without requiring any
particular intermediate value of the loss to have a rational preimage.

### Which parameters change the choice?

Choose $w$ as the first maximizing point in zero-based state order.
Each pair below encloses one unique tie strictly between its entries.
For example, `partition-predictive` has its trial tie just above
$0.71240719$. It shares the optimized tie with the other partition
experiments because they share a future model. The trial has changed.

| Experiment | State | Trial tie | Optimized tie |
| --- | --- | --- | --- |
| `partition-posterior` | 0 | (0.48670216, 0.48670217) | (0.79870888, 0.79870889) |
| `partition-mismatch` | 0 | (0.48670216, 0.48670217) | (0.79870888, 0.79870889) |
| `partition-predictive` | 0 | (0.71240719, 0.71240720) | (0.79870888, 0.79870889) |
| `overlap-asymmetric` | 1 | (0.39042005, 0.39042006) | (0.39292348, 0.39292349) |

In these rows the trial favors grouping and the independently optimized
models favor the fine resolution strictly between the ties. In
`overlap-blind`, the direction reverses. The minimum ties at $0$, the
trial at $1$, and every interior parameter gives a reversal. The three
other experiments have none, even off this segment. The [boundary
proofs](EdgeCases.lean.in) keep the distinct posterior and prediction
of `null-cell`.

### Check the numerical bounds in Lean

The [search](crossings.py) uses rational bounds on logarithms and
bisection on a grid of $10^8$ intervals. It reports `unresolved` when
the available bounds cannot decide a comparison. The [independent
test](../../tests/test_recognition_crossings.py) checks the enclosing
intervals and finds 219 strict reversals across the eight grids
$a=k/128$, $0\le k\le128$. Only one grid point lies in the asymmetric
interval. A count alone could miss a wrong endpoint.

The [Lean generator](tick_probe.py) takes the proposed endpoints and
checks them by a different calculation. Write $F(u)=u\log u$, with
$F(0)=0$. For the partition and asymmetric paths, respectively, the
[loss identities](RayFormula.lean.in) are

$$
\begin{aligned}
4d(q_a)&=F(1+3a)+F(1-a)-2F(1+a),\\
8d(q_a)&=2F(1+3a)+6F(1-a)-3F(1+a/3)-5F(1-a/5).
\end{aligned}
$$

Lean checks the trial penalties from the two absolute future scores
and uses the [algebraic minima](optima.md) for $y$. To enclose each
positive logarithm, [reduce its argument](LogRange.lean.in) by powers
of $9/8$ after taking a reciprocal when needed. For the remaining
argument $(1+z)/(1-z)$, use twice the first five odd powers divided
by their exponents. The remaining sum lies between zero and
$2z^{11}/(1-z^2)$. Four strict comparisons then suffice for
[`Bracketed`](CrossingBand.lean.in), which names the two zero sets
and the strict sign change for every parameter and common surprisal.

From the prepared checkout, print the search results and proof source,
then compile the independent consumer. Its negative control moves one
bracket by $10^{-8}$ and recomputes all its logarithm bounds. Lean must
reject the false comparison. The checked claims concern these inputs
and intervals. The Python search algorithm remains outside the proof.

```sh
uv run --locked python -m specs.ontology-bridge.crossings
uv run --locked python -m specs.ontology-bridge.tick_probe
uv run --locked pytest -q -n 0 --no-cov tests/test_recognition_crossings.py
uv run --locked pytest -q -n 0 --no-cov tests/test_state_resolution.py -k crossing
```

## Check the witnesses

The [reader](recognition.py) reports positive factors $\exp(Du)$ with
an integer scale $D$ on each record. Compare factors with one to read a
sign. Use each witness's own scale. Each proposed $q$ below changes
only recognition. The reader checks the two observed scores by forming
$\prod_{q_i>0}(q_i/j_i)^{Dq_i}$ and its grouped counterpart. Their
ratio gives $\exp(Dd)$. The future penalties come from the
[verified comparison](thresholds.py) of the original example.

| Experiment | $M$ | Witness $q$ | Trial favors | Minimum favors |
| --- | --- | --- | --- | --- |
| `overlap-asymmetric` | $\frac12\log 15$ | $(7/10,1/15,7/30)$ | Grouped | Fine |
| `overlap-blind` | $\log 2$ | $(3/4,1/4)$ | Fine | Grouped |
| `partition-mismatch` | $\log 2$ | $(0,3/5,2/5)$ | Grouped | Fine |
| `partition-posterior` | $\log 2$ | $(0,3/5,2/5)$ | Grouped | Fine |
| `partition-predictive` | $\log 2$ | $(0,3/5,2/5)$ | Grouped | Fine |

In `overlap-asymmetric` the maximizing state splits equally over the
cells. Its conditional probabilities are $1/3$ and $1/5$. The factors
certify $x<d<y$ even though the three values round to 0.19 nats.
In `overlap-revealing` the smaller penalty and $M$ are both $\log 2$.
In `null-cell` and `revealing-optimum` the maximum is zero.

The report separates the interior loss chosen by `strict_reversal`
from the law in `rational_witnesses`. They may have different losses.
A `possible` conclusion works throughout the enclosed range of $y$.
An `impossible` conclusion excludes a strict reversal throughout it.
An `unresolved` comparison needs more evidence. The two entries of
`minimum_range` enclose $y-M$ and $y$ respectively. An interval
straddling a tie may be inconclusive even if the exact answer is a tie.

## When can the grouped minimum never be lower?

Now impose two extra hypotheses. The forecast equals the posterior
($r=p$), and the future sensor reports the state exactly. For each
occupied cell write $h_z=H(R_p(z,\cdot))$ and let $h=H_p(S\mid Z)$.
There are two independent checks.

1. Every supported state has $\ell_i=h$.
2. Every occupied cell has $h_z=h$.

The [perfect-report proofs](Perfect.lean.in) show that together these are
necessary and sufficient for $\Delta_{\rm min}\ge0$ for **every**
supported recognition and every admissible preference. No optimizer
is needed for the checks. In the JSON, `perfect_controls` uses this
separate model. Its grouping can be stochastic.

To see necessity, take $c=p$. The fine forecast attains zero future
cost. The cell forecast attains $h$, so $y\le h$. The $p$-weighted
average of the point losses is $h$. If any point loss differs from
$h$, a maximizing state gives $d>h$. Otherwise every supported point
gives $d=h$. Equality $y=h$ requires the cell forecast to minimize its
cost. The fixed-point condition on occupied cells then forces the
entropies $h_z$ to agree. Thus if either check fails, use $c=p$ and
the point identified by `counterexample_state` to get a strictly
lower grouped minimum. Lean allows $c=p$ on sparse support. The two
exchange readers require positive preferences on every report, so
restrict the perfect experiment to supported states and their reports
before replaying such a counterexample. The lost rows carry no mass.

For sufficiency, the state test gives $d=h-H_q(S\mid Z)$. The cell
test makes the within-cell information $h$ at every supported trial.
The future decomposition gives $y\ge h$. Theorem `perfect_gaps` yields

$$
\Delta_{\rm trial}=H_q(S\mid Z)+D(b\Vert t)-D(bR_p\Vert p),\qquad
\Delta_{\rm min}=H_q(S\mid Z)+(y-h).
$$

Both extra terms are nonnegative. In the [shared-state model](reference.md),
$h=\log 2$. The optimized gap can vanish only when the recognized
state is determined by its cell and preferences equal the forecast.
Those two conditions also suffice.

| Control | State check | Cell check | What happens at $c=p$ |
| --- | --- | --- | --- |
| One cell, $p=(1/3,2/3)$ | Fails | Passes | Recognizing the rarer state gives $\exp(3\Delta_{\rm min})=1/4$. |
| Erasure with probability $1/2$, fair $p$ | Passes | Fails | Both point losses equal $\log(2)/2$. Moving blank probability from $1/2$ to $1/3$ gives a trial with $\exp(2\Delta_{\rm trial})=8/9$ at a point recognition. |
| Symmetric grouping with error $1/4$, fair $p$ | Passes | Passes | Reverse rows have unequal masses, yet both lists are constant. |
| Shared middle state | Passes | Passes | Any point recognition reaches the tie. |

For the erasure control the two identifying cells share the remaining
mass equally. The lifted trial and the optimal fine future law both equal
$p$, so the strict trial comparison also bounds the optimized gap from above.
These controls use the same finite score conventions as the exchange.
They add no ontology terms, release claims or changes to the examples.
