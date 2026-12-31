# Why cross-covariance changes the value of a sensor

Two sensors reduce uncertainty by exactly the same amount on each
coordinate. One is worth three times as much for a particular decision.

Let $X=(u,v)$ be uniform on the four sign pairs. A controller chooses any
real vector $a$ and pays the loss

$$
q(a-X),\qquad q(z)=z_1^2+z_2^2+(z_1+z_2)^2.
$$

The last term makes it costly to miss both coordinates in the same
direction. Sensor $+$ reports a hit with probability $(2+u+v)/4$.
Sensor $-$ uses $(2+u-v)/4$. Each reports a hit half the time. The optimal
action is the posterior mean. A miss negates the action shown below.

| Sensor | Action after a hit | Variance of each action coordinate | Covariance between coordinates | Expected saving |
| --- | --- | --- | --- | --- |
| $+$ | $(1/2,1/2)$ | $1/4$ | $1/4$ | $3/2$ |
| $-$ | $(1/2,-1/2)$ | $1/4$ | $-1/4$ | $1/2$ |

Both forecasts start at zero and the cost without a reading is four.
At a price of one per reading, only the first sensor earns its price.
A third sensor that reports whether the signs agree changes the posterior
but leaves the mean at zero after either report. Its decision value is zero.

## Continuous vector decisions

The [canonical Lean source](../../src/fep_formal/formal/compositions/vector_control.lean)
uses the repository's finite probability laws and kernels. A hidden state
may carry any finite vector of real observables. Write $\mu$ for the mean,
$C$ for its covariance matrix and $q_W(z)=\sum_{ij}W_{ij}z_i z_j$.
The identities allow any real matrix. For uniqueness, require $q_W(z)>0$
for every nonzero $z$. The theorem `coupled_positive` proves this for
$W=\operatorname{diag}(w)+B^\top B$ with strictly positive weights and
arbitrary rectangular $B$.

The expected quadratic loss decomposes exactly,

$$
R(a)=\sum_{ij} W_{ij} C_{ij}+q_W(a-\mu).
$$

This gives `minimum` and `unique` over the entire real vector space. After
observing $Y$, put $m(Y)=\mathbb E\left(X\mid Y\right)$. The theorem `joint_regret`
shows that any report-dependent action $a(Y)$ pays an extra
$\mathbb E\left(q_W(a(Y)-m(Y))\right)$ compared with $m(Y)$.
With positive weights in the sense above, `joint_optimal_iff` requires
agreement exactly on the reports with positive probability.
The [reverse kernel](../../src/fep_formal/formal/decision_risk.lean)
uses the prior as a fallback on impossible reports. Replacing a decision
at those reports cannot change the joint risk.

By `information_value` and `information_covariance`, the saving from
observing before acting is

$$
\mathbb E[q_W(m(Y)-\mu)] = \sum_{ij} W_{ij}\operatorname{Cov}(m(Y))_{ij}.
$$

It is strictly positive exactly when some supported report changes the
optimal action. This criterion concerns the specified quadratic decision.

## A correlated time series

Start with the same uniform prior. At each tick copy the last pair with
probability $1/2$, swap its coordinates with probability $1/4$, and
otherwise draw a common fair sign for both coordinates. The conditional
mean is $AX$, with diagonal $1/2$ and off-diagonal $1/4$. After prediction
the first cross-covariance is $1/4$. Now observe a hit with probability
$(4+2u+v)/8$ given the new pair. The first hit has probability $1/2$ and
moves the action to $(9/16,3/8)$. Keeping the old action would cost
an extra $171/128$ under that posterior.

For an arbitrary transition with affine conditional mean $b+AX_t$,
`forecast_update` gives the full expected covariance after the next
reading, conditional on the current information,

$$
\mathbb E\left(C_{t+1\mid t+1}\right)
= A C_{t\mid t} A^\top
+ \mathbb E\left(\operatorname{Cov}(X_{t+1}\mid S_t)\right)
- \operatorname{Cov}(m(Y_{t+1})).
$$

Here $S_t$ is the current hidden state. The process covariance can vary by
state. The equality averages over the next report. Individual reports can
increase conditional variance. For a realized reading with positive
evidence, `post_forward`, `innovation` and `filtered_regret` connect the
result to the [normalized forward filter](../../src/fep_formal/formal/temporal_inference.lean).
These are single-step identities that can be reapplied at each prefix.
They do not require a Gaussian approximation. The decision estimates the
current vector and does not alter the next transition.

## Limits on the action

With a positive diagonal loss, clip each posterior mean coordinate to
its allowed closed interval. For every feasible alternative $a$, the
excess loss over this clipped vector $z$ is at least $q_W(a-z)$.
The lemmas `clip_mem`, `box_regret` and `box_strict` give feasibility,
the bound and strict optimality.

Coupling can break this rule. For mean $(2,0)$ and the square $[-1,1]^2$,
clipping gives $(1,0)$, with excess two over the unrestricted optimum
under the opening loss. The feasible action $(1,1/2)$ reduces the excess
to $3/2$.

## Replay

Use the [project environment](../../CONTRIBUTING.md#environment) and
[pinned Lean setup](../../lean/README.md). From the checkout root run

```sh
uv run python scripts/_maint_build_formal_modules.py --check
(cd lean && lake --wfail build FepSketches.compositions.vector_control)
.venv/bin/python -IB specs/filter-actions/check_vector.py
```

The [exact rational checks](check_vector.py) compare recursive updates
with direct hidden-path sums at all 31 prefixes through four readings.
They check 60 covariance entries, 30 conditional regrets, the two sensors,
a zero-probability output, the parity report and 289 feasible actions.
The continuous optimum and general identities rely on the Lean proofs.
