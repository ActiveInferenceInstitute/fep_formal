# How much can a change of sensor affect an entire plan?

A planner samples a plan once from a one-step expected free energy (EFE)
posterior. Each plan specifies a finite tree of subsequent controls.
Suppose the planner's observation model changes and the controller now
receives noisy reports. The change in terminal risk has two sources.
Different plans may be selected, and a selected plan may execute
differently.

## A bound that avoids double counting

Let $P,Q$ be the old and new laws over plans. Let $f_a,g_a$ be the two
expected terminal losses conditional on plan $a$. The loss, which can
depend on the plan, final state and report history, takes values in
$[0,1]$. If $|f_a-g_a|\\le B_a$, define

$$
m_a=\\min(P_a,Q_a),\\qquad
v=1-\\sum_a m_a=\\tfrac12\\sum_a |P_a-Q_a|.
$$

Then

$$
|P f-Q g|\\le v+\\sum_a m_a\\min(1,B_a).
$$

Subtract $m$ from both laws. The two residual expectations each lie in
$[0,v]$, so their difference costs at most $v$. The remaining term
is the difference on shared mass. This proves the bound for arbitrary
mixtures. Use the [feedback budget](adaptive-recovery.md) for each $B_a$
when a controller reconstructs reports with the nominal filter. Every
budget uses the reach probabilities of its own original tree.

## Computing the selection term from EFE changes

Write $D_a$ for the [change in one-step EFE](policy-distortion.md).
Take $d\\ge0$ bounding $\\gamma(D_a-D_c)$ for every ordered pair of
plans with positive prior. The shared policy prior can have zeros. The
one-step models satisfy the library's full-support hypotheses. Their
log odds identity gives

$$
P_a Q_c \\le e^d Q_a P_c.
$$

This inequality also holds when either plan has zero prior. Multiply by
$u_a(1-u_c)$ for any $u$ in $[0,1]$ and sum over both indices.
With $x=Pu$, $y=Qu$ and $r=e^{d/2}$, the result is
$x(1-y)\\le r^2y(1-x)$. Completing the square yields

$$
(1+x-y)^2+(r^2-1)(x+y-1)^2 \\le r^2(1-x+y)^2.
$$

Take square roots after dropping the nonnegative middle term, then
exchange the two laws. For the test $u_a=1$ when $P_a\\ge Q_a$ and zero
otherwise this proves

$$
v \\le \\delta=\\frac{e^{d/2}-1}{e^{d/2}+1}=\\tanh(d/4).
$$

This is the finite policy specialization of the sharp Hilbert metric
bound of [Cohen and Fausti](https://arxiv.org/abs/2309.02413), using
half the sum of absolute differences as the convention for total
variation. The Lean proof uses the exponential expression. For a common
execution bound $B_a\\le b\\le1$, substitution gives

$$
|P f-Q g|\\le b+(1-b)\\delta.
$$

The term $1-b$ matters when both kinds of change are large. Zero execution
cost recovers the selection bound. A common EFE shift gives $d=0$ and
leaves only the execution cost. The planning sensor and the sensors
encountered while executing a plan may differ. The theorem uses a single
choice of plan. Recomputing an EFE posterior at every history would
require a separate argument.

## One example attains both the selection and shared-mass bounds

In the [split-label example](policy-distortion.md) change prior odds
to $2$ and set precision to $4$. The EFE gap increases by
$\\tfrac12\\log 2$, so the odds fall from $2$ to $1/2$. The posterior
laws are $P=(2/3,1/3)$ and $Q=(1/3,2/3)$. Here $d=2\\log 2$ and
$v=\\delta=1/3$.

* Plan A runs the [two-step bit controller](adaptive-recovery.md).
  Score one for ending in state zero. Its original mean is $1$, its
  simulated mean is $1/2$ and $B_A=1/2$.
* Plan B uses constant sensors with no garbling and a constant zero
  score. Its means and $B_B$ are zero.

The overall score drops from $2/3$ to $1/6$. The shared-mass bound
is $1/3+(1/3)(1/2)=1/2$, exactly the observed change. Replacing both
budgets by $1/2$ gives the weaker bound $2/3$.

## Verification

[PolicyStability.lean](PolicyStability.lean) proves the compression,
Bernoulli inequality, mixture comparison and EFE specialization.
[MixtureRecovery.lean](MixtureRecovery.lean) proves the overlap identity,
the two joint bounds and the end-to-end theorem `select_then_run`.
[MixtureRecoveryChecks.lean](MixtureRecoveryChecks.lean) prints their
axiom dependencies. The [exact checker](check_mixture_recovery.py)
replays the example and tries 5,166 rational tilts and 15,498 conditional
comparisons including zero prior masses. The counts include repeated
normalized laws from different weights.

```bash
bash specs/mathematical-foundations/verify_decision_policy.sh
uv run python -IB specs/mathematical-foundations/check_mixture_recovery.py
```
