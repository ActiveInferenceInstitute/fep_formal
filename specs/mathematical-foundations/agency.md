# When is sensing worth its cost?

Imagine an agent with a perfect observation of a fair binary state. In one
task it can correct a tracking error. In another it can choose a position.
Increasing the probability that the command changes the external process
has opposite effects in the two tasks.

This is a finite decision problem with explicit loss units. Its results
give criteria for adaptive behavior within a model. They do not define
a universal measure of intelligence or establish empirical market behavior.

## Two tasks, one sensor

Write $w$ for the probability that the driven branch replaces the passive
branch. Define the value of a report as the reduction in minimum expected
loss when the chosen action may depend on the report. At a tie either
minimizer is allowed. Both tasks start with a fair bit and two actions.

* In tracking, a successful command incurs unit loss for a mismatch.
  A failed command has the same cost for either choice. In the example
  this cost is zero. A fixed command mismatches half the time, while the
  informed command matches. The value is $w/2$.
* In the price example the position is always filled. Only its impact on
  the quote is uncertain. The alternatives are flat and long one unit.
  Given upward motion the long position costs $-7/4+2w$. Given downward
  motion it costs $9/4+2w$. A fixed choice stays flat. With a perfect
  sensor the agent goes long only when the expected cost is negative.
  The value is $\max(7/8-w,0)$.

These loss scales are illustrative. The direction of change within each
task is the comparison of interest. The second task treats adverse impact
as mandatory at the specified probability. If an agent can choose a lower
level of impact, the feasible policy set changes.

See [the closed examples](../../src/fep_formal/formal/agency_witness.lean)
under `tracking_value`, `exposure_value` and `perfect_gain`. The rational
[regression cases](../../tests/test_jet_control.py) independently enumerate
the trade branches at 33 probabilities.

## What authority buys

Let $X$ be the hidden state, $Y$ a report and $A$ an action. The normalized
finite kernel $K(y|x)$ supplies the report before the action. The passive
transition $B$ and the controlled transition $D_a$ define

$$
K^w_a(x'|x)=(1-w)B(x'|x)+wD_a(x'|x),\qquad 0\le w\le1.
$$

For loss depending only on the terminal state, the current conditional
cost has the form $C_w(y,a)=(1-w)b(y)+wC(y,a)$. The passive term drops
out of every action comparison. Theorems
`gain_scales` and `sensing_times_control` in the
[adaptive value module](../../src/fep_formal/formal/adaptive_value.lean)
give $V(K,C_w)=wV(K,C)$ in the corresponding state-cost problem.
Joint-weighted decision rows keep null reports harmless.

The [finite-action bridge](AgencyDecision.lean) equates this definition of
gain with the separately developed [finite decision value](finite-actions.md).
After a stochastic coarsening $G(z|y)$, the lost value is $w$ times the
sum over outputs of minimum routed regret. It vanishes precisely when
$w=0$ or each coarse report admits an action optimal for every contributing
fine report. This includes ties and zero-mass reports.

## The information budget for adaptive action

Fix a report distribution $\mu$, an action reference $r$, a report-dependent
policy $Q(a|y)$, and positive precision $\gamma$. Use natural logarithms.
Write $J(Q)$ for expected cost and $\bar Q$ for the marginal action law.
The blind reference policy uses $r$ on every report. The regularized
maximizer of savings against that reference takes the form

$$
Q^*(a|y) = \frac{r(a)\exp(-\gamma C_w(y,a))}
{\sum_i r(i)\exp(-\gamma C_w(y,i))}.
$$

The action-independent exponential factor cancels. Therefore the physical
gate has exactly the same effect on this policy as changing precision
from $\gamma$ to $\gamma w$ in the fully driven task. The equality
`effective_precision` holds even if the reference forbids some actions.
It depends on the affine cost model. A multi-step policy with interacting
gates need not satisfy it.

Define net gain $N(Q)$ by subtracting the expected information cost of
departing from the reference from gross savings. With positive report,
reference and marginal action masses, `effort_split` and
`adaptation_identity` give

$$
N(Q)=J(r)-J(Q)-
\frac{I_Q(Y;A)+D_{\rm KL}(\bar Q\Vert r)}{\gamma},
$$

$$
N(Q)+\frac{\mathbb E_\mu D_{\rm KL}(Q_y\Vert Q^*_y)}{\gamma}
=\frac{\mathbb E_\mu D_{\rm KL}(r\Vert Q^*_y)}{\gamma}.
$$

The right side is attainable. Equality in the upper bound for net gain
requires $Q=Q^*$. The first information term measures report dependence.
The second measures how much the marginal action frequencies shift.
The reference here is specified in advance. It need not minimize blind
expected loss. For sparse references, `response_gap` separately proves
the conditional KL identity under relative support. Avoid interpreting
totalized real KL outside its support conditions.

Let $J_1$ denote the cost under full execution. By `information_budget`,
a policy breaks even in the purely external task precisely when

$$
I_Q(Y;A)+D_{\rm KL}(\bar Q\Vert r)
\le \gamma w\,[J_1(r)-J_1(Q)].
$$

At zero authority only the reference breaks even under the stated support
conditions. This conclusion concerns the specified task and horizon. It
does not exclude information valuable to later decisions or internal
payoffs. The position example supplies an explicit boundary case.

## Derivative coordinates and patchy observations

[Jet transport](../../src/fep_formal/formal/jet_transport.lean) represents
a polynomial trajectory by its coefficients. Coordinate $i$ multiplies
coefficient $i$ by $i!$. For degree at most $n$ and $i\le n$,

$$
(T_h x)_i=\sum_{j=0}^{n-i} x_{i+j}\frac{h^j}{j!}.
$$

`transport_formula`, `advance_add` and `rewind` justify arbitrary order,
irregular subdivisions and reversal within a polynomial segment.
For a smooth coordinate $f$, the error of an order-$n$ prediction is
bounded by $C|h|^{n+1}/(n+1)!$ when the next derivative is bounded by
$C$ between the endpoints. The theorem assumes global $C^{n+1}$
regularity and distinct endpoints. Crossing an impulse needs a new segment.

[Packet fusion](../../src/fep_formal/formal/packet_fusion.lean) works on
a finite law over whole paths. A position or derivative sensor evaluates
the coordinate at sampling time. Its likelihood enters once arrival time
has passed. The caller supplies distinct reports. Bundle dependent sensors
as a single joint factor and explicitly model informative missingness.
With positive evidence, `replay_late` proves that reweighting the same
path hypotheses by newly available factors gives the batch law.
`smoothed_readout` then pushes the result onto any finite historical or
current readout. A current marginal alone can discard historical distinctions.

If two likelihood models $L,L'$ differ by
$\delta=\sum_x p(x)|L(x)-L'(x)|$, the posterior L1 error is at most
$2\delta/Z$ where $Z$ is the reference evidence. Both normalizers must be
positive. With action costs bounded in absolute value by $B$, optimizing
against the second model costs at most $4B\delta/Z$ in reference regret.
See `fusion_error` and `sensor_regret`. In `duplicate_overconfidence`, treating
one report as two independent factors changes $3/4$ to $9/10$.

## Effects of time, feedback and evidence

The [intervention module](../../src/fep_formal/formal/intervention.lean)
treats the probability of effective action separately from response amplitude.

* With endpoint joint masses $j,k$ and evidences $u,v$, the posterior
  is $[(1-w)j+wk]/M$ with $M=(1-w)u+wv$. Its first derivative is
  $(ku-jv)/M^2$ and its second is $-2(v-u)(ku-jv)/M^3$.
  These derivatives use the real extension where $M\ne0$.
  `ratio_remainder` gives the exact error of linearization at zero.
  When $u=0$, a report can isolate the driven branch for every positive
  $w$ with $v>0$. No posterior is inferred from zero evidence.
* At full authority, randomized deterministic resets realize any target
  distribution. Under partial authority, passive leakage precludes
  certainty of a specified target. Arbitrary driven kernels need not be
  controllable.
* For terminal scores in $[0,1]$, the absolute departure from the all-passive
  trajectory is bounded by $1-\prod_i(1-w_i)$ for the recursive gate model.
  An absorbing Boolean switch attains the bound. As $w$ tends to zero at
  fixed horizon the success probability vanishes. For each fixed $w>0$,
  success tends to one as the horizon grows. The order of limits matters.
* For two feedback trajectories with the same delay schedule, delay at
  most $d$, max-norm gain at most $\rho^{d+1}$ with $0\le\rho<1$,
  disturbance difference at most $(1-\rho^{d+1})R$ and initial difference
  at most $L+R$, `delayed_envelope` proves error at step $n$ at most
  $\rho^n L+R$. The clipped controller has gain bounded by the sum of
  the absolute present and delayed coefficients. This is a sufficient
  stability condition for this discrete recurrence.

## From delayed evidence to an action reversal

Velocity is equally likely to be $+1$ or $-1$. A velocity report arrives
at time 2. A position report sampled at time 1 arrives at time 4. Under
the conditional independence model, the odds of positive motion move from
$1$ to $2$ to $6$. The two-report evidence is $7/24$.

The [inventory module](../../src/fep_formal/formal/inventory_control.lean)
prices a unit fill one time unit after the decision and marks it two time
units later. The fee is $1/4$. Impact changes acceleration to minus the
squared velocity. Given upward probability $p$, expected loss is
$9/4-4p+2w$. The maximum impact probability at which long is weakly
preferred to flat moves from $5/24$ to $33/56$. At $w=1/2$ the extra report
changes the decision from flat to long. The position report alone gives
the separate threshold $3/8$.

`pathwise_attribution` handles a list of fills with arbitrary realized
quotes. Marked wealth change equals the sum of post-fill inventory times
price increments less fees. `downside_gap` quantifies the penalty missed
by averaging two losing branches before scoring them. These are stylized
accounting and decision examples without market calibration.

## Verify

Import `FepSketches.agency_witness` for the complete package chain or
select its individual dependencies. In a prepared checkout, run

```bash
(cd lean && lake --wfail build FepSketches)
uv run pytest -q -n 0 --no-cov tests/test_agency_lean.py tests/test_jet_control.py
uv run python scripts/_maint_build_formal_modules.py --check
uv run python scripts/audit_formalisms.py --receipt output/formalism-audit.json
```

The [native tests](../../tests/test_agency_lean.py) inspect imported
axioms, including the separate decision bridge. The executable rational
examples are independent checks of the results. No theorem certifies the
Python interpreter, the callbacks, or the entire program.

## From one report to a policy

The [finite feedback study](feedback/README.md) extends the comparison to
arbitrary finite horizons with a possibly sparse action reference. Its
[interactive figure](feedback/figure.html) separates the value of a timely
bit from a change in measured recognition error caused by the controller.
