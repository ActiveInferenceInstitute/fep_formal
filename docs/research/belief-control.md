# Steering a hidden state on the full belief simplex

A sensor reports a hidden bit correctly three times out of four. The controller
can change the next bit's probability by turning a dial. How should it set the
dial if it wants equally likely reports? What changes when it also pays for
the accuracy of a vector prediction?

[Try the offline sensor](../../specs/filter-actions/belief.html) ·
[Read the nonlinear model](../../src/fep_formal/formal/compositions/nonlinear_sensor.lean) ·
[Check the cutoff](../../specs/filter-actions/integration/PriceCutoff.lean) ·
[Run with finite memory](#run-the-policy-with-finite-memory)

**The prediction charge changes the answer.** With zero charge the square-root
rule below is optimal at every positive horizon and in the long run. With the
coupled vector loss at unit weight, a policy that deliberately makes reports
less balanced beats that same rule. All comparisons minimize expected cost.
Natural logarithms give the EFE component in nats.

## Follow one decision

Let $x$ be the current probability that the hidden bit is one. Choose $u$ in
$[0,1]$ before observing the next report. The transition from bit $s$ to one
has probability $(1+2s+u^2)/5$. The predicted state mass $p$, probability $q$
of report one, and two posterior state masses are

$$
p=\frac{1+2x+u^2}{5},\qquad q=\frac14+\frac p2,\qquad
x_0=\frac{p}{3-2p},\qquad x_1=\frac{3p}{1+2p}.
$$

For fixed $x$ and either report, the map from the command to the posterior is
injective. One decision can therefore reach a continuum of beliefs. Mixing
commands equally and applying their midpoint also give different report
probabilities. The exact difference is $(u-v)^2/40$.

Start at $x=0$. The best uncharged command is $1$. The prediction is $2/5$
and the chance of report one is $9/20$. Report zero takes the posterior to
$2/11$, while report one takes it to $2/3$. At the next decision the commands
are $1$ and $\sqrt{1/6}$ respectively. The sensor panel lets you follow either
branch. Its expectation panel weights both branches.

## Why a square root solves the continuing problem

Write $H$ for binary entropy, $g=H(1/4)$ and $D(z)$ for the KL divergence of
a Bernoulli law of parameter $(1+z)/2$ from the fair law. Here $z=p-1/2$.
Uniform report preferences and equal noise entropy in both hidden states
give the exact catalog stage EFE $g+D(z)$. The control is

$$
u^*(x)=\sqrt{\min(1,\max(0,3/2-2x))}.
$$

This uniquely minimizes $|z|$. The continuation cost needs a separate
argument. Define $d(x)=\max(0,|x-1/2|-1/4)$, the distance to the interval
where a fair report is attainable.

1. If $t=|z|$, at most one successor is outside that interval. The outward
   report has probability $(1+t)/2$ and its distance is $3t/(4+4t)$.
2. Both quantities increase with $t$. Thus if a continuation value is
   nondecreasing in distance, its expectation is nondecreasing in $t$.
   Bellman iteration from zero preserves this property. So does its
   discounted limit.
3. Under the square-root command, $t=2d(x)/5$. Expected next distance is
   exactly $3d(x)/20$. One-step excess is at most $d(x)/25$.

Let $C_n^\pi(x)$ denote the expected **undiscounted** total for $n$ decisions.
With $A(x)=4d(x)/85$, the drift inequality gives

$$
ng\ \le\ C_n^\pi(x)\quad\text{for every policy},\qquad
ng\ \le\ C_n^{u^*}(x)\ \le\ ng+A(x)\ \le\ ng+1/85.
$$

The upper bound concerns the total. Divide it by $n>0$ for an average.
Inside the central interval equality holds at every horizon. The gain
is $H(1/4)\approx0.562335$ nats per decision.

| Objective | What Lean establishes |
| --- | --- |
| Finite horizon with zero terminal cost | For any positive horizon and any discount in $[0,1]$, a different first command costs at least its strictly positive immediate EFE disadvantage. |
| Infinite discounted cost | For $0\le\beta<1$, the continuous feedback $u^*$ attains the optimum from every prior. |
| Long-run expected average | Every policy that follows $u^*$ after any fixed finite prefix also attains $g$. At $x=0$, idling once is strictly worse for every positive finite total and still ties in average. |
| Bias equation | The command minimizing immediate cost plus the expected limiting bias is uniquely $u^*$. Its gap bounds the KL divergence between the alternative and optimal report laws. |

The [discounted proof](../../src/fep_formal/formal/compositions/nonlinear_feedback.lean)
uses order preservation. The [undiscounted proof](../../src/fep_formal/formal/compositions/nonlinear_average.lean)
uses the drift bound. The [fixed-horizon consumer](../../specs/filter-actions/examples/ContinuingSensor.lean)
takes the finite recursion to discount one and handles arbitrary deviations
for the first $k$ decisions. The cost in excess of $ng$ is then bounded by
$A(x)+81k/850$.

## Separate the steady cost from the transient

The [bias theorem](../../src/fep_formal/formal/compositions/sensor_limit.lean)
normalizes $h(1/2)=0$. It proves existence and uniqueness within the stated
ordered, Lipschitz class, $0\le h(x)\le A(x)$, and

$$
|C_n^{u^*}(x)-ng-h(x)|\le(11/20)^n\|h\|_\infty.
$$

The [discount expansion](../../specs/filter-actions/examples/SensorExpansion.lean)
applies to the same optimizer. Put $\varepsilon=1-\beta$ and let $P$ average
the two next values under square-root feedback. A continuous coefficient
$\ell$ satisfies $\ell=Ph+P\ell$ and $0\le\ell(x)\le3A(x)/17$. Uniformly over
the initial belief,

$$
V_\beta(x)=\frac{g}{\varepsilon}+h(x)-\varepsilon\ell(x)+R_\beta(x),
\qquad
0\le R_\beta(x)\le\frac{9}{24565}\varepsilon^2.
$$

At the center the discounted value is exactly $g/\varepsilon$. Subtracting
it recovers the centered value, which converges uniformly to $h$ in this
model. The general compactness theorem below only requires subsequential
convergence of the centered values.

## When paying for a vector forecast changes the policy

Predict the two indicators of the current bit with an unrestricted vector.
Use the quadratic loss matrix with rows $(5/4,1/2)$ and $(1/2,3/4)$ in
false, true order. The [vector reduction](../../specs/filter-actions/examples/VectorBelief.lean)
proves that the optimal vector is the posterior mean $(1-x,x)$ and its
remaining cost is $v(x)=x(1-x)$. A wrong vector adds its quadratic distance
from that mean. The correct vector is available for every possible actuator.

Add $w v(x)$ to stage EFE, with $w\ge0$. Current variance is independent of
the actuator. The **next** conditional variance depends on it. Direct
averaging gives

$$
\mathbb E[v(X')\mid x,u]=\frac3{16}-\frac9{16}\frac{z^2}{1-z^2}.
$$

Adding expected next $w v$ and subtracting current $w v$ leaves a constant
baseline $g+3w/16$ and the residual

$$
D(z)-\frac{9w}{16}\frac{z^2}{1-z^2}.
$$

These corrections cancel across dates up to bounded endpoints. The original
rule achieves the baseline $B(w)=g+3w/16$ for every nonnegative price.
The [comparison proof](../../specs/filter-actions/examples/ForecastChoice.lean)
derives $z^2/2\le D(z)\le z^2/(2(1-z^2))$ and uses $|z|\le3/10$.

### There is one cutoff

Let $G(w)$ be the minimum long-run expected average. The
[continuous bias construction](../../specs/filter-actions/integration/PriceSolution.lean)
gives a stationary minimizer for every $w\ge0$. If $w>0$, any minimizing
action in its bias equation must forecast the posterior mean. At $w=0$,
the forecast is free. The actuator must still minimize the reduced equation.

The [cutoff theorem](../../specs/filter-actions/integration/PriceCutoff.lean)
proves a single transition price $c$ with

$$
\frac{417}{500}\le c<\frac{106}{125},\qquad
G(w)=B(w)\ \Longleftrightarrow\ 0\le w\le c\quad (w\ge0).
$$

The lower endpoint is 0.834 and the upper endpoint is 0.848. The exact
value is unresolved. For every $w>c$, one stationary policy improves on the
square-root policy by the same strictly positive limiting amount from
**every** starting belief. The theorem allows competitors to select both
an actuator and an unrestricted two-coordinate forecast from the full history.

Why can there be only one transition? Changing the price leaves the law of
the next belief fixed for each action. Mixing two lower bounds from the
average-cost equation therefore gives a lower bound at the interpolated
price. This proves that $G$ is concave, even if the optimal commands at the
two prices disagree. For $0\le a\le b$ the same comparison proves

$$
0\le G(b)-G(a)\le (b-a)/4.
$$

Since $G$ lies below the affine function $B$ and they agree at zero, their
set of agreement is an interval. The endpoint belongs to it. Lean proves
this last step directly by bounding the supremum of the agreement set.

### Why a one-step comparison misses the transition

For a nonzero displacement $t=|z|$ define the price at which the residual
vanishes,

$$
Q(t)=\frac{16}{9}\frac{(1-t^2)D(t)}{t^2}.
$$

[PriceBounds](../../specs/filter-actions/integration/PriceBounds.lean) proves
$Q$ strictly decreasing on $(0,1)$. In particular the residual is nonnegative
for all priors and commands exactly when $w\le Q(3/10)$. A better test for
the long run uses where the sensor can go.

* **Lower bound.** After the first report every posterior lies in
  $[1/13,12/13]$. This gives $t\le7/26$ for all subsequent commands.
  A bounded correction for the initial prior proves $c\ge Q(7/26)$.
  The quartic estimate $D(t)\ge t^2/2+t^4/12$ gives $Q(7/26)\ge417/500$.
* **Upper bound.** The push policy chooses $0$ when $x\le1/2$ and $1$
  otherwise. At $w=106/125$ its residual can be positive. Add the change
  in the bounded function $(1/4-d(x))/175$ to that residual. In expectation
  this adds $(d(x)-3t/8)/175$. The corrected quantity is uniformly negative
  under push for every $w\ge106/125$. At those prices, the upper limit of
  the expected average under push is at most

$$
B(w)-\left(\frac{1}{400000}+\frac{w-106/125}{176}\right).
$$

At unit price the simpler bound $B(1)-1/1600$ already gives a strict
improvement. The [joined example](../../specs/filter-actions/integration/JointForecast.lean)
combines it with a lower bound on the optimal cost of unrestricted joint
control,

$$
g+\frac{12}{169}\le G(1)\le g+\frac3{16}-\frac1{1600}.
$$

Push is a concrete comparator. Its own exact optimality remains open.
To see the role of the correction, set the price to 0.848 and belief to 50%
in the [experiment](../../specs/filter-actions/belief.html). The displayed
one-step residual favors the square-root command, yet push wins in average.

### From forecasting to a signed position

The [fee-sensitive market](market-control.md) uses the same actuator and
report process. At zero fees its minimized exposure loss is the coupled
forecast variance minus one quarter. It inherits the cutoff above.
Positive fees create a no-trade interval. Its boundary can change the
best sensing policy even when the minimized cost varies continuously.

## Run the policy with finite memory

The [table interface](../../specs/filter-actions/examples/BeliefTable.lean)
has one action and one successor index per report for each memory state.
Initialize it once from the prior. From then on, two histories with the same
report word produce the same action, regardless of the beliefs stored in
the histories. It uses no hidden state or external posterior oracle.

For the [binary filter](../../specs/filter-actions/integration/MemorySensor.lean)
take $N+1$ representatives $0,1/N,\ldots,1$ and round to the nearest, breaking
ties upward. Store an optimal actuator and mean forecast for each
representative. To prepare the successor table, apply the exact Bayes
update to the representative under the stored actuator, then round again.

Two different contraction constants enter the proof. For fixed action and
**report**, $30/49$ is the sharp uniform contraction of the filter. The
constant $2/5$ for the expected continuation concerns an average over the
possible reports with their own probabilities. A common report is the
right comparison when tracking memory error on each possible history.
If the distance before the update is at most $\delta$, the new distance
is at most $(30/49)\delta+1/(2N)$. Thus the invariant radius is
$\delta_N=49/(38N)$.

The [joint deployment theorem](../../specs/filter-actions/integration/SensorTable.lean)
uses $K=\tfrac53(w+\log(13/7)/5)$. Let $C_{N,t}$ be expected total cost
under this table at horizon $t$ and $C^\pi_t$ that of any competitor from
the same prior. For every $N>0$ and $w\ge0$ it proves

$$
\max\bigl(C_{N,t}-C^\pi_t,\, |C_{N,t}-tG(w)|\bigr)
\le t\bigl(2K\delta_N+w\delta_N^2\bigr)+K.
$$

The linear term covers applying the actuator for a neighboring belief.
The exact loss from forecasting with that belief is quadratic. Dividing by
$t$ shows convergence to the optimum as both horizon and resolution grow,
at independent rates and even with changing priors. The action table has
real entries. The theorem assumes exact minimizing actions at each grid
point. It does not supply a numerical solver for a general charged model.
The [executable check](../../specs/filter-actions/check_belief.py) builds
tables for the explicit uncharged rule and checks every eight-report word
for five resolutions and five starting laws.

## Compose a different belief model

Start with the public Lean library. Each name below has a source link
in the table that follows.

```lean
import FepSketches.composed

open FEPComposed

#check BeliefPOMDP.word_floor
#check BeliefControl.restrict_chart
#check CompactControl.stationary_continuous
#check AverageControl.telescope
#check AverageLimit.optimal_control
#check NonlinearFeedback.discounted_unique
#check SensorLimit.bias_exists
```

| Construction | Interface and proof |
| --- | --- |
| Finite latent states and reports, continuous control | [BeliefPOMDP.System](../../src/fep_formal/formal/compositions/belief_pomdp.lean) permits action-dependent transition and observation kernels. The full simplex includes point masses. The exact conversion to `FiniteLaw` reuses `forwardFilter` and the native single-action `expectedFreeEnergy`. |
| Filter a time series | `continuous_scan` gives joint continuity in the starting law and the action stream for any fixed finite report word. `word_floor` gives a positive lower bound $\varepsilon^n$ on its likelihood for compact controls. `posterior_mean` and `tower` recover predicted features. |
| Discounted minimization | [CompactControl](../../src/fep_formal/formal/compositions/compact_control.lean) works on continuous real functions over a compact space. It proves attainment, contraction, convergence, residual bounds and optimality. Uniqueness of the optimal action at each belief suffices for continuity of the selector. |
| Compare with a finite chart | [BeliefControl](../../src/fep_formal/formal/compositions/belief_control.lean) recovers the finite optimum when discount, stage, report law and updates agree under the chart map. See the [earlier controller](active-series.md). |
| Undiscounted cost | [AverageControl](../../src/fep_formal/formal/compositions/average_control.lean) uses the same stage and update fields. Its `bill` recursion ignores the model discount. `telescope` separates the initial and final bias from the cumulative action gaps. |
| Existence and convergence | [VanishingDiscount](../../src/fep_formal/formal/compositions/vanishing_discount.lean) extracts a uniformly convergent centered subsequence by Arzelà–Ascoli. [AverageLimit](../../src/fep_formal/formal/compositions/average_limit.lean) supplies the necessary bound from the filter and proves full normalized convergence. |
| Independent restarts | [GainBounds](../../src/fep_formal/formal/compositions/gain_bounds.lean) also treats a different physical model with an observed independent reset to a fixed belief after each step. Its gain is $(1-\beta)V_\beta(b_0)$. The nonlinear sensor above has no restarts. |
| Check the filter condition | [SensorStability](../../src/fep_formal/formal/compositions/sensor_stability.lean) proves the exact continuation contraction $2/5$ by coupling the report branches. A coordinate function attains it. The stage Lipschitz bound is $\log(13/7)/5$. |

### Assumptions for reuse

The simplex construction assumes finite hidden and report alphabets, strictly
positive transition rows and preferences, and visibility of each report from
at least one next state under each action. Individual likelihood entries may
be zero. The kernels and added charge are continuous. The compact discounted
theorem needs a nonempty compact action space. The vector example eliminates
the unbounded coordinates analytically before applying that theorem.

For the general average-cost result take a compact metric belief space.
Prove the stage is $L$-Lipschitz in belief uniformly over actions. For each
$K$-Lipschitz continuation, bound the Lipschitz constant of the **expected**
next value by $rK$ and check $L+rK\le K$. This includes changes in report
probabilities. Then there are a continuous bias $h$, a constant gain $g$
and a stationary minimizer satisfying

$$
g+h(b)=\min_u\left[c(b,u)+\sum_y q(y\mid b,u)h(B(b,u,y))\right].
$$

Averages under the minimizer converge to $g$. For any number below $g$,
all competing averages eventually exceed that number, uniformly over the
policies at each horizon. The normalized discounted values converge to $g$
even along changing initial beliefs. The error is at most
$2(1-\beta)\|h\|_\infty$.

These are expectations over finite report trees for deterministic policies
that may use the entire observed history. They imply no almost-sure path
limit. No general measurable selection for arbitrary observation spaces,
continuous latent-state filtering theorem or unconditional average-cost
existence theorem is assumed.

## What if there is no minimizing action?

Consider a single belief with a positive real payment as the action.
Paying any fixed amount forever leaves a positive average. Paying
$1/2,1/4,1/8,\ldots$ keeps the total below one, so the average tends to
zero. No strategy achieves zero at any positive finite horizon.

The [downstream control proofs](../../specs/ontology-gnn/control.md#certify-control-without-solving-the-bellman-equation)
use the same expected-cost recursion as above. A bounded trial function
and two inequalities for grouped scores give finite-horizon bounds.
Arbitrarily narrow bounds imply uniform convergence of the optimal
finite-horizon averages. Each tolerance can use a different trial and
policy. Convergence of a particular policy requires a separate argument,
as in the [halving example](../../specs/ontology-gnn/control.md#an-unattained-minimum-on-a-continuous-action-space).

## Check the proofs and examples

Follow the [pinned replay commands](active-series.md#reproduce-the-results).
The [native study runner](../../specs/filter-actions/native.py) checks each
standalone example using only `FepSketches.composed`. It then checks the
joins for pricing and finite memory. It audits every named theorem. The
[independent arithmetic](../../specs/filter-actions/check_belief.py) and
[browser model tests](../../specs/filter-actions/test-belief.mjs) exercise the
formulas separately. The [coverage report](../formalism-coverage.md) and
[Lean landscape](../lean-landscape.md) list the canonical owners. These
results add composition modules without changing the 168 catalog topics or
their scientific review dispositions.
