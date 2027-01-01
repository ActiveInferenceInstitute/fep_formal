# From a multivariate observation to an infinite sequence of decisions

An intervention looks too expensive now. Could choosing it more often make
later observations and decisions easier? In the [two-state experiment](../../specs/filter-actions/discounted.html),
the probability of intervention in state zero moves from **37.34%** for
one decision to **68.19%** for two. With unlimited discounted replanning
it settles near **67.19%**. The controller commits to the first probability
and chooses again after seeing the outcome.

[Open the offline experiment](../../specs/filter-actions/discounted.html)
or [inspect the Lean construction](../../specs/filter-actions/examples/ActiveSeries.lean).
The decimals illustrate the model. Lean reasons about real numbers and
does not use these rounded values.

For a controller that updates on the entire probability simplex, see
[continuous beliefs and average cost](belief-control.md). It also shows
when pricing the same vector loss changes which nonlinear command to use.

## Start with the public interface

```lean
import FepSketches.composed

open FEPComposed

#check MultivariateFilter.split_record
#check VectorControl.forecast_update
#check GaussianSeries.lag_covariance
#check DiscountedControl.policy_dichotomy
#check DiscountedEFE.sophisticated_limit
#check ContinuousGate.stationary_formula
#check ActiveSeries.competitor
```

Each row below links the source that owns the result. Each module can
also be imported separately under `FepSketches.compositions` using the
filename without its extension.

| Question | Lean source | Result to reuse |
| --- | --- | --- |
| How do I update on correlated blocks, smooth a record or marginalize a missing block? | [MultivariateFilter](../../src/fep_formal/formal/compositions/multivariate_filter.lean) | `split_filter`, `cut_smoothing`, `missing_filter` |
| When does a sensor change a continuous decision? | [VectorControl](../../src/fep_formal/formal/compositions/vector_control.lean) | `information_strict_iff`, `joint_regret`, `box_regret` |
| Can I forecast across time-varying Gaussian intervals? | [GaussianSeries](../../src/fep_formal/formal/compositions/gaussian_series.lean) | `kernel_law`, `lag_covariance`, `observation_gain` |
| What does optimality against a controller with memory mean? | [DiscountedControl](../../src/fep_formal/formal/compositions/discounted_control.lean) | `finite_attains`, `policy_dichotomy`, `greedy_performance` |
| How does sophisticated finite planning approach the limit? | [DiscountedEFE](../../src/fep_formal/formal/compositions/discounted_efe.lean) | `finite_transfer`, `finite_error`, `certify` |
| How do I choose a real probability of intervention? | [ContinuousGate](../../src/fep_formal/formal/compositions/continuous_gate.lean) | `reduce`, `advantage`, `sensitivity` |
| Can the same controller predict a vector? | [ActiveSeries](../../src/fep_formal/formal/compositions/active_series.lean) | `joint_bayes`, `split_action`, `reduced_backup`, `achieves` |

## Observe two blocks at one time

A hidden bit has predicted probability $3/8$ of being one. Two instruments
each return a fair bit in either state. They always agree in state zero.
In state one each disagreement has probability $3/8$. Reading $10$ thus
has probability $9/64$ and raises the posterior to one. Multiplying the
two marginals would leave it at $3/8$ and reverse a majority decision.

Apply the physical transition once, then read the first block and the
conditional second block. `split_record` preserves the unnormalized
weights even for impossible records. At a positive-probability reading,
`ActiveSeries.split_action` identifies the resulting mean with the vector
component of the next optimal decision. A smoothed estimate uses later
readings and is unsuitable for a choice made before those readings arrive.
The [worked filter](../../specs/filter-actions/multivariate.md) separates
these operations and explains the zero-evidence cases.

The [paired-report consumer](../../specs/filter-actions/examples/PairedSeries.lean)
uses the same sensor with two modes that reset the hidden bit. Its chart
stores the mode and whether the report agreed. Both disagreements identify
state one. For agreement the posterior depends on the reset probability.
Replacing the joint sensor by its marginals incurs excess costs $9/16$
and $1/16$ on a disagreement in the respective modes. The expected
posterior variances are $3/52$ and $3/28$. At $\beta=w=1/2$ and $c=1$,
feedback lowers the stationary intervention probability by exactly
$9/728$ relative to the one-step choice. The proof also checks that every
mode and report is reachable under the optimal policy.

## Choose both a probability and a vector

A `DiscountedEFE.Chart` supplies a
[generative model](../../src/fep_formal/formal/active_inference.lean),
a list of beliefs indexed by $b$ and a proof that updating each belief
lands at the specified next index. Each mode's predicted states, predicted
reports and preferences have positive mass. Priors may be point masses
and sensor cells may vanish. A finite hidden state alone does **not**
ensure a finite set of reachable beliefs. A chart has to prove closure.

Write $G_i(b)$ for `expectedFreeEnergy` evaluated again at the current
belief for mode $i$. Under the support hypotheses this equals risk plus
ambiguity. For discount $0 \le \beta < 1$ and trial continuation $v$, define

$$
Q_i(b;v)=G_i(b)+\beta\sum_y p_i(y\mid b)\,v(f_i(b,y)).
$$

At $b$ choose $0 \le u \le 1$ and a real vector $a$. Mode one is executed
with probability $u$. The agent observes **both the executed mode and its
report**. This timing is essential. A hidden mixture generally has a
different posterior and information gain. With reference $w_b$, price
$c>0$, current hidden feature $X$ and strictly positive quadratic form
$q_W$, the one-step objective including continuation is

$$
(1-u)Q_0 + u Q_1 + c(u-w_b)^2
+ \mathbb E_b\,q_W(a-X).
$$

The vector forecasts the current feature. It does not drive the transition.
The unique optimizer for this trial continuation is

$$
u_v=\operatorname{clip}_{0,1}\!\left(w_b-\frac{Q_1-Q_0}{2c}\right),
\qquad a_b=\mathbb E_b X.
$$

Moving away costs at least $c(u-u_v)^2 + q_W(a-a_b)$. At either endpoint
the actual loss can be greater. The [vector guide](../../specs/filter-actions/vector.md)
shows why cross-covariance matters for a coupled quadratic loss. Coordinate
clipping for a box is proved separately for diagonal weights.

Minimizing over $a$ leaves $\sum_{ij}W_{ij}\operatorname{Cov}_b(X_i,X_j)$
in the Bellman equation. It cancels in today's mode comparison at fixed
$v$, yet can change earlier choices through the future value. In the
[hidden-coordinate consumer](../../specs/filter-actions/examples/HiddenSeries.lean)
the report is always a fair bit. The other coordinate is hidden and has
probability $1/2$ or $1/10$ according to the mode. Both modes have the
same EFE. The expected next squared errors are $1/4$ and $9/100$.
For $\beta=9/10$, $w=c=1/2$, the optimal intervention increases from
$1/2$ to $1/2+(9/10)(1/4-9/100)=161/250$. This holds at every
horizon of at least two decisions. Using the one-step probability once
and then acting optimally costs an extra $162/15625$. Continuing to use it
forever costs an extra $324/3125$.

## Pass to the infinite horizon

Let $T$ minimize the one-step objective. On a finite chart with finite
reports and attained minima, $T$ contracts the sup norm by $\beta$.
Finite nonempty action sets give attainment directly. The joint continuous
problem supplies its own witness above. There is a unique fixed point $V$.
The stationary decision computed from $V$ attains it.

A competing deterministic policy may remember every previous belief
index, action and report. Its expected discounted partial costs with zero
terminal cost either diverge to positive infinity or converge to a value
at least $V(b)$ plus the first decision's quadratic penalty. This is a
statement about limits of expectations. It does not assume that an
unbounded sequence of vector actions has a finite cost or establish
almost-sure convergence of individual paths.

For finite actions, `finite_transfer` embeds discounting into the existing
[controlled Markov recursion](../../src/fep_formal/formal/controlled_markov.lean).
After paying the current stage, the agent receives a report with its
probability scaled by $\beta$ or enters an absorbing zero-cost state with
probability $1-\beta$. The resulting `sophisticatedEFEValue` at horizon
$n$ equals $T^n0$ exactly. Its limit is the discounted optimum.
The continuous result uses the same Bellman theory with explicit attainment.

### Know when a short calculation suffices

Let $r=\lVert Tv-v\rVert_\infty$. The proofs give

$$
\lVert V-v\rVert_\infty\le\frac{r}{1-\beta},
\qquad
|u_V-u_v|\le\frac{\beta r}{c(1-\beta)}.
$$

For **finite actions**, a candidate wins uniquely when each other trial
score exceeds its score by more than $2\beta r/(1-\beta)$. That comparison
concerns the finite-action model. The intensity bound concerns a priced
probability. A small value error alone does not certify a tie.

For the opening example the sensor reveals the next state, so the best
current vector forecast has zero error. Preferences are uniform. The
probability of moving to state one is given below.

| Current state | Mode zero | Mode one | One decision | Two decisions | Infinite horizon |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0 | 0.10 | 0.95 | 0.373432 | 0.681882 | 0.671881 |
| 1 | 0.40 | 0.60 | 0.500000 | 0.572577 | 0.570223 |

The last three columns are optimal first intervention probabilities for
$\beta=0.9$ and $w=c=0.5$. State one is cheaper to revisit. Mode one can
therefore justify its larger immediate divergence in state zero.
The [70-digit check](../../specs/filter-actions/check_discounted.py)
also solves the two stationary policy equations independently. After
30 updates, $v=T^{30}0$ has residual about $0.008981$. Using this $v$
for the next decision gives a lower bound of about $0.510228$ for
the optimal intensity in state zero.

The exact Lean proofs in the two-state consumer go further. At every
horizon of at least two decisions both intensities exceed $1/2+1/320$.
At the limit both exceed $1/2+1/160$. Any history-dependent policy
starting in state zero with the one-step intensity has excess expected
cost strictly greater than $1/51200$ or diverges to positive infinity.
The proofs also give a conservative uniform guarantee for the residual
tests after any $n \ge 90$ updates. The [experiment](../../specs/filter-actions/discounted.html)
uses floating-point arithmetic and labels its numerical estimates.

## Forecast a genuinely continuous state

For a [time-varying Gaussian series](../../specs/filter-actions/gaussian-series.md),
let $R$ be the ordered product of interval responses and $P_0$ the initial
covariance. The native Gaussian kernels yield lag covariance $P_0R^\top$.
Observing the initial state perfectly before predicting the terminal
vector saves exactly $\operatorname{tr}(RP_0R^\top)$ in expected squared
error. Singular initial covariance and zero-length intervals are allowed.
The Gaussian result concerns prediction on a finite grid. The infinite
controller above still needs a finite, closed belief chart. Neither result
assumes an undiscounted limit at $\beta=1$.

## Combine Gaussian forecasts with a finite hidden regime

The [regime forecast consumer](../../specs/filter-actions/examples/RegimeForecast.lean)
gives each hidden regime $s$ a Gaussian initial law and its own list of
time-varying transitions. Write $m_s,P_s$ for the terminal mean and
covariance obtained by composing that list. At each decision the agent
predicts this target before seeing the next report. Only the mode and
ordinary chart report affect its next belief. The Gaussian target is
scored separately. This preserves finite Bayesian closure.

Let $\mu_b=\sum_s b_s m_s$. For any action $a$, the exact loss from
the native Gaussian integrals is

$$
\underbrace{\sum_s b_s\,\operatorname{tr} P_s}_{W_b}
+ \sum_s b_s\lVert m_s-\mu_b\rVert^2
+ \lVert a-\mu_b\rVert^2.
$$

The first term measures uncertainty within regimes. The second measures
disagreement between their predictions. For example, take means $(1,-1)$
and $(3,2)$ with covariance traces $2$ and $5$. Swapping the regime
weights leaves the between-regime loss unchanged.

| Probability of regime one | Best forecast | Within | Between | Optimal risk | Risk at $(1,0)$ |
| --- | --- | ---: | ---: | ---: | ---: |
| $1/4$ | $(3/2,-1/4)$ | $11/4$ | $39/16$ | $83/16$ | $11/2$ |
| $3/4$ | $(5/2,5/4)$ | $17/4$ | $39/16$ | $107/16$ | $21/2$ |

The theorem `update_value` shows that using only the regime means
drops $W_b$ from each Bellman update at the same continuation.
If this term is a constant $k$, the full value increases by exactly
$k/(1-\beta)$ and the optimal policy stays unchanged. In general, the
value difference is bounded by $\lVert W\rVert_\infty/(1-\beta)$,
and the intensity difference by $\beta\lVert W\rVert_\infty/(c(1-\beta))$.
The [independent calculation](../../specs/filter-actions/check_gaussian_series.py)
enumerates innovation signs to check both weight orders. These finite
clouds match the moments used for squared error.

## Reproduce the results

Use the [pinned Lake workspace](../../lean/README.md) and the
[project environment](../guides/getting-started.md). From the repository root
run the following commands in order.

```bash
uv run python scripts/_maint_build_formal_modules.py --check
(cd lean && lake --wfail build FepSketches)
uv run fep-formal verify --fail-on-warnings --receipt output/native-verification.json
uv run python scripts/audit_formalisms.py --timeout 1200 --receipt output/formalism-audit.json
python_exe="$PWD/.venv/bin/python"
(cd lean && lake env "$python_exe" -IB ../specs/filter-actions/native.py)
for check in specs/filter-actions/check*.py
do
  "$python_exe" -IB "$check"
done
node --test specs/filter-actions/test*.mjs
```

The [manifest](../../src/fep_formal/formal/manifest.py) owns the seven
composition leaves. The [native replay](../../specs/filter-actions/native.py)
also checks the examples as clients of the aggregate and audits their
theorem dependencies. The [filter study](../../specs/filter-actions/README.md)
contains earlier supplemental results. The numerical checks and browser
experiments are independent aids to interpretation. The generated
[coverage inventory](../formalism-coverage.md) distinguishes maintained
resources from catalog topics.
