# When do two filters choose the same action?

An agent forgets the start of a time series and restarts its filter at a
recent observation. Can it still make the same choices? A transition that
mixes states can shrink a belief difference. Conditioning on a rare reading
can undo that entire gain.

**Try the [offline experiment](lab.html).** Start at the critical setting
and compare 100 with 10,000 hits. The cost of following the other observer
on the last decision falls, even as the accumulated cost grows. Select
**Fixed at ⅔** to see how a strictly positive sensor preserves disagreement.

**Try the [sequential sensing experiment](sensing.html).** One reading
costs more than guessing now. Why does a second chance make the first
reading worth buying? Explore the policy for different priors, prices
and horizons. The chart also checks when more time could change the
first choice.

**Try the [discounted control experiment](discounted.html).** A controller
chooses a probability of intervention. Does paying attention to later
states reverse the choice? The [composition guide](../../docs/research/active-series.md)
connects the examples below to the public Lean aggregate and its verification.

**Try [two rates and one lag](portfolio.html).** Freeze forecasts at a
chosen date and check the held-out scores. In a separate model, make
a single order move two marks. The [portfolio guide](../../docs/research/portfolio-control.md)
links the [execution test](examples/PortfolioExecution.lean),
[long-run target](examples/PortfolioHorizon.lean),
[signed book](examples/PortfolioStream.lean) and [integer panel](examples/PortfolioPanel.lean).

The [finite-horizon reduction](integration/PortfolioFinite.lean)
turns [optimal entry sizes](integration/PortfolioEntry.lean) into a
[policy against all report histories](integration/PortfolioPlan.lean).
[Simple return scores](integration/PortfolioReturns.lean) feed the
[normalized refitting example](integration/PortfolioRefit.lean).

The [2024 panel](ecb-2024.csv) uses the European Central Bank's
[free euro reference rates](https://www.ecb.europa.eu/stats/policy_and_exchange_rates/euro_reference_exchange_rates/html/index.en.html).
The [extractor](extract_ecb.py) sorts 2024 dates and labels USD and GBP
per EUR as asset A and B. Returns, indices and scores are derived here.
The [reproduction notes](../../docs/research/portfolio-control.md#reproduce-the-calculations)
give the digest, source terms and archive check.

**Try the [synthetic market](market.html).** Set a fee just below one
half, then at one half. Watch the optimality threshold jump at constant
weight. The [market guide](../../docs/research/market-control.md) connects
the [proof](integration/MarketFrontier.lean) to a finite-memory controller
and a [signed tape](integration/MarketPackets.lean).

**Try the [nonlinear sensor](belief.html).** Move a continuous command,
follow either report and compare a single path with the expected average.
The [belief control guide](../../docs/research/belief-control.md) covers
the full simplex, an exact limiting bias and an example where the price
of a forecast changes the best policy. The [cutoff theorem](integration/PriceCutoff.lean)
combines [existence for each price](integration/PriceSolution.lean) with
[explicit upper and lower bounds](integration/PriceBounds.lean). The
[finite controller](integration/SensorTable.lean) implements a policy with
one index updated by reports. Its cost bound combines a
[table invariant](examples/BeliefTable.lean) with the
[posterior contraction](integration/MemorySensor.lean).

| Question | Result and worked examples |
| --- | --- |
| Can two policies tie in average but disagree at every finite horizon? | [A continuing sensor](examples/ContinuingSensor.lean) |
| How fast does the centered discounted value converge? | [Uniform expansion with quadratic error](examples/SensorExpansion.lean) |
| Can forecasting accuracy change which actuator is best? | [Vector reduction](examples/VectorBelief.lean), [weight regimes](examples/ForecastChoice.lean) and [their joint theorem](integration/JointForecast.lean) |
| Can two individually useless sensors settle a decision? | [Correlated readings, smoothing and missing coordinates](multivariate.md) |
| When does cross-covariance affect control? | [Vector decisions and the price of information](vector.md) |
| How much is an earlier state worth for prediction? | [Gaussian series on an irregular grid](gaussian-series.md) |
| Which intervention is optimal over an infinite horizon? | [Discounted replanning and certified controls](../../docs/research/active-series.md) |
| How many recent readings suffice? | [Shortest certifying window and probability of a future loss spike](windows.md) |
| What if transitions, sensors and costs all change? | [A sharp posterior estimate and a support test](model-error.md) |
| How do irregular or missing observations affect control? | [Gaussian filtering, variance and an exact four-corner test](gaussian-actions.md) |
| What does a planner gain from conditioning later actions on reports? | [Replanning, perfect information and regret bounds](planning.md) |
| Does the first action survive a change of belief under recomputed EFE? | [Information gain and future costs in a single bound](information-planning.md) |
| How much should an agent pay for more data? | [Noisy readings, optimal stopping and exact horizon effects](acquisition.md) |

The finite-state analysis uses real probability laws and normalized Bayesian updates.
It extends the [temporal inference](../../lean/FepSketches/temporal_inference.lean)
and [robust policy margin](../robust-policy-margins/README.md) results.
It adds no catalog topic or release claim.

## From one reading to an entire suffix

Let $r$ be total variation (TV), half the sum of absolute mass differences.
Both filters apply the same transition, with a proved TV contraction bound
$d$, and see the same symbol. Write $p,q$ for the predictions, $P,Q$ for
the posteriors, $\ell$ for the likelihood column, $0\leq\ell\leq M$, and
$Z_p,Z_q>0$ for the two predictive probabilities of that symbol. Then

$$
\operatorname{TV}(P,Q)
\leq \frac{M}{\max(Z_p,Z_q)}\operatorname{TV}(p,q)
\leq \frac{dM}{\max(Z_p,Z_q)}r_{\rm before}.
$$

The key step in [FilterBounds.lean](FilterBounds.lean) bounds the difference
in normalizers using the unused part of the likelihood bound. Since both
predictions sum to one,

$$
|Z_q-Z_p| = \left|\sum_s (M-\ell_s)(p_s-q_s)\right|
\leq \sum_s (M-\ell_s)|p_s-q_s|.
$$

Bayes reconstruction gives
$Z_p(P_s-Q_s)=\ell_s(p_s-q_s)+Q_s(Z_q-Z_p)$.
Sum the absolute values and use the last inequality. This gives the bound
with $Z_p$. Swapping the filters gives the maximum in the denominator.
The theorem `suffix_product` multiplies the factors over any common
finite suffix, choosing the larger evidence afresh at every step.
A factor above one allows amplification. Zero evidence precludes a
normalized comparison.

For example, let a binary chain flip with probability $1/16$ and let its
sensor report the correct bit with probability $7/8$. Guessing the state
costs one for a mistake. The observers in the outer rows initially choose zero.

| Prior probability of one | Prediction | Probability of reading one | Posterior after one | New choice |
| --- | --- | --- | --- | --- |
| $3/56$ | $7/64$ | $53/256$ | $49/106$ | 0 |
| $1/14$ | $1/8$ | $7/32$ | $1/2$ | tie |
| $5/56$ | $9/64$ | $59/256$ | $63/118$ | 1 |

Between the outer rows, TV grows from $1/28$ to $224/3127$, more than
doubling. Using the other observer's choice costs an extra $4/53$ under
the first posterior and $4/59$ under the last.

## Certifying feedback from a single record

Actions may change both the transition and the sensor. Merely replaying
someone else's controls assumes away a possible disagreement.
[ActionTrace.lean](ActionTrace.lean) proves a sufficient test using the
reference filter alone. Start with any nonnegative radius containing the
other initial belief.

1. Certify a strict winner $a$ throughout the current TV ball. For expected
   losses $L$, require each rival's reference gap to exceed
   $r(\max_s D_s-\min_s D_s)$, where $D_s=L(b,s)-L(a,s)$.
   The range of the **difference** removes any shared state cost.
2. Use action $a$ to predict the next observation. For a column bounded by
   $m\leq\ell_s\leq M$, require positive reference evidence $Z$ and
   $(M-m)dr<Z$. This guarantees positive evidence for the other filter.
3. Update the reference filter, set $r\leftarrow\min(1,dMr/Z)$, and
   repeat. Include a winner check after the final reading.

`synchronize` proves that every starting belief in the ball can follow the
record and chooses the certified actions. `run_unique` excludes a different
greedy trace on that word. The statement conditions on the same readings.
Their probabilities may differ. A failed test is inconclusive. The
`regret` theorem still bounds one-decision excess loss by the displacement
of the contrast less the reference advantage.

The abstract premise `Wins` quantifies over a ball. Two explicit sufficient
tests discharge it. `loss_wins` uses the range test above. `efe_wins` uses
the [clipped tangent and predictive KL penalty](../robust-policy-margins/README.md#when-information-gain-changes)
for one-step expected free energy (EFE), recomputing information gain.
At each prefix set the model's initial state to the reference belief.
Keep the transitions, likelihood and preferences fixed, with positive
preferences and positive reference outcome marginals for every action.
For that model use its action-indexed transitions and the same conditional
likelihood for all actions. This test concerns greedy one-step decisions. The
[multistep comparison](information-planning.md) separately accounts for
the change in future planning values.

**Two boundary failures.** At an exact loss tie, two actions that each
reset all states can send the two observers to opposite point masses.
At equality in the evidence test, one observer can give the reading
probability $1/8$ and the other zero. The exact checks include both cases.

## A sharp threshold for memory and regret

Consider live states left and right, plus an absorbing reset state. Retain
the state with probability $0<d<1$, otherwise reset. A hit occurs with
probability $1/2$ while live and $e/2$ after reset, where $0<e<1$.
A wrong side costs one while live. Both actions cost zero after reset.

Two observers have the same initial live mass $x_0>0$ and assign it to
opposite sides. After $n$ hits, they still disagree. Their TV distance and
the excess loss each would incur by copying the other both equal $x_n$.
[MemoryLimit.lean](MemoryLimit.lean) proves this in `opposite` and derives

$$
x_{n+1}=\frac{d x_n}{e+(1-e)d x_n},\qquad
\frac{1}{x_n}=\frac{(e/d)^n}{x_0}+(1-e)\sum_{j=0}^{n-1}(e/d)^j.
$$

| Regime | Cost of the next wrong action | Sum of costs along hit prefixes |
| --- | --- | --- |
| $d<e$ | At most $x_0(d/e)^n$ | Finite |
| $d=e$ | Exactly $1/(1/x_0+n(1-e))$ | Diverges by harmonic comparison |
| $d>e$ | Tends to $(d-e)/(d(1-e))$ | Diverges with positive limiting cost |

For a general initial split with a nonzero gap, `gap_scale` shows that the
signed gap scales by $x_n/x_0$. The same summability threshold holds for
its absolute value. A zero initial gap stays zero.

At $d=1/2$, $e=1/4$ and $x_0=2/3$, every hit has probability $1/4$ and
preserves both posteriors. The suffix factor is exactly one at every step.
[PersistentSignal.lean](PersistentSignal.lean) proves this family of fixed
points and distinct greedy runs for arbitrary finite lengths. The sensor
is strictly positive for $e>0$. The transition has structural zeros.

### What happens on average?

Write $G_n$ for the absolute difference between posterior action risks,
and $Z_n$ for the probability of the first $n$ hits. Along that word
$Z_n G_n=(d/2)^nG_0$. For either hit or miss, each live state has the
same likelihood $1/2$. Multiplying by the probability of the branch
cancels its Bayes normalizer. Summing both branches at every node gives

$$
\mathbb{E}(G_n)=d^n G_0,\qquad
\sum_{n=0}^\infty\mathbb{E}(G_n)=\frac{G_0}{1-d}.
$$

[ExpectedGap.lean](ExpectedGap.lean) proves these identities for the full
binary observation tree. The sum includes the initial decision. The
divergence above describes conditional losses along successive hit prefixes.
It makes no almost-sure divergence claim. These conclusions depend on the
specified sensor, dynamics and losses. The [all-time result](windows.md)
proves finite cumulative excess loss almost surely and bounds the
probability of any future excursion past a fixed tolerance.

## Replay

Use the [project environment](../../CONTRIBUTING.md#environment) and the
pinned [Lean setup](../../lean/README.md). From the repository root run

```sh
uv sync --locked --extra dev
uv run fep-formal setup
for probe in specs/filter-actions/check*.py; do
    .venv/bin/python -IB "$probe" || exit 1
done
.venv/bin/python -IB -m unittest discover -s specs/filter-actions -p 'test_*.py'
.venv/bin/python -IB specs/filter-actions/calibrate_portfolio.py --csv specs/filter-actions/ecb-2024.csv --train 160
node --test specs/filter-actions/test*.mjs
python_exe="$PWD/.venv/bin/python"
(cd lean && lake --wfail build FepSketches && lake env "$python_exe" -IB ../specs/filter-actions/native.py)
```

The optional [Ed25519 check](signed_reports.py) uses a script-local
dependency and generates ephemeral keys. Run
`uv run --no-project --script specs/filter-actions/signed_reports.py`.
The [packet fixture](integration/MarketPackets.lean) uses the same report
order and exact posterior masses as the Python receiver.

[The native replay](native.py) builds the two existing margin modules and
all study modules in a fresh temporary directory. It treats Lean warnings
as errors, prints source hashes, and asks Lean for every public theorem's
axioms using the [existing audit parser](../mathematical-foundations/replay/compiler.py).
Only `propext`, `Classical.choice` and `Quot.sound` are allowed.

[The independent rational checks](check.py) cover 6,075 three-state
Bayes cases, the binary crossing above, two strictness boundaries and
all 32 five-reading words of an action-dependent mismatch controller.
They compare normalized filtering with unnormalized hidden-path sums.
The noisy study checks 50 hit prefixes and 93 words across all three regimes.
A separate noiseless control uses hit likelihoods $(1,1,0)$, doubling
the zero-noise study column. Its conditional beliefs agree while its
hit-word probabilities are $d^n$. The numerical examples use mismatch loss.
The reset plots use floating point.
Run `node --test specs/filter-actions/test.mjs` to compare the plotted model
with the reciprocal and probability identities, including long records.

The guides above link each extension to its Lean module and separate
checks. The [EFE policy enumeration](check_information.py) uses exact
Bayesian updates and floating-point logarithms. The
[sensing tests](test-sensing.mjs) check the integer comparisons used for
all decisions in the second experiment. The [discounted tests](test-discounted.mjs)
check the third experiment against the [decimal calculation](check_discounted.py)
and explicit mode and report branches. The [belief tests](test-belief.mjs) check the
fourth experiment against the joint probabilities of the old state, new
state and reading. The [exact arithmetic checks](check_belief.py) also test
the asymptotic estimates. The [market tests](test-market.mjs) cover the fee threshold and signed
state transitions. The [portfolio tests](test-portfolio.mjs) compare the
embedded panel with the CSV and reproduce the Python forecasts. All six
HTML files work offline.
The model tests require Node.js and its built-in test runner.
