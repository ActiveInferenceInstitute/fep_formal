# When does it pay to carry inventory?

[Try two time series and a shared ledger](../../specs/filter-actions/portfolio.html) ·
[Read the worked Lean example](../../specs/filter-actions/examples/PortfolioHorizon.lean) ·
[Reproduce the calculations](#reproduce-the-calculations)

Consider a controller starting with no inventory. It pays two units per
unit traded in either of two assets. The first has expected move $3/2$ and
the second zero. A position $(x,y)$ costs $x^2+y^2+(x-y)^2$ per period in
risk. This penalizes a mismatch, so holding some of the second asset can
help even though its expected move is zero.

**Staying flat uniquely minimizes the first period's portfolio cost.**
Now compare that policy with moving immediately to $(1/2,1/4)$ and
holding it. Both policies use the same nonlinear sensing rule. With no
permanent price impact, the trade costs $3/2$ once and saves $3/8$ every
period, starting immediately.

| Periods completed | Cost of buying and holding minus cost of staying flat |
| --- | ---: |
| 1 | $9/8$ |
| 3 | $3/8$ |
| 4 | $0$ |
| 5 | $-3/8$ |

After four periods the policies tie. **From the fifth onward the target
wins.** This comparison concerns two specified policies. The stronger
infinite-horizon result proves that buying and holding achieves the
minimum expected average cost against every deterministic policy with
access to the report history. The gain is the original sensor's gain
minus $3/8$. The example uses synthetic quantities and leaves the
position open at the horizon. Requiring liquidation changes the problem.

## Choose the trade for the actual horizon

The four-period tie can be misleading. The full long-run target is too
large for a short holding period. In the same example with zero impact,
the [optimal order for a horizon of $n$ periods](../../specs/filter-actions/integration/PortfolioEntry.lean)
starts smaller. Choose the following holdings once, then keep them.

| Periods $n$ | First asset | Second asset | Cost saved over staying flat |
| --- | ---: | ---: | ---: |
| 1 | $0$ | $0$ | $0$ |
| 2 through 4 | $(3/2-2/n)/4$ | $0$ | $(3n-4)^2/(32n)$ |
| 5 or more | $1/2-1/n$ | $1/4-1/n$ | $3n/8-3/2+2/n$ |

**Two periods suffice for a strictly better decision.** At $n=2$,
buying $1/8$ of the first asset and zero of the second saves $1/16$.
The second enters at five periods. From that point the full long-run
target costs exactly $2/n$ more in total than the horizon-specific order.

Why can the controller ignore opportunities to trade later?
[PortfolioFinite](../../specs/filter-actions/integration/PortfolioFinite.lean)
proves a reduction for arbitrary finite asset sets, constant mean,
proportional fees, zero impact and no liquidation. A lower bound on
$n$ times the holding cost plus the initial turnover charge extends to
every adaptive policy. The proof allocates a fraction of the charge to
each remaining step and uses the triangle inequality after a rebalance.
The sensor recursion independently attains its lower bound.
[PortfolioPlan](../../specs/filter-actions/integration/PortfolioPlan.lean)
combines the two arguments. No deterministic strategy changing the order
or intensity after each report has lower expected cost. The target is
unique among constant holdings. With midpoint impact the same plan has
a bounded total shortfall, even as the horizon grows.

## What the controller knows

The [single-position model](market-control.md) closes its position each
period. Here the state is a pair $(b,z)$, where $b$ is a probability law
on a hidden bit and $z$ is the carried vector of holdings. The action is
a sensing intensity $u\in[0,1]$ and the next vector $q$. The asset set is
finite. Each controller position lies in $[-1,1]$. There is a shared cash
account, with unrestricted borrowing and no margin or gross leverage constraint.

1. Write $x=b(\mathrm{true})$. The forecast of the external price move is
   $\mu(x)=x\mu_+ +(1-x)\mu_-$. Select $(u,q)$ before seeing the report.
2. Execute $q-z$ at the prices below. The new holdings earn the external
   move. The controller uses the conditional mean in its expected cost.
3. As in the [binary plant](belief-control.md), the next hidden up
   probability is $p=(1+2x+u^2)/5$. The report is positive with probability
   $1/4+p/2$. The posterior is $3p/(1+2p)$ after a positive report and
   $p/(3-2p)$ otherwise. Carry $q$ into the next state in both cases.

Reports alone update the belief. Holdings are known. Balances, prices,
realized shocks and signature failures supply no additional observations.
The control changes the latent transition. Trading affects execution and
marks, while the report distribution is independent of the trade.

## Trace one order through the book

Use loading vector $\ell$, impact strength $\gamma\ge0$, unit fees $f_i$
and slippage coefficients $s_i$, all fees and slippage nonnegative.
For trade $d=q-z$ the common factor move is $\ell^\top d$. Asset $i$
receives permanent shift $D_i=\gamma\ell_i(\ell^\top d)$. A trade in one
asset can move a second asset's mark even if its inventory stays fixed.

| Quantity | Update |
| --- | --- |
| Fill price | $P_i+D_i/2+s_i d_i$ |
| Next mark | $P_i+D_i+R_i$ for external move $R_i$ |
| Shared cash change | $-\sum_i(d_i(P_i+D_i/2+s_i d_i)+f_i\lvert d_i\rvert)$ |
| Friction | $F(z,q)=\sum_i(f_i\lvert d_i\rvert+s_i d_i^2)$ |
| Inventory potential | $\Phi(q)=\gamma(\ell^\top q)^2/2$ |

Marked wealth is cash plus the value of all holdings. The
[ledger proof](../../src/fep_formal/formal/compositions/portfolio_impact.lean)
applies the existing [self-financing execution](../../src/fep_formal/formal/inventory_control.lean)
to each coordinate and posts each cash increment once. It proves

$$
\Delta W = q^\top R - F(z,q) + \Phi(q)-\Phi(z).
$$

The potential terms cancel between adjacent steps. With zero external
moves, a return to the initial holdings restores every initial mark and
debits exactly the accumulated friction from cash. Any nonzero trade
makes that loss strict if every coordinate has a positive fee or slippage.

In the [interactive ledger](../../specs/filter-actions/portfolio.html),
book the default order and then return to start with external moves off.
The first order shifts the two marks by $0.36$ and $0.18$. Its marked
wealth rises by $0.216$. The round trip leaves cash lower by $0.072$.
The ledger permits unrestricted holdings, including the demonstration's
target of $1.2$. The long-run theorem uses the smaller box above.

### Why midpoint execution matters

[Repricing the same fills](../../specs/filter-actions/examples/PortfolioExecution.lean)
at $P_i+tD_i+s_i d_i$ adds $(1/2-t)\gamma(\ell^\top d)^2$ to the wealth
change. With zero external moves and friction, positive strength and a
nonzero factor trade, a trade and its reverse generate a positive book
gain exactly when $t<1/2$. That gain diagnoses the execution convention.
At or above the midpoint the two-order gain is nonpositive even with
nonnegative friction. The long-run invariance proof below uses the
midpoint exactly.

## Solve the joint control problem

The [portfolio controller](../../src/fep_formal/formal/compositions/portfolio_control.lean)
adds $w\ge0$ times risk less wealth change to the sensor's expected free
energy. Write $A(q)=\sum_i r_i q_i^2+(a^\top q)^2$ for risk, where
$r_i\ge0$. Risk loading $a$ and impact loading $\ell$ can differ.
First solve the problem with stage cost

$$
c_0((b,z),(u,q))=\operatorname{EFE}(b,u)+
w\,[A(q)+F(z,q)-q^\top\mu(x)].
$$

The [static optimizer](../../src/fep_formal/formal/compositions/portfolio_choice.lean)
certifies minima on convex constraints using a first-order inequality
that keeps the absolute fees intact. Positive $r_i+s_i$ in each coordinate
gives uniqueness. Without a box, staying at $z$ is optimal in one period
exactly when every coordinate of $\mu-2r\odot z-2a(a^\top z)$ has absolute
value at most its fee. This condition remains sufficient on any set
containing $z$. Future costs depend on $q$, so this one-step test alone
does not solve the dynamic problem.

### Continuous belief and the undiscounted limit

At fixed action both successor portfolios equal $q$. Restricting a
Lipschitz continuation to that slice leaves its Lipschitz bound intact.
The [report-weighted filter estimate](../../src/fep_formal/formal/compositions/sensor_stability.lean)
then contracts by $2/5$ in the maximum metric. The stage bound increases
by at most $w\sum_i(f_i+4s_i+\lvert\mu_{+,i}-\mu_{-,i}\rvert)$ over the
sensor bound. The factor four comes from squared turnover on the box.
The [average-limit theorem](../../src/fep_formal/formal/compositions/average_limit.lean)
gives a continuous bias $h$, a gain $g$ and an attaining feedback with

$$
g+h(b,z)=\min_{u,q}\big[c_0((b,z),(u,q))+
\mathbb E[h(b',q)\mid b,u]\big].
$$

Restoring impact adds $V(z)-V(q)$ to the stage, where $V=w\Phi$.
The [potential transfer](../../src/fep_formal/formal/compositions/potential_control.lean)
replaces $h$ by $h+V$ without changing any Bellman gap.
**One optimal feedback works for every midpoint impact strength and
loading.** The gain stays fixed. For any policy over $n>0$ decisions,
the absolute difference between its expected average costs with and
without impact is at most $w\gamma(\sum_i\lvert\ell_i\rvert)^2/(2n)$.
The finite-horizon correction in the opening example, with loading
$(1,-1)$, is $-\gamma/32$ in total cost.

The discounted optimal value times $1-\beta$ converges to $g$ as
$\beta$ approaches one from below, even along varying initial states.
This statement concerns values. It imposes no convergence or continuity
of the chosen feedback. Expected averages use finite branching at each
horizon. Every lower benchmark strictly below the gain eventually bounds
all deterministic history policies from below.

When $\mu_+=\mu_-$, the [target theorem](../../src/fep_formal/formal/compositions/portfolio_target.lean)
selects a minimizer of $A(q)-q^\top\mu$ on the box. The square-root sensor
policy and a single rebalance to this target attain the gain. The
finite-horizon bound charges the initial friction once. With proportional
costs alone the triangle inequality also gives the bias equation for
this policy. Quadratic slippage can favor splitting an initial move.

### Reports, delayed packets and realized outcomes

[PortfolioStream](../../specs/filter-actions/examples/PortfolioStream.lean)
uses the [existing packet receiver](../../src/fep_formal/formal/compositions/signed_market.lean).
Carry the cursor, posterior, inventory and book between batches. A rejected
packet cannot trigger a rebalance. Under the verifier's acceptance contract
and consistency of issued messages with a stream, the accepted decisions
and ledger follow exactly the corresponding stream prefix starting at
the cursor. The proof assumes the external signature verdict and the
initial agreement between the inventory state and the physical book.

The path identity makes the difference between realized cost and $ng$
explicit. For a feedback attaining the bias equation, it equals the
initial bias minus the final bias, plus the sum of realized next biases
less their conditional means, minus $w\sum q^\top(R-\mu)$. External moves
can be arbitrary in that identity. Average optimality is an expectation
under the model, indexed by accepted decisions. It supplies no delivery
guarantee, signature security proof or pathwise return guarantee.

## Test a lagged forecast on historical data

The [256-row panel](../../specs/filter-actions/ecb-2024.csv) uses US
dollars and pounds sterling per euro on consecutive ECB publication
dates in 2024. For each series compute simple returns $P_t/P_{t-1}-1$.
Use the sign of the current **USD** return to forecast each next return
and the probability it is strictly positive. Flat USD observations join
the non-up group. Each training example uses three adjacent observations.

Freeze means and event frequencies after 160 target returns from
4 January through 19 August. The first test origin is 19 August.
The next 94 target dates run from 20 August through 31 December.
Update only the lag label. The baseline uses the same 160 targets
without conditioning. Intervals span publication gaps as observed.

| Lag group | Training size | Training USD rises | Training GBP rises | Test size | Test USD rises | Test GBP rises |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| USD up | 87 | 44 | 35 | 43 | 22 | 16 |
| USD flat or down | 73 | 44 | 33 | 51 | 20 | 22 |

The [stored integer sample and proof](../../specs/filter-actions/examples/PortfolioPanel.lean)
compute the counts from the complete ordered panel. The score for a binary
event $y$ with forecast probability $p$ is $(p-y)^2$. Lower is better
for every column in the next table. Return errors are in squared basis
points, with one basis point equal to $10^{-4}$ of simple return.

| Series | Forecast | Brier | Mean log loss in nats | Mean squared return error |
| --- | --- | ---: | ---: | ---: |
| USD per EUR | Pooled | 0.257819 | 0.708846 | 1777.82 |
| USD per EUR | Lagged | 0.267704 | 0.729150 | 1817.70 |
| GBP per EUR | Pooled | 0.241263 | 0.675584 | 903.53 |
| GBP per EUR | Lagged | 0.240610 | 0.674230 | 899.37 |

The lagged forecast did worse on USD and slightly better on GBP.
Lean proves the pooled Brier score minus the lagged score is exactly
$-7495394753/758301778800$ for USD and $1980815743/3033207115200$
for GBP. [PortfolioReturns](../../specs/filter-actions/integration/PortfolioReturns.lean)
also proves the signs of the summed squared return error differences
and encloses those differences and the six fitted means in rational
intervals of width $10^{-20}$. It uses the same published observations
and lag split as the directional calculation. The [Python calculation](../../specs/filter-actions/calibrate_portfolio.py)
uses rational arithmetic for the means, covariances and squared errors,
and computes logarithms numerically. The [panel checks](../../specs/filter-actions/test_portfolio_panel.py)
compare the dated integer rows with every CSV field and recompute scores.
The [browser](../../specs/filter-actions/portfolio.html) uses floating
point. Moving its training boundary is exploratory.

### How calibration connects to control

[PortfolioCalibration](../../src/fep_formal/formal/compositions/portfolio_calibration.lean)
proves the projection identities for means and population covariances,
positive semidefiniteness, and the squared-error decomposition. Grouping
by a forecast gives Brier score equal to uncertainty minus resolution
plus squared calibration error. Conditional sample means minimize training
squared error. The held-out results illustrate why this property alone
cannot justify a predictive claim.

[PortfolioTransfer](../../src/fep_formal/formal/compositions/portfolio_transfer.lean)
turns two groups into a pair of mean vectors. Fitting commutes with
projecting onto any fixed holdings. Interpolating those means at a
belief gives the same portfolio forecast as interpolating the fitted
scalar projections. When the two vectors change by $\delta_+,\delta_-$,
define $\epsilon=w\sum_i\max(\lvert\delta_{+,i}\rvert,\lvert\delta_{-,i}\rvert)$.
With the same risk, fees, actuator and observation model, the optimal
average changes by at most $\epsilon$. Against any history policy in the
refitted model the original feedback's expected excess total cost is at
most $2n\epsilon+C+w\gamma(\sum_i\lvert\ell_i\rvert)^2/2$, for a fixed
bias bound $C$ independent of the refit, horizon and initial state.

[PortfolioRefit](../../specs/filter-actions/integration/PortfolioRefit.lean)
illustrates one explicit choice of scale. Set one unit of simple return
equal to one unit of additive change. Use the two fitted lag vectors
as the endpoint forecasts, then replace both by their pooled vector.
Lean bounds the absolute change of the optimal average by
$0.00059466w$. With illustrative fees of $0.0005$ and $0.0004$ per unit,
staying flat minimizes the one-period portfolio cost from zero for
every interpolated belief. Both claims are about this normalized model.

An observed lag class and a hidden regime have different meanings.
The historical experiment estimates conditional simple returns. To use
them as additive external moves requires a choice of units and a model
relating the labels to beliefs. The experiment estimates neither causal
execution impact nor the plant's response to intervention. No orders are
sent and no profitability claim follows from these scores.

## Reproduce the calculations

Source © European Central Bank, Frankfurt am Main, Germany.
[Euro foreign exchange reference rates](https://www.ecb.europa.eu/stats/policy_and_exchange_rates/euro_reference_exchange_rates/html/index.en.html)
are available free of charge and published for information. See the
[ECB terms of use](https://www.ecb.europa.eu/services/using-our-site/disclaimer/html/index.en.html).
The [extractor](../../specs/filter-actions/extract_ecb.py) selects 2024,
sorts dates in ascending order and renames USD and GBP to `asset_a`
and `asset_b`. Published decimals are unchanged. Scaling by 100,000 in
Lean, indexing to 100 in the chart, returns, estimates and scores are
transformations made for this study.

From the repository root, after [environment setup](../../CONTRIBUTING.md#environment),
the pinned sample and all calculations work offline.

```sh
p=specs/filter-actions
.venv/bin/python -IB "$p/calibrate_portfolio.py" --csv "$p/ecb-2024.csv" --train 160
.venv/bin/python -IB -m unittest discover -s "$p" -p 'test_*.py'
node --test "$p/test-portfolio.mjs"
python_exe="$PWD/.venv/bin/python"
(cd lean && lake --wfail build FepSketches && lake env "$python_exe" -IB ../specs/filter-actions/native.py)
```

To check the source independently, download the
[ECB historical archive](https://www.ecb.europa.eu/stats/eurofxref/eurofxref-hist.zip)
and run `.venv/bin/python -IB specs/filter-actions/extract_ecb.py /path/to/eurofxref-hist.zip --check`.
The check compares the selected bytes with both the tracked CSV and SHA-256
`ff07778f07ad40f2dc791a784786da05a639189cb72baa0e4072293d588a74b1`.
The complete archive changes as later dates arrive. A revision to the
selected rates requires a new review of the panel and the calculations.
