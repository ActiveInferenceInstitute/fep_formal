# When a trading fee changes the best sensor policy

[Explore the synthetic market](../../specs/filter-actions/market.html) ·
[Check the frontier](../../specs/filter-actions/integration/MarketFrontier.lean) ·
[Replay signed reports](#replay-two-decisions)

A controller chooses both a sensing intensity and a real-valued position.
It can spend more on sensing to improve the distribution of future decisions.
How much weight must it put on the position before it changes its sensing rule?

**At a fee of one half the threshold doubles.** Just below that fee, the
threshold tends to $8/9$. At the fee itself it is $16/9$. For example,
at unit weight the original square-root actuator is strictly suboptimal
at every fee below one half and optimal at every fee at or above one half.
The minimized expected cost is continuous through the transition.

This is a synthetic two-regime decision problem. The unit move, proportional
fees, quadratic penalty, reporting law and control over the latent transition
are modeling assumptions. There are no price feeds, fitted returns or orders.
A lower model cost makes no claim about realized investment performance.

For a trade that remains open after the report, see
[carried portfolios](portfolio-control.md). Holdings then become part of
the state. The [two-asset example](../../specs/filter-actions/examples/PortfolioHorizon.lean)
shows why a one-period minimizing position can lose over longer horizons.

## Follow one period

Use the [continuous belief model](belief-control.md). At the beginning of
the period $x\in[0,1]$ is the probability of an up move in the current hidden
regime. The controller selects intensity $u\in[0,1]$ and exposure $q\in\mathbb R$
before seeing the next report.

1. Starting flat, enter $q$ units and close them after a move $R$ of $+1$
   or $-1$. The fee per unit is $f/2$ on each fill. The
   [inventory ledger](../../src/fep_formal/formal/inventory_control.lean)
   ends flat. Net cash change is $qR-f|q|$.
2. Charge $q^2$ for exposure and subtract the cash change. The conditional
   cost is $L_f(x,q)=q^2+f|q|-(2x-1)q$.
3. The actuator produces a next-regime up probability
   $p=(1+2x+u^2)/5$. A sensor with accuracy $3/4$ reports up with probability
   $1/4+p/2$. The next belief is $3p/(1+2p)$ on up and $p/(3-2p)$ on down.

The controller sees the **next-regime report only**. Current settlements
are accounted for separately and reveal no additional signal to the filter.
Feeding the move, cash balance or fill history into the filter would change
this POMDP. The economic model also assumes that $q$ has no impact on $p$.

Minimize expected total cost divided by the number of decisions as that
number tends to infinity. Each stage costs expected free energy plus
$w L_f(x,q)$ with $w,f\ge0$. Write $g=H(1/4)$ for the binary sensor entropy
in nats. The EFE term is $g+D(t)$, where $t=|p-1/2|$ and

$$
D(t)=\tfrac12\big((1+t)\log(1+t)+(1-t)\log(1-t)\big).
$$

The original actuator $u_0(x)=\sqrt{\min(1,\max(0,3/2-2x))}$ minimizes
this term alone. It targets a balanced prediction whenever feasible.

## Eliminate an unbounded action

The [round-trip proofs](../../src/fep_formal/formal/compositions/market_hedge.lean)
give the unique minimizer of the exposure loss and the residual cost

$$
q_f(x)=\tfrac12\operatorname{sign}(2x-1)(|2x-1|-f)_+,\qquad
N_f(x)=-q_f(x)^2.
$$

Here $a_+=\max(0,a)$. The position is exactly zero when $|2x-1|\le f$.
A fee of $1/8$, for example, gives the closed no-trade interval
$[7/16,9/16]$. At $w=0$ all exposures tie in the joint objective.

[MarketControl](../../src/fep_formal/formal/compositions/market_control.lean)
eliminates $q$ before applying compact-action arguments. The next belief and
observation probabilities do not depend on $q$. For **any** continuation
value the joint Bellman step exceeds the reduced step by precisely
$w(L_f(x,q)-N_f(x))$, at least $w(q-q_f(x))^2$. The same separation holds
for discounted control. The cumulative bound `sizing_bill` charges every
branch of a history-dependent policy, up to bounded endpoint terms.

[MarketSensor](../../src/fep_formal/formal/compositions/market_sensor.lean)
then proves a bounded continuous bias and an optimal stationary feedback
for every nonnegative pair $(f,w)$. Write $G(f,w)$ for its expected average.
From every initial belief the paired feedback attains $G$. Every number
strictly below $G$ eventually bounds all deterministic history-dependent
competitors from below, uniformly over competitors at that horizon.
`gain_limit` also gives convergence of normalized discounted values along
varying initial beliefs. These statements concern expectations over report
trees. They do not imply almost-sure convergence on each infinite path.

The [comparative statics](../../src/fep_formal/formal/compositions/market_comparative.lean)
allow the entire policy to change. The value increases weakly in $f$ and
decreases weakly in $w$, with

$$
|G(f,w)-G(d,w)|\le w|f-d|/2,\qquad
0\le G(f,w)-G(f,z)\le (z-w)/4\quad(z\ge w).
$$

It is concave separately in either variable. The joint mixture theorem
interpolates the coefficients $w$ and $wf$ of the two cost terms.

## Locate the change of policy

Pair $u_0$ with the current optimal size $q_f$. Its limiting expected cost is

$$
B(f,w)=g-w(1/4-f/2)_+^2.
$$

Define $c=(\sqrt{105}-7)/4\approx0.811738$. For $0\le f<c$, let $W(f)$
be the largest weight such that $G(f,w)=B(f,w)$.
[MarketPhase](../../specs/filter-actions/integration/MarketPhase.lean)
proves existence, attainment and monotonicity of this finite boundary.
The paired policy is optimal **if and only if** $w\le W(f)$.
Above it, one stationary competitor has a strictly positive limiting
advantage from every initial belief. For $f\ge c$ the paired policy is
optimal for all weights. The real supremum `edge` is used only below $c$.

| Fee | Verified statement | Lean proof |
| --- | --- | --- |
| $f=0$ | $W(0)$ is the coupled forecast cutoff, with $417/500\le W(0)<106/125$ | [MarketParity](../../specs/filter-actions/integration/MarketParity.lean) and [PriceCutoff](../../specs/filter-actions/integration/PriceCutoff.lean) |
| $0\le f<1/2$ | $\max(W(0),8/9-(128/81)(1/2-f)^2)\le W(f)<8/9$ | [MarketLight](../../specs/filter-actions/integration/MarketLight.lean), [MarketApproach](../../specs/filter-actions/integration/MarketApproach.lean) and [MarketProbe](../../specs/filter-actions/integration/MarketProbe.lean) |
| $f=1/2$ | $W(1/2)=16/9$ | [MarketIdle](../../specs/filter-actions/integration/MarketIdle.lean) |
| $1/2<f<c$ | $W(f)\ge(16/9)((c-1/2)/(c-f))^2$ | [MarketCeiling](../../specs/filter-actions/integration/MarketCeiling.lean) |
| $f\ge c$ | $G(f,w)=g$ for every weight | [MarketReach](../../specs/filter-actions/integration/MarketReach.lean) |

The bounds leave some individual fee and weight pairs undecided.
[MarketFrontier](../../specs/filter-actions/integration/MarketFrontier.lean)
proves right continuity below $c$, the exact left limit at $1/2$ and
divergence to infinity as $f$ approaches $c$ from below.

A concrete competitor is also available. Set $u=0$ if $x\le1/2$ and
$u=1$ otherwise. For $w\ge1$ and $0\le f\le1/1000$, `push_total` bounds
its expected cost over $n$ periods by
$n(g-w/16-1/3000)$ plus a specified initial correction. Its advantage
over the original rule persists after division by $n$.

### Why the jump occurs

At a balanced prediction the two posterior masses are $3/4$ and $1/4$.
For a small positive displacement $t$, the more likely and less likely
reports have probabilities $(1+t)/2$ and $(1-t)/2$. Below half fees,
write $a=1/4-f/2>0$. For sufficiently small $t$ both positions remain
active. Their magnitudes are $a+3t/(4(1+t))$ and $a-3t/(4(1-t))$.
Weighting their squares cancels the linear terms. The improvement over
the balanced squared size is $9t^2/(16(1-t^2))$.

At $f=1/2$ the inward move stays in the no-trade interval. Only the
outward branch contributes, giving $9t^2/(32(1+t))$. The leading benefit
has halved, while the EFE increment still begins with $t^2/2$.
The global proofs also need attainable actions, invariant belief sets and
lower bounds for all competitors. A local expansion alone cannot establish
the frontier.

### Why the all-weight threshold is lower than the one-step cap

Under repeated full intensity and up reports the maximal belief converges
to $m=(\sqrt{105}-3)/8$, the positive solution of $4m^2+3m=6$.
The interval $[1-m,m]$ is invariant for every intensity and report.
Since $c=2m-1$, sizing vanishes there when $f\ge c$. Conversely, below
$c$ a finite upward branch forces nonzero sizing. `affine_ceiling` turns
the branch probability into a bound on average cost for large $w$.
For an arbitrary starting belief, the stronger fee $11/13$ guarantees
zero optimal exposure immediately after the first report.
An all-weight statement about average cost allows transient trades.

## Forecast error and finite memory

[MarketCalibration](../../specs/filter-actions/integration/MarketCalibration.lean)
ties the signed move to the [two-coordinate forecast](../../specs/filter-actions/examples/VectorBelief.lean).
For a forecast $2y-1$ the excess conditional squared prediction error is
$4(x-y)^2$. This equals four times the sizing regret at zero fees and
bounds four times the regret with fees. Distinct beliefs can give the
same zero exposure. The pathwise result adds **conditional** scores along
prefixes and makes no claim about each realized payoff.

[MarketTable](../../specs/filter-actions/integration/MarketTable.lean)
compiles feedback to $n+1$ memory states for $n>0$. Let $R=49/(38n)$ and
$K=(5/3)(\log(13/7)/5+w)$. Every report path has sizing error at most
$R$. If $|2x-1|+2R\le f$, the device stays flat. With nominal fee $f$,
actual fee $d\ge0$ and horizon $T$, expected regret against any deterministic
history-dependent competitor at the actual fee is bounded by

$$
T\left(2KR+wR^2+w|f-d|/2\right)+K.
$$

The table can have real entries and depends on an optimizing selector.
The construction proves existence and a uniform error bound. Computing
those entries for a general model is a separate numerical task.

## Replay two decisions

[MarketPackets](../../specs/filter-actions/integration/MarketPackets.lean)
and the [Ed25519 adapter](../../specs/filter-actions/signed_reports.py)
share a fixture. Start at $x=3/5$, fee $1/8$, domain 7 and next tick 1.
Use the pushing actuator. The receiver drops early packets without buffering.

| Arrival | Action on this packet | Exposure before update | Belief afterward | Next tick |
| --- | --- | --- | --- | --- |
| 1, up | Accept | $3/80$ | $16/19$ | 2 |
| 1, up | Ignore stale tick | — | $16/19$ | 2 |
| 3, up | Ignore early tick | — | $16/19$ | 2 |
| 2, down | Accept | $85/304$ | $14/29$ | 3 |

A signature can be valid on a packet the receiver ignores. The next
position at $14/29$ is zero. No decision was charged for either rejection.
The tape uses a fresh key and repeats the same payload for tick 1. The
adapter then resends the full ordered list. Only tick 3 advances the
state. The malformed-message tests use a separate key.

- [ReportCodec](../../src/fep_formal/formal/compositions/report_codec.lean)
  proves unique decoding of valid 43-byte bodies and the exact 107-byte
  packet layout. The ASCII prefix `fep_formal/report/bool/v1` plus NUL
  precedes big-endian unsigned 64-bit domain and sequence fields and one
  byte, 0 or 1. A 64-byte signature follows the signed body. The exhausted
  cursor is $2^{64}$ and cannot wrap to zero.
- [AuthenticatedReports](../../src/fep_formal/formal/compositions/authenticated_reports.lean)
  proves ordered acceptance, unchanged state on rejection, batch composition
  and abstract recovery for a verifier complete on every typed message.
- [MarketDelivery](../../specs/filter-actions/integration/MarketDelivery.lean)
  proves recovery for the actual finite fields. It needs only 64-byte
  signatures that verify on representable messages. The domain must fit,
  the starting tick plus list length must be at most $2^{64}$ and reports
  already accepted must form a prefix of the intended list. One complete
  retransmission then gives exactly the intended cursor and posterior.
  No byte sequence advances the exhausted receiver.
- [SignedMarket](../../src/fep_formal/formal/compositions/signed_market.lean)
  connects accepted bytes, posterior updates and the controls for the same
  source prefix. The origin result assumes successful verification implies
  issuance and the issuer records a single authoritative payload per tick.

The adapter uses the `cryptography` library and ephemeral keys. Lean checks
the interface and state machine. The signature primitive, Python runtime,
key provisioning, durable cursor storage and delivery guarantees are external.
The average-cost model counts accepted decisions under its stipulated report
law. Authentication alone cannot guarantee that law, timeliness or liveness.
The [offline explorer](../../specs/filter-actions/market.html) simulates a
verdict. The Python adapter performs signature verification.

## Reproduce the checks

Follow the [pinned Lean setup and replay](active-series.md#reproduce-the-results).
The [study runner](../../specs/filter-actions/native.py) imports the public
aggregate through the examples, compiles the dependent studies and requests
the axioms of every named theorem. The following commands run from the root.

```bash
(cd lean && lake --wfail build FepSketches)
uv run python scripts/audit_formalisms.py --timeout 1200 --receipt output/formalism-audit.json
python_exe="$PWD/.venv/bin/python"
(cd lean && lake env "$python_exe" -IB ../specs/filter-actions/native.py)
node --test specs/filter-actions/test-market.mjs
uv run --no-project --script specs/filter-actions/signed_reports.py
```

The last command uses the script's pinned optional dependency. Once cached,
add `--offline` to `uv run`. The package itself needs no signature library.
