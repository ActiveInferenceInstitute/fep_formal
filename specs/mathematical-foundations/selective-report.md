# When is a second report worth buying?

A first report $Y$ arrives for free. On seeing its value $y$ the observer
can pay $c$ for a second report $Z$. The observer then chooses one of two
actions to minimize expected loss including fees. A single finite kernel
$K(y,z\mid x)$ describes both reports given the state. It allows dependence
between the reports even after conditioning on the state. Buying the second
coordinate reveals it without changing the state or the joint law.

The [finite reading horizon](../finite-map-information/MathlibReadingHorizon.lean)
optimizes trees with menus of available sensors. Here the horizon has just
one purchase opportunity. This permits an exact comparison with **both**
fixed schedules and a description of **all** optimal randomized purchase
rules, with the terminal action optimized given the available information.

[Switching after a second report](switch-report.md) considers any finite
action set and compares these savings under different joint laws.

## Two applications of the same margin identity

With prior $p$ and a real loss table $L$, set

$$
g_{yz}=\sum_x p(x)K(y,z\mid x)[L(x,1)-L(x,0)],\qquad
m_y=\sum_{x,z} p(x)K(y,z\mid x).
$$

Write $P(v)=\sum_i\max(0,v_i)$ and $D(v)=\min(P(v),P(-v))$.
The [joint margin identity](joint-risk-margins.md) gives the saving from
buying on event $y$, in units of total expected loss,

$$
s_y=D((g_{yz})_z)-c m_y.
$$

Buying is strictly worthwhile when both opposing totals exceed $c m_y$.
The mass factor matters even at a constant price. A zero-mass prefix always
ties. No division by $m_y$ or fallback posterior is necessary.

Let $R_0$ be the optimal risk using only $Y$ and $R_1$ the optimal risk
using both coordinates before fees. Apply the identity again, with the
choice between stopping and buying in place of the final action. Then

$$
R^*=R_0-P(s),\qquad \min(R_0,R_1+c)-R^*=D(s).
$$

A selective policy strictly beats both schedules exactly when some
prefix has positive saving and another has negative saving. If $q_y$
is the purchase probability, excess risk over $R^*$ is

$$
\sum_y [(1-q_y)\max(0,s_y)+q_y\max(0,-s_y)].
$$

Every optimizer buys on positive savings, stops on negative savings and
may randomize at zero. Increasing the fee strictly can only decrease or
maintain the purchase probability $B=\sum_y m_y q_y$, even across ties.
If a rule is optimal at a nonnegative fee $c$, the same rule minimizes
fee-free risk subject to usage at most its own $B$. The attained bound
is $R^*-cB$. This certificate requires a rule attaining the given budget.

This constrains expected usage. For simultaneous offers with a fixed
number of slots, see the [hard capacity calculation](capacity-report.md).

## A fractional budget

Predict a fair bit with unit error cost. With probability $1/3$, independently
of the bit, an offer reveals the bit for the quoted fee. Otherwise the paid
coordinate is constant. The free report identifies the type of offer.

- At $c=1/4$ the savings are $1/12$ and $-1/6$. Buying only the revealing
  offer costs $5/12$ overall, beating the best fixed schedule by $1/12$.
- At $c=1/2$ the revealing offer ties. Taking it half the time uses a total
  budget of $1/6$. The certified minimum error probability is $5/12$.

## Proof and replay

[SelectiveReport.lean](SelectiveReport.lean) uses namespace
`FEP.SelectiveReport`. [SelectiveReportChecks.lean](SelectiveReportChecks.lean)
proves the example and checks the unused-prefix case.

| Claim | Declaration |
| --- | --- |
| Prefix risk and price | `first_jointRisk`, `surplus_eq`, `worth_price_iff`, `surplus_null` |
| Value against fixed schedules | `saving_eq`, `fixed_gap`, `strict_advantage_iff` |
| Randomized rules and attainment | `regret_eq`, `optimal_iff`, `minimum` |
| Price and budget | `cost_affine`, `usage_antitone`, `budget_minimum` |

The [integer checker](check_selective_report.py) enumerates all joint laws
of three bits with masses in quarters. Four loss tables and four fees
give 5,280 experiments. Each compares 36 deterministic policies and nine
randomized gates. Run both checks from the repository root with the
pinned Mathlib cache available.

```bash
uv run python -IB specs/mathematical-foundations/check_selective_report.py
bash specs/mathematical-foundations/verify_decision_policy.sh
```
