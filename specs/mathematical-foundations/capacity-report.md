# Which reports should share a limited budget?

Two cases sometimes both need a second observation. The analyst has one
slot. Is it enough to buy one report **on average**?

Suppose half the batches contain two offers worth $1/2$ each and the
others contain two worthless offers. A pooled rule buys both valuable
reports and spends one slot on average, saving $1/2$ per batch. A hard
limit of one per batch cuts that saving to $1/4$. On a valuable batch,
any lottery choosing exactly one case achieves the optimum. Independent
coin tosses with the same inclusion probabilities can violate the cap.

If the conditional gains are still uncertain when the subset must be
chosen, see the [two-condition allocation proof](mixture-report.md).

## From joint margins to a comparable score

Use the [selective report model](selective-report.md) with a free report
$Y$, a paid report $Z$, binary terminal actions and a fee $c$. Its
joint saving $s_y$ already contains the probability $m_y$ of $Y=y$.
For an offer that has actually arrived, the relevant score is

$$
v(y) = s_y/m_y.
$$

For instance a rare offer of mass $1/10$ and joint saving $1/25$ is worth
$2/5$ on arrival. It outranks an offer of mass $9/10$ and joint saving
$9/100$, worth only $1/10$ on arrival. Using the joint scores would
reverse this choice. Lean extends the quotient by zero on impossible
reports, proves $m_y v(y)=s_y$ everywhere and shows that an extra fee
$d$ reduces the score by $d$ on supported reports.

The batch problem begins after the **whole** free batch is observed.
Use scores conditional on that information. Single-case scores suffice
only when seeing the other free reports leaves the relevant conditional
values unchanged. Each purchase uses one slot. The expected savings add
and purchasing for one case does not improve the decisions for other
cases. Neither assumption follows from a table of marginal accuracies.

## A certificate for every capacity

Let $I$ be finite and $k$ a nonnegative integer. Write $q_i$ for inclusion
probabilities in $[0,1]$ with $\sum_i q_i\le k$. Every lottery on subsets
of size at most $k$ induces such probabilities. The relaxation alone
does not constrain how a device samples its subset.

For any price $t\ge 0$ the upper bound and exact shortfall are

$$
U_k(t)=kt+\sum_i (v_i-t)_+,
$$

$$
U_k(t)-\sum_i q_i v_i =
t\left(k-\sum_i q_i\right)+
\sum_i\left[(1-q_i)(v_i-t)_++q_i(t-v_i)_+\right].
$$

Each term is nonnegative. Buy above the price, skip below it and allocate
ties so that a positive price uses all slots. Those conditions are
necessary and sufficient for equality. The price is an accounting device
for scarce slots. The monetary or loss-equivalent fee already enters $v$.

One deterministic subset attains the bound at a price in
$\{0\}\cup\{v_i:v_i>0\}$. To see this, take a best feasible subset.
Deleting an item cannot help, so every selected score is nonnegative.
No omitted score beats any selected score, by exchange. A positive
omitted score implies a full subset. The largest omitted score, floored
at zero and taken as zero when nothing was omitted, therefore certifies
the subset. This also covers an empty batch or zero capacity. Operationally
one can sort the positive scores and take up to $k$ of them.

For any such supporting price, the optimal saving $V_m$ at a different
capacity satisfies $V_m-V_k\le (m-k)t$. The next slot thus cannot be
worth more than the preceding one.

## When the price must be shared

Take a finite distribution of batches and use one price across batches.
The expected upper bound still applies when only the **mean** number
of reports is capped. For a hard-feasible rule, equality holds exactly
when that price certifies the rule on every batch of positive probability.
An impossible batch imposes no condition. Being able to choose a different
price for each batch is sufficient for the hard problem alone.

In the opening example the valuable batch requires a price of $1/2$,
while the worthless batch requires zero. The two optima and the violation
of hard feasibility by the pooled optimizer are proved separately. A
general converse about attainment for arbitrary pooled capacities is
outside the Lean claims here.

## Evidence and replay

[CapacityReport.lean](CapacityReport.lean) imports the finite joint-report
calculation. [CapacityReportChecks.lean](CapacityReportChecks.lean)
proves the two-batch example and audits the declarations.

| Claim | Lean declarations |
|---|---|
| Conditional score and fee shift | `net_joint`, `net_shift` |
| Upper bound and every equality case | `gap`, `weak`, `tight_iff` |
| Deterministic witness and finite price search | `choose_sum`, `feasible_choose`, `attainment_price`, `attainment`, `duality` |
| Capacity sensitivity | `support`, `diminishing` |
| Mean constraint and common-price equality | `mean_bound`, `common_iff` |
| Two simultaneous offers | `hard_maximum`, `pooled_maximum`, `overspend`, `tie` |

The [integer checker](check_capacity_report.py) enumerates every batch
of length zero through four with scores in $\{-1,0,1,2\}$, including
capacity one larger than the batch. It compares exhaustive subsets with
price bounds and checks 335,544 feasible fractional-rule and price pairs.
For two equiprobable batches of length two, it independently enumerates
all pooled subsets. A hard cap lowered the optimum in 42 of the 768
ordered batch-pair and capacity settings. These are finite comparisons.
The proportions have no population interpretation.

The [finite report lab](report-lab.html) lets you vary three scores and the
hard capacity to inspect the selected offers, supporting price, and tight
dual bound.

From the repository root with the pinned Mathlib cache available, run

```bash
uv run python -IB specs/mathematical-foundations/check_capacity_report.py
bash specs/mathematical-foundations/verify_decision_policy.sh
```
