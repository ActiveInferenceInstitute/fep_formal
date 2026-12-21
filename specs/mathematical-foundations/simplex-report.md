# How many draws can uncertainty require?

Suppose one of three inspections would save one error and the other two
would save none. You have time for one inspection. An informed observer
saves one error for sure. A lottery over just two inspections leaves a
third possibility uncovered, with regret one. Drawing uniformly across
all three makes the worst expected regret $2/3$.

This extends to $m$ inspections and $m$ possible worlds. World $i$
rewards only inspection $i$. For any feasible inclusion probabilities
$q$, the shortfall in that world is $1-q_i$. Since $\sum_i q_i \le 1$,
the smallest inclusion probability is at most $1/m$. The uniform
lottery attains regret $1-1/m$ and is the only optimal inclusion vector.
Every optimal lottery needs at least $m$ positive draws. Thus the
[two-world construction](mixture-report.md) cannot give a fixed limit
on support as the number of possible worlds increases.

## The decision problem

Let $A_w$ be a vector of additive net gains over a finite set of offers,
one vector per world in a finite nonempty family. Allow negative gains
and charge any inspection fee inside each gain. The realized vector is
a convex combination of these vectors with **one common set of weights**
across all offers. The condition is fixed without access to the private
draw. The observer samples a subset of at most $k$ offers. A comparator
knows the realized gain vector before choosing its subset.

With marginal inclusion vector $q$ and any fixed rival $x$, regret is
linear in the gain vector. A bound at each listed world therefore covers
every mixture, even if the comparator chooses a different rival for
each mixture. This assumes the gains themselves mix linearly. Mixing
physical observation channels before computing optimal conditional
decisions need not have that property.

## Check a candidate without enumerating subsets

Use the [hard-cap price](capacity-report.md)
$B(v,d)=kd+\sum_i\max(0,v_i-d)$ for $d\ge0$. It bounds $v\cdot x$ for
every fractional rival with $0\le x_i\le1$ and $\sum_i x_i\le k$.
The following witnesses enclose the minimax regret.

- **Upper bound.** For a lottery over admissible subsets, compute $q$
  and choose a nonnegative price $t_w$ for each world. The maximum
  of $B(A_w,t_w)-A_w\cdot q$ is an upper bound.
- **Lower bound.** Give a feasible rival $u_w$ for each world, probability
  weights $z$ over worlds and a shared nonnegative price $d$. Write
  $v=\sum_w z_w A_w$. The weighted comparator reward minus the price
  bound, $G=\sum_w z_w A_w\cdot u_w-B(v,d)$, is a lower bound against
  every feasible fractional plan.

For a valid upper bound $r$ on this plan's regret the gap is

$$
r-G=B(v,d)-v\cdot q+
\sum_w z_w\bigl(r-A_w\cdot(u_w-q)\bigr).
$$

Both the pricing error and all the weighted slacks are nonnegative.
Equality requires exact pricing of the plan and equal regret $r$ against
the specified rival in every world with positive weight. Those conditions
also suffice. Zero-weight worlds still need to obey the upper bound.

## Why matching witnesses always exist

Index a finite game by all allowed subsets $S$ and the listed worlds $w$.
The entry is the informed maximum at $w$ minus the reward of $S$ there.
The expected loss is bilinear on two compact convex probability simplices.
Mathlib's saddle point theorem gives a lottery over subsets and a
distribution over worlds. Against every pure world the lottery does at
least as well as any fixed subset does on average under that distribution.

Apply hard-cap attainment separately to each world to get $u_w,t_w$.
Apply it once more to the blended gain vector to get a subset and the
common price $d$. Using this subset in the saddle inequalities makes
every upper comparison at most $G$. The lower bound gives equality.
This proves existence for arbitrary finite nonempty world families and
even empty offer sets or zero capacity. The proof is noncomputable and
gives no general efficient search algorithm or sharp support upper bound.

## Reproduce the checks

[SimplexReport.lean](SimplexReport.lean) and
[SimplexReportChecks.lean](SimplexReportChecks.lean) separate the general
result from the family requiring many draws.

| Claim | Lean declarations |
| --- | --- |
| Weighted payoffs and feasibility | `single_weight`, `mean_le`, `payoff_blend`, `blend_payoff`, `feasible_blend`, `feasible_plan` |
| Finite coverage and certificates | `endpoints`, `upper`, `lower`, `gap`, `active`, `certified` |
| Existence against fractional plans | `saddle`, `attainment`, `minimax` |
| Support lower bound | `optimal`, `necessary`, `unique`, `insufficient`, `three`, `two_insufficient` |

The [exact checker](check_simplex_report.py) searches pure draws,
two-draw crossings and three-draw equalizers. Separately, it intersects
score ties, zero crossings and the edges of the world-weight triangle.
Each cell fixes the ordering and signs of the scores, so the dual is
affine there. Matching rational values certify each result independently
of whether the search found every candidate.

The grid uses ordered lists of zero through three offers. Each offer
has one of the eight signed triples in $\{-1,1\}^3$ or the all-zero
triple. Capacities range from zero to one above the list length.
Randomization improves on pure draws in 1,362 of 3,998 games. In 12 games
the best pair falls strictly short of three draws. The opening example
is checked separately. These counts include ties and repeated offers.

From the repository root with the pinned Mathlib cache available, run

    uv run python -IB specs/mathematical-foundations/check_simplex_report.py
    bash specs/mathematical-foundations/verify_decision_policy.sh
