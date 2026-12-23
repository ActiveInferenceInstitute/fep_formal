# When should the observer randomize?

Two simultaneous cases compete for one inspection. Under one operating
condition the first inspection saves one error and the second saves
nothing. Under another, only the second helps and it saves half an
error. The observer chooses a lottery before learning the condition.
A better informed observer chooses after learning it. How small can the
largest gap in expected savings be?

Always buying the first report risks losing half an error. Choose the
first with probability $2/3$ and the second otherwise. Either condition
then gives a shortfall of $1/3$. This is optimal. Weighting the first
condition by $1/3$ makes each inspection worth $1/3$ on average, while
an informed decision is worth $2/3$. The lottery probability and the
weight used to prove its optimality differ.

For a finite family of gain vectors, [the simplex argument](simplex-report.md)
shows how a third world can make two draws insufficient.

The [finite report lab](report-lab.html) plots the two world regrets and
locates the minimax lottery probability for editable gains.

## What the observer knows

The free reports have arrived. Use the conditional net gains in
[hard capacity](capacity-report.md), including fees. Let $a,b$ be two
possible gain vectors on the same finite set of offers. A single unknown
weight $w$ determines the realized vector $v=wa+(1-w)b$. Each draw buys
at most $k$ reports. A lottery has inclusion probabilities $q_i$ and
expected savings $v\cdot q$. The gains must add across inspections.
The condition is fixed before the private random draw. An adversary who
can react to that draw would face a different problem.

The segment assumption concerns the **gains**. Blending two generative
laws can change posterior probabilities and optimal terminal actions.
That operation need not interpolate the resulting conditional gains
linearly. Any adaptation of terminal actions to the operating condition
must be warranted by the information available when acting.

For every fixed rival $x$ the excess $v\cdot(x-q)$ is affine in $w$.
Thus checking the two endpoints against every feasible rival suffices
even when the rival can adapt to the realized gain vector.

## A certificate of optimality

Let $H(v)$ be the sum of the largest positive gains up to the cap.
For any nonnegative price $d$, the upper bound

$$
B(v,d)=kd+\sum_i\max(0,v_i-d)
$$

holds for all fractional plans with $0\le q_i\le1$ and $\sum_i q_i\le k$.
An appropriate price gives equality with $H(v)$.

For a feasible lottery $q$ on two subsets, two prices bound the
endpoint regrets above by $B(a,t_a)-a\cdot q$ and $B(b,t_b)-b\cdot q$.
For feasible rivals $u,v$ and any $z$ in the unit interval, the worst
regret of **every** feasible plan is at least

$$
z(a\cdot u)+(1-z)(b\cdot v)-B(za+(1-z)b,d).
$$

Indeed the weighted mean of the two rival advantages cannot exceed
their maximum. The price bounds the plan's weighted payoff. If both
upper bounds meet or fall below this lower bound, the lottery is
optimal even against fractional alternatives.

## Why two subsets always suffice

Each admissible subset $i$ has losses $A_i,B_i$ relative to the informed
endpoint choices. Consider the pure subsets and pairs $i,j$ for which
$A_i>B_i$ and $B_j>A_j$. In each such pair give $i$ probability

$$
p=\frac{B_j-A_j}{A_i-B_i+B_j-A_j}.
$$

This equalizes the two expected losses. Minimize their maximum over
this finite list and call the result $r$. A single weight $z$ will
certify the answer if $z A_i+(1-z)B_i\ge r$ for all $i$.

Each positive slope $A_i-B_i$ imposes a lower bound on $z$, each
negative slope an upper bound. The pure comparisons ensure these
half-intervals each intersect the unit interval. Zero slopes already
satisfy the inequality. Every lower bound is at most every upper
bound, because the equalizing lottery for that pair has cost at least
$r$. Take the largest lower bound or zero if larger. Price the resulting
blended vector by the hard-cap theorem. This gives an attaining
certificate for any finite offer set, even with signed returns, zero
capacity, slack capacity or ties.

This argument enumerates subsets to prove existence. The separate
numerical check computes the dual by sorting blended scores at the
endpoints and wherever two score lines cross each other or zero. Between
consecutive crossings the selected sum is affine, so a dual maximum
occurs at a breakpoint.

## Check the claims

[MixtureReport.lean](MixtureReport.lean) imports the hard-cap theorem.
[MixtureReportChecks.lean](MixtureReportChecks.lean) proves the opening
example, including uniqueness of the optimal inclusion probabilities.

| Claim | Lean declarations |
| --- | --- |
| Linearity and feasibility | `payoff_mix`, `mix_payoff`, `regret_mix`, `mix_regret`, `feasible_mix` |
| Endpoint comparison and certificates | `endpoints`, `upper`, `lower`, `certified` |
| Finite construction | `balance_mem`, `pure`, `cross`, `finite_pair`, `attainment_two` |
| Two inspections | `optimal`, `necessary`, `unique`, `deterministic` |

The [rational check](check_mixture_report.py) compares the pair and
price constructions on all ordered lists of zero through three offers
with each endpoint score in $\{-1,0,1\}$ and capacities from zero to
one above the list length. Randomization strictly improves on the best
pure subset in 1,224 of 3,998 games. These counts describe a finite
grid with repeated and degenerate cases.

From the repository root with the pinned Mathlib cache available, run

    uv run python -IB specs/mathematical-foundations/check_mixture_report.py
    bash specs/mathematical-foundations/verify_decision_policy.sh
