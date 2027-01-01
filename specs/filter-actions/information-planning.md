# Planning when information gain changes with the belief

[InformationPlanning.lean](InformationPlanning.lean) instantiates the
[planning comparison](planning.md) with the catalog's
`expectedFreeEnergy`. Each planner stores a finite set of indices. An
index specifies a law on hidden states and the next index for each action
and observation. The planners may use different indices and update maps.
They share the action transitions, observation channel and preferences.
The planner recomputes the outcome law and information gain at each
index, then optimizes again after each observation.

## A cancellation in a two-step problem

Consider a hidden bit that flips at each step. Its new value is observed
exactly. There is one action. Preferences on the two outcomes are
$(3/4,1/4)$. At a fair starting belief the current outcome is fair too.
The [one-step tangent](../robust-policy-margins/InformationMargins.lean)
and the continuation each vary by $\log 3$ across the two possibilities.

| Current observation | Tangent at its source state | Next step cost | Sum |
| --- | --- | --- | --- |
| 0 | $\log(2/3)$ | $\log 4$ | $\log(8/3)$ |
| 1 | $\log 2$ | $\log(4/3)$ | $\log(8/3)$ |

The next step has no ambiguity because the bit will flip again. The
larger immediate cost coincides with the smaller continuation. Charging
two separate range penalties misses their exact cancellation. Only a
quadratic information penalty remains at the root. This illustrates the
local identity. The deterministic second-step predictions lack the
positive reference marginals required to apply the interval test again.

## From the local identity to the first action

Let $p,q$ be the two current state laws, $K$ the action's transition
followed by its sensor, and $v(y)$ the reference planner's optimal
remaining cost after observing $y$. Write $t_p$ for the catalog tangent.
Pull the continuation back to the current hidden state and add it to
the tangent before taking any range,

$$
f(s)=t_p(s)+\sum_y K(s,y)v(y).
$$

The theorem `drift_identity` identifies the change in the stage score and
the effect of reweighting the reference continuation,

$$
D=\mathbb E_q f-\mathbb E_p f+\mathrm{KL}(qK\,\Vert\,pK).
$$

This identity needs positive preferences and positive reference outcome
probabilities. Changed outcomes may have zero mass. For a TV radius $r$
and $\operatorname{osc}(u)=\max u-\min u$, `local_bounds` proves

$$
{-\operatorname{osc}(f)r}\le D\le
\operatorname{osc}(f)r+
\sum_y\frac{(\operatorname{osc}(K(\cdot,y))r)^2}{(pK)_y}.
$$

The predictive KL contributes only to the upper bound. The remaining
change in continuation values enters through the recursive
[lower and upper backups](planning.md). The bounds use the changed
observation probabilities and index updates. They do not require a
solution of the changed optimization problem.

At every matched pair of indices with decisions remaining, `Tracks`
requires the stated distance and support conditions. Every child with
positive probability for the second planner must also be matched.
Under those conditions `comparison` supplies the planning intervals.
If the reference winner's upper endpoint lies strictly below every
rival's lower endpoint, `same_action` gives the same first choice.
Otherwise `regret` bounds the cost of forcing an action now and allowing
optimal replanning later. Future actions need not agree.

## Checking Bayesian updates

A finite index set alone gives no guarantee of exact Bayesian updates.
The condition `BayesAt` checks the posterior times its evidence against
the predicted joint mass for every positive-probability observation.
The theorem `bayes_child` converts this check to the normalized filter.

With a transition contraction bound $d$, observed likelihood cap $M$
and positive reference evidence $Z$, `propagate` carries a TV radius $r$
to $\min(1,dMr/Z)$ at a child reached by the second planner. The theorem
`of_bayes` closes a table of radii that covers each such update.

The theorem `geometric_on` handles a finite history tree without
assuming global Bayesian closure. Match the starting pair and all
children reached under each action with positive probability in the
second planner. Check Bayesian updates on both sides and positive
reference outcome probabilities at each matched pair with decisions
remaining. Leaf updates need no checks. If preferences are positive
and $dM/Z\le\alpha$ on those branches, the comparison can use
$\min(1,\alpha^k r_0)$ after $k$ observations. The theorem `initial`
checks the root radius. A factor above one allows amplification.

The simpler `geometric` corollary assumes **globally Bayesian finite
charts** for both planners, positive reference marginals everywhere
and a uniform growth bound. A general hidden Markov model can generate
infinitely many distinct posterior beliefs. A finite state alphabet
alone does not justify this global assumption.

## Independent policy enumeration

Run [check_information.py](check_information.py) with
`.venv/bin/python -IB specs/filter-actions/check_information.py` from the
repository root. It computes Bayesian updates with rational arithmetic.
It evaluates the stage score directly as expected negative log preference
minus mutual information from the joint state and report law. Logarithms
and interval comparisons use floating point with absolute tolerance
$10^{-11}$. The script enumerates all 2, 8 and 128 deterministic policy
trees for horizons one, two and three, respectively.

The two actions give next-state probabilities of one equal to
$(1/10,4/5)$ and $(4/5,1/4)$ from states zero and one. The report-one
probabilities are $(1/5,7/8)$ and the preferred outcome law is
$(9/16,7/16)$. With reference probability $1/16$ and changed probability
$65/1024$ of state one, the intervals certify action zero for one step
and action one for three steps. Forcing zero first in the longer problem
costs about $0.0109284$ extra, below the computed bound of $0.0125925$.

The grid exercises 1,536 distinct belief-pair and horizon combinations.
The intervals certify 66, 12 and 6 first actions at the three horizons.
Enumeration finds 748 reversals across the two beliefs. Many cases are
inconclusive under the sufficient interval test. The script also checks
the local cancellation example on 101 beliefs, including both point masses.
