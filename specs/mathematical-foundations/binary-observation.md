# What is one binary observation worth?

A hidden bit is equally likely to be true or false. A sensor reports the
correct bit with the same probability $a$ in each state, where
$1/2 \le a \le 1$. After seeing the report, the decision maker chooses
one of two actions. The alternative is to choose before observing.
Both decisions minimize expected loss. All four entries of the loss
table may be arbitrary real numbers.

Write the extra cost of action 1 over action 0 as $b+d$ in state 1 and
$b-d$ in state 0. Every pair of differences has this form. The reduction
in optimal expected loss is

$$
V = \frac{\max\{0,(2a-1)|d|-|b|\}}{2}.
$$

An informative report can have zero decision value. A strictly positive
saving requires the two posterior action rankings to disagree strictly.
If one ranking is a tie, a single action is still optimal for both reports.

## A signed loss table

| State | Loss of action 0 | Loss of action 1 | Difference |
| --- | ---: | ---: | ---: |
| 0 | -4 | -3 | 1 |
| 1 | 10 | 7 | -3 |

Here $b=-1$, $d=-2$ and action 1 has prior risk $2$, against $3$ for
action 0. At accuracy $3/4$ the two posterior differences are $0$ and
$-2$. A report cannot lower the expected loss. At accuracy $7/8$ the
differences are $1/2$ and $-5/2$. Following the report gives risk
$7/4$, a saving of $1/4$. Paying exactly $1/4$ leaves the two options tied.

## Derivation

The [Lean proof](BinaryObservation.lean) uses the
[finite kernel and posterior](../../src/fep_formal/formal/finite_probability.lean)
and the [fair Boolean law](../../src/fep_formal/formal/decision_risk.lean).
Each report has mass $1/2$. Bayes' rule therefore puts posterior mass
$a$ on the reported state and $1-a$ on its opposite. Both reports have
positive mass even at perfect accuracy.

For action risks $x,y$, the better risk is $(x+y-|x-y|)/2$.
Averaging each fixed action's posterior risk recovers its prior risk,
so the $x+y$ terms cancel in the comparison. The prior gap is $b$ and
the two posterior gaps are $b+t$ and $b-t$ with $t=(2a-1)d$. Thus

$$
V = \frac{|b+t|+|b-t|-2|b|}{4}.
$$

The identity $|b+t|+|b-t|=2\max\{|b|,|t|\}$ gives the stated formula.
For a fixed fee $c\ge 0$, buying the report strictly improves the
decision exactly when $|b|+2c < (2a-1)|d|$. This fee is paid once
regardless of the outcome. The [information pricing model](selector-budget/information/README.md)
instead charges for mutual information and varies the channel.

## Proof map

Import `BinaryObservation` and open `FEP.BinaryObservation`. The first
argument of a loss table denotes the state and the second denotes the
action. Lean's `true` denotes 1.

| Declaration | Statement |
| --- | --- |
| `report_mass`, `belief_mass` | Predictive probabilities and the normalized posterior |
| `gaps_exist`, `prior_gap`, `posterior_gaps` | Parameterization and the three risk differences |
| `choose_attains`, `best_le_mixture` | A deterministic minimizer beats or ties any randomized action |
| `ruleRisk_eq`, `observedRisk_minimum` | The joint expected loss has the claimed minimum over all report-to-action kernels |
| `value_eq`, `worth_price_iff` | Gross saving and strict fixed-fee cutoff |
| `value_pos_iff`, `value_zero_iff`, `value_fair` | Strict improvement, zero improvement and the chance endpoint |
| `value_le`, `value_peak` | If $\lvert d\rvert\le 1$, the bound $(2a-1)/2$ holds and is attained for $b=0$, $\lvert d\rvert=1$ |

These results concern the one-step expected loss of a fixed sensor with
a fair prior. They make no claim about unequal priors, repeated sampling
or the best channel design. The proof operates directly on real risks,
including negative losses. The extended-real risk API has a separate
nonnegativity convention.

## Replay

Use the pinned Lean workspace with the prepared Mathlib cache. From
the repository root, run the following commands.

```sh
(
  set -e
  cd lean
  lake build FepSketches.decision_risk
  mkdir -p ../output/binary
  lake env lean -DwarningAsError=true -R ../specs/mathematical-foundations \
    -o ../output/binary/BinaryObservation.olean \
    ../specs/mathematical-foundations/BinaryObservation.lean
  lake env sh -c '
    export LEAN_PATH="$PWD/../output/binary:$LEAN_PATH"
    lean -DwarningAsError=true ../specs/mathematical-foundations/BinaryObservationChecks.lean
  '
)
python3 -IB specs/mathematical-foundations/check_binary_observation.py
```

The [imported checks](BinaryObservationChecks.lean) exercise the signed
table, a general fee, chance accuracy and zero-one loss. The axiom queries
cover all 16 public theorems. Expect only `propext`, `Classical.choice`
and `Quot.sound`. The [independent arithmetic check](check_binary_observation.py)
enumerates all four deterministic report rules for 625 tables over
the integers from $-2$ to $2$ and five accuracies from $1/2$ to $1$ in
steps of $1/8$. It checks the value and fixed-fee comparison in exact
rational arithmetic. The general randomized-rule result comes from Lean.

These research modules leave the catalog and its verification status unchanged.
