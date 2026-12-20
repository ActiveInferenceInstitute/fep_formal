# What decision value survives a noisy report?

A decision maker can choose one of two actions now or wait for a report.
The state space and the report alphabet can be any finite sets. The prior
$p$ may assign zero mass to some states, the channel $K$ may be asymmetric,
and the real loss table $L$ may contain negative entries.

For each report $y$, write the difference in expected loss between actions
1 and 0, weighted by the probability of that report, as

$$
g_y = \sum_x p(x) K(y\mid x) \bigl[L(x,1)-L(x,0)\bigr].
$$

A positive margin favors action 0. A negative margin favors action 1.
An impossible report contributes zero, without any division by its
probability. Ties also contribute zero.

## Exact value and fee threshold

Let $P = \sum_y \max(0,g_y)$ and $N = \sum_y \max(0,-g_y)$.
A fixed choice of action 1 costs $P$ more than the report-dependent optimum.
A fixed choice of action 0 costs $N$ more. The better fixed choice therefore
leaves a saving of

$$
V = \min(P,N) =
\frac{\sum_y |g_y| - |\sum_y g_y|}{2}.
$$

A fee $c$ buys a strict improvement exactly when **both** $P>c$ and $N>c$.
A zero value means that one action is weakly optimal for every report.
Equivalently, strictly positive value requires two reports with opposite
strict rankings. This includes the [fair binary sensor](binary-observation.md)
as a special case.

## What a second channel removes

If a second channel $G$ only sees the report, write $GK$ for the composed
experiment. A report can contribute to several outputs. The exact loss of
decision value is

$$
V(K)-V(GK) = \sum_z \min\left(
  \sum_y G(z\mid y)\max(0,g_y),\;
  \sum_y G(z\mid y)\max(0,-g_y)
\right).
$$

Each output cancels the smaller of the two opposing margins routed to it.
Value is preserved exactly when **no output receives positive weight from
two reports that strictly prefer different actions**. A tied report can be
routed anywhere. This is a criterion for one loss table and prior. It does
not imply that the original report can be recovered or that mutual
information is preserved.

### An asymmetric example

Let $p(1)=1/3$. Predict the state under zero-one loss with
$K(1\mid 1)=3/4$ and $K(1\mid 0)=1/8$. The two margins are
$g_0=1/2$ and $g_1=-1/6$. The blind optimum costs $1/3$.
Now independently flip the reported bit with probability $q$.

| Flip probability | Margin at output 0 | Margin at output 1 | Remaining saving |
| --- | ---: | ---: | ---: |
| $0$ | $1/2$ | $-1/6$ | $1/6$ |
| $1/8$ | $5/12$ | $-1/12$ | $1/12$ |
| $1/4$ | $1/3$ | $0$ | $0$ |

At $q=1/4$, output 1 ties the two actions. The output distribution still
depends on the state, but always predicting 0 is optimal.

## Proof and replay

[JointRiskMargins.lean](JointRiskMargins.lean) uses the existing finite law,
kernel and Bayes reversal. Its public namespace is `FEP.JointRiskMargins`.

| Claim | Declaration |
| --- | --- |
| Minimum over randomized rules | `observedRisk_minimum` |
| Joint and conditional risk, including unused reports | `jointRisk_eq`, `jointRisk_null` |
| Cost of a constant choice across rows | `minimum_gap` |
| Regret and triangle formulas | `gap_eq`, `value_eq`, `twice_value_eq` |
| Common action, strict reversal and fee | `value_zero_iff`, `value_pos_iff`, `worth_price_iff` |
| Garbling loss, monotonicity and equality | `garbling_loss_eq`, `value_comp_le`, `garbling_preserves_iff` |
| Earlier fair binary value | `symmetric_value_eq` |

The [import checks](JointRiskMarginsChecks.lean) prove the numerical example,
the unused report case and the symmetric formula. They also print the axioms
of all 19 public theorems. The [independent checker](check_joint_risk_margins.py)
enumerates the eight deterministic rules on three reports and the four
rules on two outputs. Integer arithmetic checks 6,561 experiments and
26,244 garblings, including ties and unused states or reports.

Run from the repository root with the pinned Mathlib cache available.

```bash
uv run python -IB specs/mathematical-foundations/check_joint_risk_margins.py
mkdir -p output/margins
cd lean
lake build FepSketches.decision_risk
D=../specs/mathematical-foundations
lake env lean -DwarningAsError=true -R "$D" \
  -o ../output/margins/BinaryObservation.olean "$D/BinaryObservation.lean"
lake env sh -c '
  export LEAN_PATH="$PWD/../output/margins:$LEAN_PATH"
  D=../specs/mathematical-foundations
  lean -DwarningAsError=true -R "$D" \
    -o ../output/margins/JointRiskMargins.olean "$D/JointRiskMargins.lean" &&
  lean -DwarningAsError=true "$D/JointRiskMarginsChecks.lean"
'
```
