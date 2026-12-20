# Optimal error calibration for a hidden bit

The [fixed-test result](fixed-posterior-tests.md) gives the smallest
number of binary tests that can detect every loss of information.
How much reconstruction error might be hidden by a *small* loss in
each test? With a suitable normalization, the same number of tests
achieves the best possible uniform guarantee, even if we compare with
the best binary test chosen **after** the garbling is known.

## Statement

Fix the prior and finite sensor. Merge equal posteriors for bookkeeping.
Let $p_0<\cdots<p_n$ be the occupied probabilities of state one, with
arbitrary positive report masses. Let $Z$ be any finite stochastic
post-processing of the fine report $Y$. Write

$$
C=\mathbb E|p_Y-\mathbb E[p_Y\mid Z]|.
$$

This is exactly the [local reconstruction charge](adaptive-recovery.md)
for a bit. For an action pair with both losses in $[0,1]$, measure the
increase in Bayes risk under the garbling. Denote its supremum over
all such pairs by $T_*$.

For each neighboring $u=p_i$, $v=p_{i+1}$ put
$W_i=\max(u+v,2-u-v)$. Use the comparison with expected loss difference

$$
d_i(x)=(2x-u-v)/W_i.
$$

One action costs $(0,(2-u-v)/W_i)$ and the other
$((u+v)/W_i,0)$ in states zero and one respectively. Their ordering
switches at the midpoint. If $T_i$ is the risk increase, then

$$
C\le 2\sum_i W_iT_i
  \le K\max_i T_i\le K T_*,
\qquad K=2\sum_i W_i.
$$

**Sharpness.** If $n\ge1$, the smallest nonnegative universal coefficient
on the maximum midpoint loss and on $T_*$ is the same $K$ for this
sensor. Take the supremum over finite output alphabets and all
garblings, keeping every fine probability and mass fixed. For one
occupied belief the charge is zero and no comparison is needed.

## Upper bound

For a pair of beliefs $x<y$, every adjacent interval $[u,v]$ between
them contributes at least $v-u$ to the weighted separation margin.
Indeed, $d_i(x)\le -(v-u)/W_i$ and $d_i(y)\ge(v-u)/W_i$.
The intervals telescope to $y-x$, the total variation distance
between the two Bernoulli posteriors. Apply the
[conditional margin bound](fixed-posterior-tests.md#converting-a-small-test-loss-into-a-risk-guarantee)
to the law of fine beliefs given each coarse output, and average.
The resulting regret uses the same fixed loss at every output.
Duplicated fine labels can be grouped after conditioning on $Z$.

## A single construction against all possible tests

Choose a common $R\ge1$. For each adjacent interval put $D=v-u$ and

$$
(A,B)=
\begin{cases}
(v,u) & u+v\ge1,\\
(1-v,1-u) & u+v<1.
\end{cases}
$$

In both cases $A+B=W_i$. Make two private columns of joint mass
for this edge, with zero entries in all other rows.

| Fine belief | Column 1 | Column 2 |
| --- | --- | --- |
| $u$ | $A/D$ | $RB/D$ |
| $v$ | $RA/D$ | $B/D$ |

Multiply all these columns by one sufficiently small positive
$\epsilon$. Give each fine row its remaining mass in an output
used by that row alone. Divide by row masses to obtain a channel.
For repeated labels use this same conditional channel on every copy.
Ignore empty columns. The two mixed columns contribute a total of

$$
\epsilon\frac{2R}{1+R}W_i
$$

to $C$, by taking the distance of each belief from its column mean.

Every normalized binary loss has an affine difference
$d(x)=(1-x)a+xb$ with $|a|,|b|\le1$. It can cross strictly within
at most one adjacent interval. Every other mixed column has zero
regret, including at endpoint ties. On the crossed interval, adopting
the majority report's action bounds the cost by

$$
\frac{\epsilon}{D}(A|d(u)|+B|d(v)|)
=\frac{\epsilon}{D}|A d(u)-B d(v)|\le\epsilon.
$$

The last absolute value is $D|a|$ in the first case and $D|b|$
in the second. Each normalized midpoint comparison actually incurs
$\epsilon$, since its two gaps are equal in magnitude and $R\ge1$.
Consequently $T_*=\max_i T_i=\epsilon$ and $C/T_*=KR/(1+R)$.
Letting $R$ grow proves optimality. Absolute losses can tend to zero
through this construction. Sharpness concerns their ratio.

## Evidence and limits

[SharpCalibration.lean](SharpCalibration.lean) proves the telescoping
cover, conditional and averaged inequalities, the simultaneous bound on
all affine comparisons, exact two-column deviation, and allocation
below any prescribed positive row masses. For each $0\le L<K$,
`sharp_lower` gives a single scale and set of columns violating the
putative coefficient for every admissible test. The translation from
joint masses to a channel, equal-label grouping and direct midpoint
attainment above are analytical. The
[axiom reports](SharpCalibrationChecks.lean) cover the Lean lemmas.

The [independent checker](check_sharp.py) computes Bayes risks directly.
The best normalized threshold is attained among fine and coarse beliefs,
zero, one and one half. Between these breakpoints the risk difference is
a ratio of affine functions with positive denominator, hence monotone
or constant. The checker tests 4,032 grid experiments and 208 constructed
near-extremizers. On 3,299 grid cases the maximum midpoint loss was
strictly below the best binary loss. Optimal uniform calibration does
not imply pointwise optimal detection.

For the five quarter-grid beliefs, $K=12$. With fine masses proportional
to $1,2,3,4,5$, at $R=1000$ the checker obtains
$T_*=1/120090$ and $C=400/4007003$, achieving $1000/1001$ of the bound.
No assertion extends this optimum to fixed-size output alphabets, more
than two hidden states or unbounded losses.

```bash
bash specs/mathematical-foundations/verify_decision_policy.sh
uv run python -IB specs/mathematical-foundations/check_sharp.py
```
