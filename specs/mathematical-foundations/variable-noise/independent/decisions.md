# From joint preferences to the first ranking reversal

[Channel and extrema](README.md) · [Lean model](../README.md) · [Interactive comparison](../coordinates.html)

A bounded change of joint preference can reverse a comparison between
separate and joint reports. The answer depends on whether the preference
must preserve two fair margins. The following result extends the
[finite channel calculation](Channel.v) to the entire four-cell
optimization for this binary model.

## Which tables are feasible?

Let $B\ge 1$ bound each ratio of preferred mass to forecast mass, and
let $l=1/B$. The forecast is uniform, so the four ratios $a,b,c,d$
are four times their preferred masses. Each ratio lies in $[l,B]$ and
they sum to four. A fixed-margin table also has both row sums and both
column sums equal to two. The free family has no marginal restriction.
The theorem `preference_law` in [Decision.v](Decision.v) checks positivity,
normalization and the translation of the margins to probabilities.

## How the optimizer changes at three

The following witnesses attain the minimum product $P=abcd$.
The entries are in row order. Both free witnesses agree at $B=3$.

| Constraint | Witness | Minimum product |
| --- | --- | --- |
| Free, $1\le B\le3$ | $(B,4-B-2l,l,l)$ | $1-2(1-l)^2$ |
| Free, $B\ge3$ | $(4-3l,l,l,l)$ | $l^3(4-3l)$ |
| Fixed, all $B$ | $(l,2-l,2-l,l)$ | $(1-(1-l)^2)^2$ |

[Minimum.v](Minimum.v) subtracts $l$ from each entry. Call the resulting
nonnegative remainders $z_i$, their sum $S=4-4l$ and their upper bound
$M=B-l$. The product expansion gives

$$
abcd \ge l^3(l+S)+l^2\sum_{i<j}z_i z_j.
$$

Dropping the pair term gives the second free lower bound. Keeping it and
using $\sum_{i<j}z_i z_j\ge M(S-M)$ gives the first one. To see why this
inequality holds, suppose an initial segment has sum $s$ and pair sum $p$.
Adding a remainder $w$ adds $sw$ to $p$. If $s\ge M$, that increment
is at least $Mw$. Otherwise $(M-s)(M-w)\ge0$ and $p\ge0$ suffice.

For the fixed family, $(a-l)(b-l)\ge0$ and $a+b=2$ give
$ab\ge l(2-l)$. Apply the same argument to the other row. The witness
also satisfies the column restrictions. At $B=1$ the only table consists
of four ones. At $B=3$ the free minimum is $1/9$. The checks `unit_box`
and `branch_three` retain both edge cases.

## Why the minimum decides the sign

[Cost.v](Cost.v) uses unit weights and natural logarithms. The one-step
cost of a report is its conditional entropy given the hidden bit plus
the relative entropy of its predictive law to its preferred law. Each
marginal report has cost $\ln 2$ when its preferred law is fair. The
joint conditional entropy is $2\ln 2-s(e)$ and joint relative entropy
is $-\ln(abcd)/4$. Thus separate costs minus joint cost gives

$$
\Delta(e,a,b,c,d)=s(e)+\tfrac14\ln(abcd).
$$

Every preferred cell is positive. The sign of this expression equals
the sign of $abcd-\exp(-4s(e))$. Conditional report cells can vanish
at $e=0,1$. Their zero weights cancel the logarithmic terms.

## When can the ranking change?

[Decision.v](Decision.v) uses $r=1-1/B$ and a boolean indicating whether
both margins must be fair. The minimum product decreases strictly in
$r$. The [constructed radii](Radii.v) equate that minimum to
$\exp(-4s(e))$. Let $T$ be the resulting bound for the chosen family.

| Theorem | Meaning |
| --- | --- |
| `tie_exact` | A tie is attainable exactly when $B\ge T$. The table attaining the minimum at $T$ remains feasible as the box expands. |
| `reversal_exact` | A negative gap is attainable exactly when $B>T$. |
| `preserves_exact` | Every feasible table has a positive gap exactly when $B<T$. |
| `separating_interval` | With free and fixed thresholds $U,V$, a free reversal is possible while all fixed gaps are positive exactly when $U<B<V$. |

The [three coordinate extrema](README.md#where-the-coordinate-matters)
now concern these same optimized thresholds. The proof quantifies over
admissible preferences and asserts no frequency of reversals in a
population. It does not presume a preference distribution, cover arbitrary
energy functionals, or check generated numerical software. Only the Lean
development additionally proves attainability of every intermediate gap.
