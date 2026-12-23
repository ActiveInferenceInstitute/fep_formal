# When can a new decision safely replace a baseline?

Two reports each occur half the time. At either report the state is true
with probability three quarters. A baseline always predicts false. Changing
either prediction reduces the total error probability by one quarter.

Now replace a quarter of the joint law by an arbitrary distribution. Either
switch by itself can increase error by $1/16$. Switching both guarantees
a reduction of at least $1/8$. The reason is simple. Both switches collect
their nominal savings, but the adversary spends its budget only once.
[The worked example](SafeReportChecks.lean) also checks the exact boundary
where any common degree of switching breaks even.

## What is fixed?

The state is binary. A finite, nonempty report space has a known nominal
joint law $\mu$. Actions predict the state and pay one for a mistake.
Choose a deterministic baseline $b$ and a possibly randomized challenger
$q$ before seeing the replacement law. Both use the same report.
The quantity to maximize is the smallest **expected error reduction**
relative to the fixed baseline over laws $(1-t)\mu + t\xi$, with
$0\le t\le1$ and arbitrary joint probability law $\xi$.

[Worst regret](drift-report.md) allows an opponent to optimize its decision
after seeing the changed law. Here the comparison rule stays fixed.
A rule that never harms a poor baseline may still be far from optimal.

## The exact charge

At report $y$ write $r_y$ for the probability that the challenger departs
from $b(y)$ and $g_y$ for the nominal joint mass on which $b(y)$ is wrong
minus the joint mass on which it is correct. There is no conditional
probability at a null report. Its $g_y$ is zero.

The nominal saving is $\sum_y r_y g_y$. On an individual state and report
the saving equals either $r_y$ or $-r_y$. Concentrating the replacement
law at a report of largest departure and a state where the baseline is
correct attains the lower bound. Thus the worst saving is

$$
(1-t)\sum_y r_y g_y - t\max_y r_y .
$$

In particular every deterministic change, even one limited to a nominally
impossible report, incurs the same subtraction $t$. Keeping the baseline
incurs no charge.

## Choosing the challenger

Set $G=\sum_y\max(g_y,0)$ and $m=\max_y r_y$. The nominal saving cannot
exceed $mG$. Hence the worst saving is at most $m((1-t)G-t)$.
Keeping the baseline achieves zero. Reversing all strictly profitable
rows achieves $(1-t)G-t$ whenever there is a profitable row.
Together these choices attain the maximum over **all** randomized policies,

$$
\max(0,(1-t)G-t).
$$

- Below $t=G/(1+G)$ the profitable switches give a strict improvement.
- At equality, if there is any profitable row, applying the same switching
  probability to every profitable row and zero elsewhere guarantees zero.
- Above the threshold only a rule that always follows the baseline can
  guarantee nonnegative saving. Scaling a profitable mask toward the
  baseline reduces the magnitude of its risk but cannot repair the sign.

A common replacement budget on the entire joint law is essential. Separate
budgets by report or an uncertain nominal estimate would require different
arguments; [fixed-report-marginal contamination](safe-marginal-report.md)
gives the exact result when the contaminant preserves the report marginal,
and [asymmetric mismatch costs](safe-asymmetric-report.md) generalizes the
worst replacement and maximin when false positives and false negatives have
different costs. Their [combined extension](safe-asymmetric-marginal-report.md)
covers asymmetric costs under report-marginal contamination. The threshold
does not estimate a shift or supply a confidence level.

## Verification

[SafeReport.lean](SafeReport.lean) proves the fixed-rule result in
`protects_iff`, `worst` and `hard_iff`. The optimality argument uses
`ceiling`, `scaled_upper`, `strict_hold`, `temper_iff` and `maximin`.
As in the parent module, the linear identities accept real arrays for
the nominal weights. The probability interpretation assumes nonnegative
weights summing to one.

The [finite report lab](report-lab.html) lets you vary the replacement budget
and report edges to compare the revised policy's worst saving with the
maximin guarantee.

From the repository root with pinned dependencies prepared, run

~~~bash
bash specs/mathematical-foundations/verify_decision_policy.sh
uv run python -IB specs/mathematical-foundations/check_safe_report.py
~~~

The [integer replay](check_safe_report.py) directly scores both rules
on three reports, using the 126 joint tables of four observations,
eight baselines, five quarter-step budgets, 27 challengers on half steps
and 21 contaminating laws of two observations. All 2,857,680 comparisons
enter fixed-rule minima. Of the 5,040 baseline games, 1,152 permit a
strict gain and 432 are on the surplus boundary. In 96 games every
single switch has strictly negative worst saving but switching together
gives a strict gain. These counts describe the grid only.

If the source law itself is uncertain, [source error and replacement](radius-report.md)
gives a sharp two-budget guarantee and a test for attainable final laws.
