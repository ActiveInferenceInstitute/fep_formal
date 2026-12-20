# What does a change of action buy?

A fair hidden bit determines the correct action. Two reports are fair
bits individually, whatever the state. Their parity reveals the state
exactly. An observer with either bit alone makes errors half the time.
With both, the parity rule avoids every error. Switching to the opposite
of parity instead raises error from one half to one.

This example distinguishes two quantities. A specific change of policy
has a **signed saving** and can cause harm. The **value of information**
optimizes the decision with and without the extra report, so the observer
can always keep the old decision. Neither quantity includes a report fee.
For a purchase decision see [selective purchase](selective-report.md).

For randomized policies and worst regret under changes in the joint law,
see [randomized rules under drift](drift-report.md).

## Fixed policies

Use a finite state $x$, report $r$, loss $L$ and joint mass $p(x,r)$.
Let $a$ and $b$ be deterministic policies. Their signed saving is

$$
G_p(a,b)=R_p(a)-R_p(b)
=\sum_{x,r}p(x,r)[L(x,a(r))-L(x,b(r))].
$$

Only reports where the action changes contribute. Ties in loss can make
a switch harmless. Other switches can help on some states and hurt on
others. Counting how often a policy changes its answer cannot determine
the sign of its gain.

Let $q$ be another joint law. Replace $p$ in the sum by $q-p$ to obtain
the change in saving exactly. If every action contrast for this pair
has magnitude at most $M$, the triangle inequality gives

$$
|G_q(a,b)-G_p(a,b)|\le M D(a,b),\qquad
D(a,b)=\sum_{x,r:\,a(r)\ne b(r)} |q(x,r)-p(x,r)|.
$$

The distance is unhalved. It counts mass changes only where these two
policies disagree. If $a$ minimizes source risk and $b$ minimizes target
risk, $G_p(a,b)\le0$. The target regret of reusing $a$ is therefore at
most $M D(a,b)$.

## Reoptimizing the value of information

Now $r=(y,z)$ is a pair. Let $a_p$ be optimal with $y$ only and $b_p$
optimal with both reports. We view the first policy as one that ignores
$z$. Use the [finite-action risks](FiniteActions.lean) of a prior and a
joint channel. All costs include event mass, so a null report needs no
conditional law. Any minimizing actions can be chosen at ties.

The incremental value $V_p$ equals $G_p(a_p,b_p)$. It is the sum of
the old policy's joint regrets at the refined reports. Each term is
nonnegative, with strict improvement exactly when the old action is
strictly suboptimal somewhere. This holds for any nonempty finite
action set.

The policies can both change under the new law. Write
$\Delta G(a,b)=G_q(a,b)-G_p(a,b)$. Compare **crossed pairs** of rules.

$$
{-M}D(a_q,b_p)\le\Delta G(a_q,b_p)
\le V_q-V_p\le\Delta G(a_p,b_q)\le MD(a_p,b_q).
$$

For the upper bound use the original coarse rule in the new domain.
It cannot cost less than the new coarse optimum. Use the new refined
rule in the old domain. It cannot cost less than the old refined
optimum. Subtracting gives the upper comparison. Interchanging domains
gives the lower one. The mass bound assumes a common loss function
whose action contrasts have magnitude at most $M$.

The opening example attains the upper bound. Start with two independent
noise bits, independent also of the state, then change to the parity
channel. Use constant false as the original coarse rule and parity as
the new refined rule. The laws change on all cells, but only odd-parity
reports enter the upper distance. Their absolute mass changes sum to
one half. With zero-one loss, $M=1$ and the incremental value rises
from zero to one half.

The bounds require joint laws or bounds on their discrepancies. They
do not infer a target law from a source sample. Marginal report quality
alone misses the complementarity in this example.

## Reproduce the results

[SwitchReport.lean](SwitchReport.lean) imports the finite-action and
selective-purchase modules. [SwitchReportChecks.lean](SwitchReportChecks.lean)
proves the parity example, the sharp constant and the harmful rule.

| Claim | Lean declarations |
| --- | --- |
| Signed changes and localized transfer | `gain_eq`, `shift`, `localized`, `transfer` |
| Optimal action and cost of reuse | `exists_bayes`, `risk_lower`, `bayes_risk`, `bayes_gain`, `gain_positive_iff`, `reuse` |
| Two reports and two domains | `lift_risk`, `refinement`, `increment_nonneg`, `sandwich`, `value_transfer` |
| Parity example | `marginals`, `complementary`, `increment_eq`, `optimal`, `sharp`, `harmful` |

The [integer checker](check_switch_report.py) enumerates eight cell
counts for a binary state and two bits. The second domain exchanges the
state and the second bit. Both domains have the same total, so the
checker multiplies all risks and distances by that total. It excludes
the all-zero table. It checks every coarse and refined policy pair and
uses the first minimizer in enumeration order for the optimized tests.

| Loss rows | Cell counts | Paired tables | Policy pairs checked | Positive source values | Sharp nonzero transfers |
| --- | --- | ---: | ---: | ---: | ---: |
| Zero-one | 0, 1, 2 | 6,560 | 419,840 | 2,592 | 656 |
| (0, 7, 2) and (4, 0, 1) | 0, 1 | 255 | 185,895 | 156 | 0 |

A sharp transfer means the optimized value change equals one of the
two outer bounds and is nonzero. These are counts on finite grids,
including ties and repeated probability laws.

From the repository root with the pinned Mathlib cache available, run

    uv run python -IB specs/mathematical-foundations/check_switch_report.py
    bash specs/mathematical-foundations/verify_decision_policy.sh
