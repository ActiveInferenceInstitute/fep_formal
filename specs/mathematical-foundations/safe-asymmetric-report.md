# Safe decisions with asymmetric mismatch costs

A baseline predicts a binary state from a binary report. A false positive costs
$c_{01}=L(0,1)>0$, a false negative costs $c_{10}=L(1,0)>0$, and a correct
prediction costs zero. The equal-cost case $c_{01}=c_{10}=1$ is
[safe binary decisions](safe-report.md).

With unequal costs the worst replacement still concentrates on one report and
one state, but the baseline action at that report sets the charge. Maximizing
over randomized challengers becomes a one-dimensional concave problem with
breakpoints at $c_{01}$ and $c_{10}$. Its exact value is the maximum of zero
and two explicit candidate values. Equal costs recover the SafeReport formula
scaled by the common cost.

## What is fixed?

The state and action are binary. A finite, nonempty report space has a known
nominal joint law $\mu$ on state and report. Choose a deterministic baseline
$b(y)$ and a possibly randomized challenger $q$ before seeing the replacement
law. The replacement law is $(1-t)\mu+t\xi$ for $0\le t\le 1$ and an arbitrary
joint probability law $\xi$ on state and report. The quantity maximized is the
smallest **expected loss reduction** relative to the fixed baseline.

At report $y$, let $r_y=q_y(!b(y))$ be the challenger's departure probability
and let

$$
g_y=\sum_x \mu(x,y)\bigl(L(x,b(y))-L(x,!b(y))\bigr)
$$

be the signed nominal saving per unit departure. Equivalently, with
$b(y)=0$, $g_y=c_{10}\mu(1,y)-c_{01}\mu(0,y)$; with $b(y)=1$ the two terms
reverse. The nominal saving is $\sum_y r_y g_y$.

The charge coefficient at report $y$ depends on the baseline action:

$$
k_y=\begin{cases}c_{01},&b(y)=0,\\ c_{10},&b(y)=1.\end{cases}
$$

This is the cost of the baseline's own correct state. It is not the larger of
$c_{01}$ and $c_{10}$ in general.

## Exact worst replacement

On state $x$ and report $y$ the per-unit departure contrast is at least
$-k_y$, and equality holds at $x=b(y)$. Concentrating the replacement law at
$(b(y),y)$ for a report maximizing $k_y r_y$ therefore attains the lower
bound. For every fixed challenger $q$ the worst saving is exactly

$$
W(q;t)=(1-t)\sum_y r_y g_y-t\max_y k_y r_y .
$$

Thus the adversarial report is chosen by the **weighted** departure
$k_y r_y$, and the adversarial state is the state where the baseline is
correct. For equal costs the weighted departure is $r_y$ and the formula
recovers [SafeReport.lean](SafeReport.lean).

## Maximin over randomized challengers

Split the positive nominal edges by the baseline action:

$$
P_0=\sum_{y:\,b(y)=0}\max(g_y,0),\qquad
P_1=\sum_{y:\,b(y)=1}\max(g_y,0).
$$

For a target weighted peak $m\ge 0$, replacing $r_y$ by
$\min(1,m/k_y)$ on strictly profitable reports and zero elsewhere gives the
piecewise-linear profile

$$
F(m)=(1-t)\Bigl(P_0\min\bigl(1,\tfrac{m}{c_{01}}\bigr)
\quad +P_1\min\bigl(1,\tfrac{m}{c_{10}}\bigr)\Bigr)-tm .
$$

This function is concave in $m$. Its only breakpoints are $0,c_{01},c_{10}$.
For $m$ above both costs, $-tm$ is nonincreasing because $t\ge0$. Hence its
maximum over $m\ge0$ is

$$
\max(0,C_0,C_1),
$$

where

$$
C_0=(1-t)\Bigl(P_0+\min\bigl(1,\tfrac{c_{01}}{c_{10}}\bigr)P_1\Bigr)-tc_{01},
$$

$$
C_1=(1-t)\Bigl(P_1+\min\bigl(1,\tfrac{c_{10}}{c_{01}}\bigr)P_0\Bigr)-tc_{10}.
$$

This value is attained by one of three rules:

- the baseline itself, guaranteeing $0$;
- the structured mixed rule at $m=c_{01}$ with departure
  $r_y=\min(1,c_{01}/k_y)$ on profitable reports;
- the structured mixed rule at $m=c_{10}$ with departure
  $r_y=\min(1,c_{10}/k_y)$ on profitable reports.

The upper bound follows by taking a report of largest $k_y r_y$ for an
arbitrary randomized challenger and bounding its nominal saving with the same
profile. Equality holds by the three attaining rules.

## Deterministic rules and boundaries

A deterministic challenger flips any subset of reports. For a nonempty flipped
set $S$ its worst saving is
$(1-t)\sum_{y\in S}g_y-t\max_{y\in S}k_y$; the empty set gives $0$.
Flipping every strictly profitable row gives
$(1-t)(P_0+P_1)-t\max_{y:\,g_y>0}k_y$. If both baseline classes have a
profitable row, that peak charge is $\max(c_{01},c_{10})$. When the costs
differ, a structured mixed rule can be strictly better than every
deterministic subset, because it can scale the higher-cost class to the
cheaper breakpoint instead of paying the full peak charge. The grid check
finds such strict mixed gains in 68 of its 3,500 baseline games.

- At $t=0$, $C_0$ and $C_1$ reduce to the two endpoint interpolations, and
  their maximum is $P_0+P_1$, the nominal value of flipping every profitable
  row.
- At $t=1$, both candidates are negative, so the maximin value is $0$ and only
  the baseline guarantees nonnegative saving.
- For $0<t<1$, unequal costs change both the attack weights $k_y r_y$ and the
  break-even threshold. In the grid check the sign of the maximin value
  differs from the equal-cost sign for the same source, baseline and budget in
  398 of the 2,800 unequal-cost games. The threshold does not estimate a shift
  or supply a confidence level.

## Equal-cost recovery

When $c_{01}=c_{10}=c>0$, $k_y=c$ and $g_y=c\,g^{\mathrm{sym}}_y$ where
$g^{\mathrm{sym}}$ is the symmetric edge. Thus
$W(q;t)=c\bigl((1-t)\sum_y r_y g^{\mathrm{sym}}_y-t\max_y r_y\bigr)$ and
$C_0=C_1=c\bigl((1-t)U-t\bigr)$ with $U=\sum_y\max(g^{\mathrm{sym}}_y,0)$.
The maximin value becomes $c\max(0,(1-t)U-t)$. Setting $c=1$ is exactly the
SafeReport result.

## Scope

The theorem assumes a finite nonempty report space, a binary state and action,
a deterministic baseline, a known nominal joint law, and an arbitrary
replacement joint law with one common budget $t$. It allows real-valued
nominal arrays in the algebraic identities; the probability interpretation
assumes nonnegative weights summing to one. It does not cover report-specific
contamination budgets, fixed report marginals, unknown source laws, costs that
depend on the report, or estimation of $t$. The reduction to two cost classes
depends on there being only two actions.

## Verification

[SafeAsymmetricReport.lean](SafeAsymmetricReport.lean) proves the exact
worst-saving formula, the finite scan over reports, the one-dimensional
profile bound, the attaining structured rules and the closed-form maximin, and
recovers the symmetric theorem. The module ends with axiom reports for its
public theorem declarations; all use only `propext`, `Classical.choice` and
`Quot.sound`.

| Claim | Lean declarations |
| --- | --- |
| Asymmetric loss, edge and nominal saving | `aloss`, `aedge`, `aedge_eq`, `asaving_eq` |
| Cost-class charge and exact lower bound | `acost`, `arate`, `contrast_ge`, `lower` |
| Worst replacement and finite scan | `attack`, `peak_arate`, `aprotects_iff`, `worst` |
| Positive class gains and profile bound | `profit`, `profit_add`, `nominal_le`, `scalar_le` |
| Structured mixed rules and maximin | `probKernel`, `mKernel`, `protects_mKernel`, `protects_cand0`, `protects_cand1`, `maximin` |
| Equal-cost recovery | `aloss_equal`, `aedge_equal`, `arate_equal`, `asaving_equal`, `worst_equal`, `profit_equal`, `avalue_equal` |

The [grid checker](check_safe_asymmetric_report.py) independently computes
direct integer risks. It uses all 35 source tables on two reports and two
states with total count four, all four deterministic baselines, the cost pairs
$(1,1),(1,2),(2,1),(1,4),(4,1)$, five quarter-step budgets, 25 challengers
with quarter-step action probabilities at each report, and all 10 replacement
count tables of total two. Across 3,500 games there are 87,500 rule scans and
875,000 direct target comparisons. Every direct minimum equals the exact
worst formula; every discrete maximin equals the closed form; the structured
rules attain it. Of the 3,500 games, 930 have strictly positive maximin value,
264 have both candidates zero, 68 have a strict mixed gain over all discrete
deterministic rules, and 398 unequal-cost games change sign relative to the
equal-cost comparison. These counts describe the grid only.

From the repository root with pinned dependencies prepared, run

~~~bash
uv sync --locked --extra dev
uv run python -IB specs/mathematical-foundations/check_safe_asymmetric_report.py
~~~

For the warning-free Lean build with the pinned Mathlib cache, run from the
`lean` directory with the temporary module directory on `LEAN_PATH`:

~~~bash
mkdir -p /tmp/safe-asym-oleans
export LEAN_PATH="/tmp/safe-asym-oleans:$(lake env printenv LEAN_PATH)"
for module in BinaryObservation JointRiskMargins FiniteActions SelectiveReport SwitchReport DriftReport SafeReport; do
  lean -DwarningAsError=true -R ../specs/mathematical-foundations -o \
    "/tmp/safe-asym-oleans/$module.olean" \
    "../specs/mathematical-foundations/$module.lean"
done
lean -DwarningAsError=true -R ../specs/mathematical-foundations -o \
  /tmp/safe-asym-oleans/SafeAsymmetricReport.olean \
  ../specs/mathematical-foundations/SafeAsymmetricReport.lean
~~~
