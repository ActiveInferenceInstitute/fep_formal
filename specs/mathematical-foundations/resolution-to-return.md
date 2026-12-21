# Choosing an observation resolution for a discounted loss target

How small should a planner's observation cells be to certify at most 5%
change in normalized running loss? The answer depends on both the planning
model and the sensor used during execution. Even an exact planner can
receive reconstructed reports that differ from the physical observations.

For example, take a discount of $0.9$, precision $0.5$, unit log-Lipschitz
constants for the planning densities and execution charge at most $0.002$.
The design rule below gives maximum cell diameter about $0.005000805$.
A diameter of $0.005$ certifies the target. At $0.0051$ the bound exceeds
5%, so a tighter analysis would be needed.

[ResolutionToReturn.lean](ResolutionToReturn.lean) proves the design rule,
its exact range of applicability and how the guarantee changes at long
horizons. The inversion is **exact for the closed-form bound**. For the
actual loss it gives a sufficient condition.

## Design rule

Use the [continuous planning score](observation-limit.md) and its
volume-corrected histogram approximation. Suppose the log preference
density is $L$-Lipschitz and each log likelihood density is $B$-Lipschitz,
uniformly over all planning histories. For cells of diameter at most $d$
and Gibbs precision $\gamma$, put

$$
s=|\gamma|(L+2B),\qquad x=sd.
$$

The separate execution charge bound $c\ge0$ controls the expected total
variation between the fine and coarse state posteriors. For a fixed design
calculation hold $c$ constant as the planning resolution varies. Under the
assumptions below, `mesh_to_return` gives

$$
(1-\beta)\,\lvert J_\beta(P)-J_\beta(Q)\rvert
\le F(\beta,c,x)
=\min\left(\beta,\frac{\beta(e^x-1+2c)}{e^x-1+2(1-\beta)}\right).
$$

Here $0\le\beta<1$. The two returns sum the same $[0,1]$ running loss
at every step, weighted by $\beta^n$. Time zero is before the first
new action, so the normalized discrepancy never exceeds $\beta$.

For a target $0\le\tau<\beta$, the denominator is positive and the cap
cannot by itself meet the target. Clearing the denominator gives the
equivalence in `budget_iff`,

$$
F\le\tau \quad\Longleftrightarrow\quad
\beta c + \frac{(\beta-\tau)(e^x-1)}{2}\le\tau(1-\beta).
$$

1. Check $c\le c_{\max}=\tau(1-\beta)/\beta$. If this fails then
   even $x=0$ misses the target under this bound (`feasible_iff`).
2. If feasible, compute the remaining allowance
   $H=\tau(1-\beta)-\beta c$ and the log-scale limit
   $x_{\max}=\log(1+2H/(\beta-\tau))$.
3. For $s>0$, choose $d\le x_{\max}/s$. For $s=0$, every diameter
   meets the scalar condition once step 1 succeeds. The planning model
   must still satisfy its density and partition hypotheses.

Theorems `inverse_iff`, `mesh_iff` and `zero_slope_iff` give both
directions. At $x_{\max}$ the certificate equals $\tau$ (`at_budget`).
At $c=c_{\max}$ only $x=0$ works (`boundary_iff`). A positive-volume
finite partition of diameter zero may be unavailable. `mesh_target`
takes a supplied partition and proves the loss bound. It does not
construct the partition. If $\tau\ge\beta$ the target is automatic,
including at $\beta=0$. In the opening example $H=0.0032$,
$s=1.5$ and $x_{\max}=\log(2141/2125)$.

**A missed target can still hold.** With exact planning, $\beta=0.9$
and $c=0.05$, the closed form gives $0.45$. The
[per-step clipped bound](discounted-control.md) uses
$E_n=\min(1,n/20)$. Its normalized sum is
$0.45(1-0.9^{20})\approx0.39529$, enough for a target of $0.4$.
This example shows the importance of stating which bound is inverted.

## How the two models connect

**Planning.** At each history use the same finite-state predictive model
and action prior for both selectors. The underlying preference and
likelihood densities are strictly positive, integrable and normalized
relative to one reference measure. Use a finite measurable partition
with positive finite cell volumes. The model may depend on the whole
reported history. The score is the one-step preference cost less mutual
information. Each selector weights action $a$ by its prior mass times
$\exp(-\gamma\,\mathrm{score}(a))$, then normalizes. Positive precision
favors lower scores. The histogram score adds the predicted mean log
cell volume to the raw finite expected free energy.

Let $u,v$ bound the within-cell oscillations of log preference and
log likelihood respectively. This covers discontinuous densities if
these bounds hold. Set $x=|\gamma|(u+2v)$. The Lipschitz specialization
uses $u=Ld$ and $v=Bd$. On positive-prior actions the
[log-odds error](ObservationLimit.lean) is at most $2x$.
Exponentiating yields $P(a)Q(b)\le e^{2x}Q(a)P(b)$ for the exact and
histogram laws. Actions with zero prior have zero mass in both laws.
Applying the [mixture inequality](PolicyStability.lean) to the indicator
of positive excess proves `overlap_from_cells`,

$$
o=\sum_a m_a\ge \rho=\frac{2}{1+e^x},\qquad
m_a=\min(P(a),Q(a)).
$$

**Execution.** Both controllers start with the same history and state
law. Their policies see only their own action and report histories.
At each step the common physical dynamics use transition $T_a$ and
fine sensor $K_a$. The first controller receives the fine report.
The replacement observes a garbling $G_a$ and uses the
[Bayesian decoder](adaptive-recovery.md) based on its nominal fine
filter. Its true conditional state can differ from that filter.
Execution states and observation alphabets are finite. They can differ
from the model used to plan actions.

For nominal belief $p$ let $c_a(p)$ be the expected posterior TV after
predicting with $pT_a$ and observing through $K_a,G_a$.
`resolution_to_return` assumes $c_a(p)\le c$ for all actions and nominal
beliefs. The stronger `regional_bound` allows a different partition and
finite cell type at every history. It requires the oscillation bounds and

$$
\sum_a m_a c_a(p)\le o c
$$

only on a region containing the start and closed under actions with
positive common mass and fine reports of positive nominal probability.
These are exactly the hypotheses needed to insert $\rho,c$ into the
[discounted comparison](discounted-control.md). Substitution gives
`certificate_eq` and the formula for $F$. The loss can depend on time,
state and the entire reported history. It need not equal the score used
to select actions.

## Sensitivity and the long-horizon limit

For $\beta>0$ and $c<1-\beta$ the certificate increases strictly with
$x$ (`order_iff`). For $c\ge1-\beta$ it is constant at $\beta$
(`saturated`). The **smallest global Lipschitz constant** on $x\ge0$ is

$$
R=\max\left(0,\frac{\beta(1-\beta-c)}{2(1-\beta)^2}\right).
$$

In the increasing regime differentiate the rational expression. Writing
$a=1-\beta$ and $z=e^x\ge1$, the derivative is
$2\beta(a-c)z/(z-1+2a)^2$. The identity

$$
(z-1+2a)^2-4a^2z=(z-1)^2+4a(1-a)(z-1)\ge0
$$

bounds it by its value at zero. The mean value theorem gives
`certificate_lipschitz`. The right derivative at zero proves necessity
in `optimal_rate_iff`. In particular, `linear_bound` gives
$F\le \min(\beta,\beta c/(1-\beta))+Rx$. Sensitivity per unit diameter
is at most $Rs$ for the stated design. This makes no sharpness claim
for the losses of a particular controller.

Set $A=(c+x/2)/(1-\beta)$. The linear bound and $e^x-1\ge x$ yield

$$
\frac{\beta A}{1+A}\le F\le\beta A.
$$

For the lower inequality, when $F<\beta$ plug $\tau=F$ into
`budget_iff` and use $(\beta-F)(c+x/2)\le F(1-\beta)$.
The case $F=\beta$ is immediate. Consequently for $\beta_n\to1$,
`two_sided` and `vanishing_iff` prove that $F_n\to0$ exactly when
$A_n\to0$. Both nonnegative errors must vanish faster than $1-\beta_n$.
For example, with fixed $\kappa,\eta\ge0$ choose
$x=\log(1+2\kappa(1-\beta))$ and $c=\eta(1-\beta)$.
Then `critical_scaling` gives the exact value

$$
F=\beta\min\left(1,\frac{\kappa+\eta}{1+\kappa}\right).
$$

Even though $x,c$ both tend to zero, $\kappa=1,\eta=0$ gives a limiting
certificate of $1/2$. Conversely, `mesh_limit` proves convergence of
the actual normalized loss difference whenever $A_n\to0$, even if the
discounts have no limit. Across the sequence the precision, finite
histogram alphabet, partition and execution garbling may change. The
theorem holds the planning model by history, physical transitions, fine
sensor, initial data and running losses fixed. No nesting is needed.

## Independent calculations

The [checker](check_resolution_to_return.py) uses only the Python standard
library. Its rational grid chooses $e^x$ directly for 252 parameter points
and checks 1,170 inverse comparisons. The numerical grid checks 400 mesh
designs, including 240 feasible boundaries with positive slope, and 252
points for the two-sided and floating-point formulas. It uses 80-digit
decimal arithmetic for logarithms and exponentials. For numerical work,
check feasibility before calling `log1p` on $2H/(\beta-\tau)$.
For large $x$ put $t=\tanh(x/2)$ and evaluate the uncapped expression as
$\beta(t+(1-t)c)/((1-\beta)+\beta t)$ to avoid overflow.

The integrated example uses piecewise constant densities on four
intervals of lengths $1,2,3,5$. The checker integrates the scores
directly, regroups into two, three or four cells depending on history,
and recomputes the volume correction and Gibbs probabilities. One
action has zero prior. The physical state resets to a fair bit, observed
perfectly. After action zero a report is erased with probability $r$,
then reconstructed by a fair draw. Its charge is $r/2$.

After each action the loss is one if all actions so far were zero and
the current report matches the physical bit. The initial loss is zero.
Let $p_*$ be the probability of action zero initially and $\bar p$ its
average over the two possible previous reports. Each fresh report is
fair conditional on the actions so far. Hence the probability of all
zero actions after $n\ge1$ steps is $p_*\bar p^{n-1}$. The normalized
return is $(1-\beta)\beta p_*(1-r/2)/(1-\beta\bar p)$, using $r=0$
for the original controller. The checker enumerates physical paths to
depth four and sums this geometric law independently. These example
calculations are numerical and analytical.

Across 120 comparisons the matched-action charge improves the bound
45 times. For $\gamma=0$, $r=0.01$ and $\beta=0.9$, both planners
use the same prior. The actual discrepancy is $9/23000$. The regional
bound is $0.0315$ and the uniform bound is $0.045$. The remaining
error comes entirely from execution.

The [axiom inventory](ResolutionToReturnChecks.lean) covers 26 public
theorems. From the repository root run

```bash
bash specs/mathematical-foundations/verify_decision_policy.sh
python3 -IB specs/mathematical-foundations/check_resolution_to_return.py
```
