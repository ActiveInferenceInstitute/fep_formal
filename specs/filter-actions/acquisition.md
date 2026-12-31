# When the option of a second reading changes the first move

Open the [sensing experiment](sensing.html) and select **Two chances**.
The bit is fixed and has probability $b=1/4$ of being one. Reports are
independent given the bit. Each is correct with probability $p=3/4$.
A wrong final guess costs one, a correct guess zero, and each reading
costs $c=1/20$.

Guessing zero now costs $1/4$ in expectation. Buying a single reading
and guessing optimally costs $3/10$. A positive report only brings the
belief to a tie. The reading becomes valuable if there is a second chance.

| First report | Probability | Updated probability of one | Best move with one reading left | Remaining cost |
| --- | --- | --- | --- | --- |
| Zero | $5/8$ | $1/10$ | Guess zero | $1/10$ |
| One | $3/8$ | $1/2$ | Read again and follow the report | $3/10$ |

The first purchase then costs $1/20+(5/8)(1/10)+(3/8)(3/10)=9/40$.
This saves $1/40$ over guessing now. The expected number of purchases
is $1+3/8=11/8$. If the agent **must** buy twice, it pays an extra
$(5/8)c$ for a reading that cannot reverse its guess after the initial
zero. At this price a compulsory pair costs $41/160$, worse than guessing.

For $0\le c\le 1/4$, the two-reading cost conditional on buying first
is $5/32+11c/8$. The choices in the table are optimal throughout this
interval and strict in its interior. Buying first beats stopping exactly
when $c<3/44$. At equality the explorer stops.

## What is being optimized?

[Acquisition.lean](Acquisition.lean) represents a contingent plan as a
guess or a purchase with one subplan per report. There is one eventual
guess. The [repeated-guess model](planning.md) uses a different clock and
loss. Neither purchase example uses an information bonus.

Let $x,y$ be the joint masses of the present history with states zero
and one. Initially they are $1-b,b$. The costs below include the mass
of the history. Put $S=\min(x,y)$ and $V_0=S$. For $n$ further readings
**after** the first purchase, define

$$
B_n(x,y)=c(x+y)+V_n(px,(1-p)y)+V_n((1-p)x,py),
\qquad V_{n+1}(x,y)=\min(S,B_n(x,y)).
$$

This counts the fee once at every visited purchase node. A zero-mass
branch contributes zero. The proofs use no division by branch probabilities.
The theorems `optimum` and `attained` show that each finite value is
exactly the minimum over all plans within the budget.

A fixed plan's loss is linear in the masses. Taking the minimum gives a
concave function of the prior. Theorems `symmetry`, `inward`, `horizon`
and `fee` show that the priors where reading strictly improves the outcome
form a symmetric interval, possibly empty. It expands or stays fixed
when more readings are allowed or the price falls. For $p\ge 1/2$ and
$c\ge 0$, the strict one-reading interval is

$$
1-p+c < b < p-c .
$$

[Hellinger.lean](Hellinger.lean) proves a stronger statement about the
empty region. Guessing immediately is optimal at **every** prior and
**every** finite horizon exactly when $c\ge |p-1/2|$. This includes a
sensor that is more often wrong than right. Its reports can be inverted.

## The limiting problem and two finite tests

Let $V_*=\inf_n V_n$ with $0\le p\le 1$ and $c\ge0$.
[AcquisitionLimit.lean](AcquisitionLimit.lean) proves convergence to
this infimum and the Bellman equation obtained by replacing both values
in the recurrence with $V_*$. For a positive fee this is the unique
nonnegative solution on nonnegative masses. No smoothness assumption
enters the uniqueness proof.

Write $a=2\sqrt{p(1-p)}$. Two independent bounds apply together,

$$
0\le V_n-V_*
\le \min\left(\frac{S}{1+2cn},\sqrt{xy}\,a^n\right).
$$

- **Fees.** The stronger inequality $2cn(V_n-V_*)\le V_*$ follows
  by induction comparing the Bellman backups. Each extra level can
  charge at most half the current mass in remaining classification
  error. A positive fee controls the mass that can reach large depths.
- **Report overlap.** At a leaf $S\le\sqrt{xy}$. The two child geometric
  means add to $a\sqrt{xy}$. The operation of taking the cheaper of
  stopping and reading cannot increase the difference between two
  ordered continuation costs. Iterating proves the exponential term.
  It decays for every $p\ne1/2$, even at zero price.

Let $B_*$ be the cost of buying now and using the limiting continuation.
The explorer uses the following sharper way to check the first move,

$$
\max\left(\frac{c(x+y)+2cnB_n}{1+2cn},
           B_n-\sqrt{xy}\,a^{n+1}\right)
\le B_* \le B_n.
$$

If $B_n<S$, every budget from $n+1$ onward strictly prefers buying.
If either lower bound reaches $S$, no larger budget improves on guessing.
Otherwise the test may be inconclusive. Every strict preference for
buying has a finite witness. Every strict preference for stopping has a
finite strict fee certificate for $c>0$, or a strict overlap certificate
for $p\ne 1/2$. Ties can persist. The interface compares integer
quantities on the slider grid and squares the overlap inequality only
after checking the sign.

## Can a single policy attain the limiting value?

[AdaptiveStop.lean](AdaptiveStop.lean) allows a deterministic policy to
use the entire report history. At each node the Bellman policy stops if
$S\le B_*$ and guesses the likelier bit, choosing one on an equal prior.
The proof accounts for all finite prefixes, even those of zero mass.

Let $A_n$ be the mass that buys at least $n$ readings, $R_n$ the number
of purchases averaged over the tree up to that depth and $C_n$ the cost
already incurred. Guesses made after exactly $n$ reports enter $C_{n+1}$.
For the Bellman policy,

$$
R_n=\sum_{j=1}^n A_j,\qquad
cnA_n\le cR_n\le V_*,\qquad
0\le V_*-C_n\le A_n/2.
$$

For $c>0$, the unresolved mass vanishes, all initial mass terminates
and costs converge to $V_*$. Under a normalized prior the expected
number of readings is at most $V_*/c\le S/c$. For **any** policy,
forcing a guess on unresolved branches gives $V_n\le C_n+A_n/2$.
Thus every terminating competitor with finite limiting cost pays at
least $V_*$. This last inequality also holds for a free sensor. The
termination and attainment argument needs the positive fee.

## An exact solution for every budget

Return to the opening parameters and write $q_n=V_n(3/4,1/4)$.
[PairedReadings.lean](PairedReadings.lean) proves that the posterior
$1/10$ always stops, the fair prior reads whenever allowed, and a
quarter prior strictly prefers reading with at least two chances.
The proof establishes the lower bounds $0.21$ at a quarter and $0.26$
at a half together with the stopping result at a tenth. This rules out
a cheaper excursion beyond the proposed stopping boundary. Reflection
gives the other side. Consequently

$$
q_0=q_1=1/4,\qquad
q_{n+2}=1/20+1/16+(3/8)(1/20+q_n).
$$

The exact solution is

$$
q_{2k}=q_{2k+1}=\frac{21}{100}+\frac1{25}\left(\frac38\right)^k.
$$

Each extra pair removes $62.5\%$ of the remaining gap. No finite budget
attains the infimum $21/100$. Despite this, a rule without a hard cap
can have finite mean duration. From either quarter prior, stop after
one report with probability $5/8$. Otherwise read a second time and
return to one of the two quarter priors. The probability of exceeding
$2k$ readings is $(3/8)^k$. The mean count solves
$N=1+(3/8)(1+N)$, giving $11/5$. The terminal error probability is
$1/10$, so the cost is $1/10+(11/5)(1/20)=21/100$.

## Independent checks

[The rational checker](check_decisions.py) computes state-conditional
risks for all 2, 6, 38 and 1,446 contingent plans at depths zero through
three. It compares the minima against a normalized Bayesian recursion
in 1,020 cases. It checks the paired solution over the first 102 budgets,
the renewal accounting above and the general truncation inequality.
[The explorer tests](test-sensing.mjs) check the integer implementation,
including the claims about longer budgets. See [replay](README.md#replay).
