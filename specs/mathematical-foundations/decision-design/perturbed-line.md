# One moving posterior, two different optimal budgets

The [five collinear beliefs](examples/line.json) require four binary
tests. Move one row by any positive amount in the range below and
three tests suffice. Which margin is possible at each budget? We can
solve this for a continuum of perturbations, including the
[retained example](examples/near-line.json) at $t=10^{-12}$.

Take $0\le t\le 1/24$. Rows are indexed from zero. Set

$$
P_i=(i/8,1/4,(6-i)/8)\quad (i=0,2,3,4),\qquad
P_1=(1/8,1/4+t,5/8-t).
$$

For a budget $k$, maximize the smallest absolute conditional gap
over all tests and all five rows, requiring strict separation of every
pair. The [unit box](README.md) for the comparison vectors allows
precisely the differences of two costs between zero and one.

| Budget | Optimal gap |
| --- | --- |
| At most two tests | Infeasible |
| Three tests, $t=0$ | Infeasible |
| Three tests, $t>0$ | $b(t)=t/(3-5t)$ |
| Four or more tests | $\min\{L(t),R(t)\}$ |

The two functions in the last line are

$$
L(t)=\frac{1/8+t}{11/8-t},\qquad R(t)=\frac{1/8-t}{9/8-t}.
$$

The unlimited optimum rises until $t=(5-2\sqrt{6})/8$ and then falls.
Indeed $L$ increases, $R$ decreases, and their equality reduces to
$64t^2-80t+1=0$ with just one root in the interval. The limiting pair
changes from rows 0 and 1 to rows 1 and 2. At the crossing all three
pairs $(0,1),(1,2),(0,2)$ constrain the optimum. The crossing is
irrational, so rational fixtures approach it without attaining the tie.

## Four tests attain the upper bound for any budget of at least four

A sign word gives the rankings of a test on rows 0 through 4.
The following comparisons implement the four successive prefix cuts.
Their signed gaps follow by substitution.

| Word | Comparison vector | Minimum signed gap |
| --- | --- | ---: |
| `+----` | $(-1,-1,(5/8+t)/(11/8-t))$ | $L(t)$ |
| `++---` | $(-1,-1,(7/8+t)/(9/8-t))$ | $R(t)$ |
| `+++--` | $(-1,-1/2,1)$ | $1/8$ |
| `++++-` | $(-1,1/2,1)$ | $1/8$ |

Every vector is in the unit box, and $L,R\le1/8$ throughout the
interval. To bound any competing menu, orient each pair separator to
make its earlier row positive. For rows 0 and 1 use the unnormalized
dual weights $(5/8-t,3/4)$, and for rows 1 and 2 use $(1/2,5/8-t)$.
The signed sums of these rows are respectively

$$
(-3/32,-1/32-t,0),\qquad
(-3/32+t/4,-1/32+3t/4,0).
$$

The components are nonpositive for the stated range. Divide each
$\ell_1$ norm by its weight sum to obtain $L$ and $R$. By
[weak duality](../decision-certificates.md), a test splitting the pair
cannot beat this bound. Every covering menu must split both pairs.

Any positive-margin separator of rows 0 and 2 must put row 1 on one
side or the other. It therefore splits at least one of the preceding
pairs, so its margin is at most $\max(L,R)$. Either of the first two
prefixes separates 0 and 2, attaining this maximum with the better
choice. At $L=R$ all three pairs are equally limiting. Every remaining
pair can be split with gap $1/8$ by one of the last two prefixes.

## Why three tests have such a small margin

The chain $P_0,P_2,P_3,P_4$ has three consecutive gaps. Each test is
affine along this line and can cross strictly in at most one gap. With
three covering tests each gap therefore gets exactly one. At $t=0$
the full chain has four gaps, which requires a fourth test.

For $t>0$, use the second and fourth tests above and add the test

$$
a=\frac{1}{3-5t}(1-11t,\,-(3-5t),\,1+5t).
$$

Its scores are $b(t)(5,-1,1,-1,-3)$, giving word `+-+--`. The five
resulting three-bit codes are distinct. The vector is boxed and
$b(t)\le1/67<1/13\le R(t)$, so this realizes the asserted margin.

To exclude a larger margin, it suffices to consider strict words,
oriented positive at row 0. Among the three tests exactly one splits
rows 0 and 2. If row 1 agreed with both of those rows in the other
two tests, its remaining bit would match one of them. Hence a test
crossing between 2 and 3 or between 3 and 4 must be negative at row 1.
It has one of the following two words.

| Word | Dual weights for rows 0 through 4, before normalization | Weight sum |
| --- | --- | ---: |
| `+-+--` | $(0,3/4,3/2-3t,3/4-2t,0)$ | $3-5t$ |
| `+-++-` | $(0,3/4,0,9/4-4t,3/2-3t)$ | $9/2-7t$ |

In both cases the signed weighted sum is $(0,-t,0)$. After
normalization the bounds are $t/(3-5t)$ and $t/(9/2-7t)$.
The latter is smaller. This proves the three-test upper bound.

## Stability and evidence

At zero displacement the feasible count jumps, while the three-test
gap tends to zero. Represent an infeasible budget by zero for this
continuity statement. The general
[Lean stability theorem](../DecisionFrontier.lean) bounds each change
of optimal gap by $2t$, the largest row displacement in $\ell_1$.
The certificate file uses `null` for infeasible margins to preserve the
distinction between infeasibility and a numerical gap.

The proof above is analytical. Lean proves the complete budget curves
at $t=0$ and $t=10^{-12}$. The [regression tests](test_frontier.py)
check the formulas independently against certified exact optimization
at 70 positive rational values, including $10^{-400}$, $1/80$ and
$1/79$ on opposite sides of the switch, and the endpoint $1/24$.
