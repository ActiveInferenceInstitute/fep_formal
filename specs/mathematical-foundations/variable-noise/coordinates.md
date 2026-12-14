# One decision interval measured in three ways

[Compare the curves](coordinates.html) · [All 655 brackets](coordinates.csv) · [Channel theorem](Coordinate.lean) · [Model](README.md)

A bound on the upper preference ratio, a floor on the smallest ratio and
a multiplicative adjustment describe the same feasible preferences.
They give **different answers to which channel has the widest interval**.

Keep the [one-step parity experiment](README.md) with independent fair
hidden bit and first report, independent flip probability $0\le e\le1$,
fair separate preferences and a positive normalized pair preference.
Each predictive KL cost and conditional report entropy has unit weight.
Compare the sum of separate costs minus the joint cost, in nats. Each
ratio of a joint preference to the uniform law lies between $1/B$ and $B$
for $B\ge1$.

Let $U$ be the first bound permitting a tie when margins are free and $V$
the first tie when both margins stay fair. For $U<B<V$, some free
preference gives a negative gap and every fixed-margin preference gives
a positive one. Neither endpoint has this property. At $B=U$ the free
family first allows a tie. At $B=V$ the fixed family also allows a tie.
No probability law over choices of preference or bound is assumed.

## Where each measurement is largest

| Measurement | Maximizing flips | Value at the switch $U=3$ | Minimum at a fair flip |
| --- | --- | --- | --- |
| Minimum-ratio interval $1/U-1/V$ | $t$ and $1-t$ | $\sqrt{2/3}-2/3$ | 0 |
| Upper-bound span $V-U$ | 0 and 1 | $\sqrt{6}$ | 0 |
| Multiplicative change $V/U$ | 0 and 1 | $1+\sqrt{2/3}$ | 1 |

Here $t\approx0.03265135$ is the smaller solution of
$s(e)=\ln(9)/4$. The [peak argument](width.md) proves there are exactly
two such flips. At both, the fixed tie is $V=3+\sqrt{6}$.
At $e=0$ the report pair determines the hidden bit. At $e=1$ the
second report always flips, which is reversible and preserves the same
information. Both endpoints maximize the upper span and relative change.
At $e=1/2$ the flip is independent fair noise. Then $U=V=1$ and the
separating interval is empty.

## Why the upper span and the ratio grow together

Write $x=1-1/U$ and $y=1-1/V$. Thus $0\le x\le y<1$ and
$V/U=(1-x)/(1-y)$. As a fair flip becomes less random both radii
increase strictly. The [product comparison](RatioCore.lean) proves the
strict order of their associated ratios, including comparisons crossing
the switch.

1. For $x\le2/3$, the identity $1-2x^2=(1-y^2)^2$ gives
   $x^2=y^2(1-y^2/2)$. For positive $y$, the ratio $x/y$ decreases.
   The proof cross-multiplies to cover $y=0$ as well. The difference
   $y-x$ grows, and so does $1+(y-x)/(1-y)$.
2. For $x\ge2/3$, the equality $(1-x)^3(1+3x)=(1-y^2)^2$ gives
   $(V/U)^2=(1+y)^2/((1-x)(1+3x))$. The numerator grows and the
   positive denominator decreases.
3. The two branches agree at $x=2/3$, $y=\sqrt{2/3}$. Splitting a
   comparison there proves the ordering over the whole domain.
   Since $V-U=(V/U-1)U$, the upper span grows strictly too.

[Coordinate](Coordinate.lean) connects both identities to the actual
thresholds. The declarations `strict` and `reflected` establish the
half-interval order and symmetry. The statements `deterministic_maxima`,
`fair_minima` and `at_switch` cover the endpoints and branch change.

## Reproduce the comparison

Follow the [replay instructions](README.md#reproducing-the-calculations).
From this directory, `python3 -B compare.py` checks that both upstream
tables match their numerical recomputations before deriving the comparison.
Add `--write` to refresh [the table](coordinates.csv) and the data in
[the reader](coordinates.html). The numerical checks need only Python
3.11 or newer. Use the reader locally in a browser with JavaScript.

For each bracket $a\le U\le b\le c\le V\le d$ the lower endpoints
are $1/b-1/c$, $c-b$ and $c/b$. The upper endpoints are $1/a-1/d$,
$d-a$ and $d/a$. The table includes 129 rational flip probabilities
and the two analytic positions labeled `t` and `1−t`. Those labels refer
to the exact peaks. Only their placement on the horizontal axis uses
midpoints of the [probability brackets](peak.json). The plotted lines
interpolate samples. The proofs cover all real flip probabilities.

The optional [algebra replay](check_algebra.py) also runs
[ten real-polynomial queries](Coordinate.smt2). Eight negations are
unsatisfiable and two examples are satisfiable. They check branch
inequalities, the junction and a box containing the deterministic and
peak radii. They do not construct the channel or prove the order of its
information signal. The [Coq derivation](independent/README.md)
checks that order, constructs both radii and proves the three extremum
statements. The [four-cell optimization](independent/decisions.md) proves
that the radii identify the first ties under each marginal constraint.
