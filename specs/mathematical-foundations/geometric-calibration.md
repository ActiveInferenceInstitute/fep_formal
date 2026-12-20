# Sharp calibration beyond a binary hidden state

With four occupied beliefs, four pure states have optimal coefficient 3.
A square of noisy beliefs on the **same four states** has coefficient 4
even when every state has positive probability at every report.
Geometry affects the cost of detecting a small loss of information.

## Question and normalization

Fix a sensor and prior. Number its distinct occupied posterior vectors
$b_i$ by $i=1,\ldots,m$, with $m\ge2$. Their masses $p_i$ are positive.
For a finite reporting channel, let $q_z$ be the output law and
$r_{zi}$ the conditional distribution of the belief index given output
$z$. Define the average posterior variation

$$
C=\sum_z q_z\sum_i r_{zi}\,\mathrm{TV}\left(b_i,\sum_j r_{zj} b_j\right).
$$

Take the difference $a$ of the two action losses in $[0,1]$.
Every vector with $\|a\|_\infty\le1$ is possible by taking its
positive and negative parts. Let $d_i=b_i\cdot a$. The increase of
Bayes risk for that comparison is

$$
T(a)=\sum_z q_z\min\left\{\sum_i r_{zi}d_i^+,
                             \sum_i r_{zi}d_i^-\right\}.
$$

Write $T_* = \sup_a T(a)$. The optimal coefficient is the smallest
$K\ge0$ such that $C\le K T_*$ for **every** finite reporting
channel. One can also ask for a fixed menu attaining that guarantee.
Only the original beliefs and masses are fixed. Output size may vary.
See [sharp calibration for a bit](sharp-calibration.md) for the
one-dimensional answer.

## Universal lower bound

[GeometricCalibration.lean](GeometricCalibration.lean) gives a
simultaneous obstruction for every smaller coefficient than

$$
K_m=\frac{m(m-1)}{\lfloor m^2/4\rfloor}.
$$

**Construction.** Fix $R\ge1$. For every ordered pair of distinct
beliefs put $s=1/\mathrm{TV}(b_i,b_j)$. Introduce two private output
columns on those rows with masses $(s,Rs)$ and $(Rs,s)$. Using ordered
pairs repeats the construction twice, simplifying the count. Multiply
all columns by the same small $e>0$ and put each remaining row mass
into a private pure column. Dividing each row by $p_i$ gives a channel.
This works even at arbitrarily small positive masses. Duplicate labels
with the same belief can use identical conditional rows.

Each pair contributes $4eR/(1+R)$ to $C$. A comparison pays nothing
unless the two gaps have strictly opposite signs. In that case adopting
the majority decision on each column costs at most

$$
es|d_i-d_j|\le 2es\,\mathrm{TV}(b_i,b_j)=2e.
$$

The sign cut has at most $2\lfloor m^2/4\rfloor$ ordered crossing
pairs. Ties can be put on either side. Thus $C/T_*\ge K_m R/(1+R)$
when $T_*>0$. The proof in Lean avoids division by $T_*$ and gives a
single witness against all normalized tests for each smaller candidate.
The theorem `universal_lower` checks the budget, use of every row and
the strict comparison. The conversion of joint columns to a kernel and
the handling of duplicate labels above are analytical.

## Exact for pure states

Let $b_i$ put all its mass on state $i$. Take a balanced cut with
$\lfloor m/2\rfloor$ states on one side. Permute it in every way,
using scores $+1$ and $-1$ across each cut. Multiplicities count only
in the averaging proof. One comparison per distinct unoriented cut
suffices. By symmetry, the fraction of permutations separating each
distinct pair is $2/K_m$. Every separation has margin one, so weighting
the uniform menu by $K_m/2$ covers the pairwise distances. The
[conditional dispersion inequality](AuditBudget.lean) and averaging
over $z$ give $C\le K_m T_*$. The lower bound is therefore exact.

Theorems `symmetric_count`, `balance`, `balanced_cover` and
`simplex_upper` prove these steps. The maximum-risk objective differs
from the [minimum-cardinality design problem](decision-certificates.md).
For four pure states, three balanced cuts suffice for optimal
calibration. Two bits of a state code already suffice for detection.

## A family with optimal coefficient four

[SquareCalibration.lean](SquareCalibration.lean) uses states consisting
of an axis and a sign. For the four sign pairs $u,v\in\{-1,1\}$
and $0<r\le1$ take

$$
b_{uv}=\tfrac14(1+ru,1-ru,1+rv,1-rv).
$$

The two coordinate comparisons have scores $ru/2$ and $rv/2$.
Adding their separation margins gives the TV distance of each pair
exactly. The same dispersion inequality yields $C\le 4T_*$.
For the reverse direction use only the two diagonals, each with two
columns of masses $(1,R)$ and $(R,1)$ before common scaling. The
variation is $8rR/(1+R)$. For any unit-box vector put
$U=a_1-a_2$, $V=a_3-a_4$. The sum of the two absolute diagonal
differences bounds the risk increase and equals

$$
\tfrac r2 (|U+V|+|U-V|)=r\max(|U|,|V|)\le 2r.
$$

After common scaling the ratio can approach 4, regardless of positive
report masses. Theorems `upper` and `lower` are valid for every such
$r$. At $r=0$ all four beliefs coincide. The problem then has one
distinct posterior and zero charge. This square differs from the
three-state certificate fixture, whose objective is conditional margin.

## Independent checks

The [rational checker](check_geometric_calibration.py) reconstructs
the coarse beliefs from joint columns and computes both Bayes risks
from the action costs. To optimize over all binary tests it cuts the
unit box by the coarse zero-gap hyperplanes. On each cell the coarse
optimal cost is linear in signed action differences after cancellation
of the common action cost. Subtracting the fine optimum gives a convex
piecewise-linear function. A maximum occurs at a cell vertex.
The search intersects independent boundary planes with box faces.
Central symmetry permits fixing the first saturated coordinate to one.
A vertex without a saturated coordinate can only be zero, which gives
the minimum possible regret.

The checker covers 720 channels, 60 lower constructions and 141 exact
optimizations. It includes pure-state alphabets of sizes two to eight
and three radii down to $10^{-9}$. It enumerates the continuous test
optimum on selected small cases. It does not claim a solver for the
optimal uniform coefficient of every posterior configuration.

```bash
bash specs/mathematical-foundations/verify_decision_policy.sh
python3 -IB specs/mathematical-foundations/check_geometric_calibration.py
```
