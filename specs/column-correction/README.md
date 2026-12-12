# How much must a probability column change?

A column of numbers has the wrong total. How small can the largest absolute
change to one entry be if the result must be a probability distribution?

The [Lean proof](ColumnCorrection.lean) gives a unique closest probability
column and a test for any proposed tolerance. The calculation treats the
displayed numbers as exact. It makes no inference about the intended
probabilities or the rounding rule used to display them.

## A test that needs two sums

Let $S$ be a nonempty finite set of adjustable cells and take $p_i\ge 0$
there. Every cell outside $S$ starts at zero and stays zero. Let
$\varepsilon\ge 0$ be a proposed uniform tolerance. A nonnegative unit-sum
column $q$ with $|q_i-p_i|\le\varepsilon$ exists **if and only if**

$$
\sum_{i\in S} \max(0,p_i-\varepsilon) \le 1
\quad\text{and}\quad
1 \le \sum_{i\in S}(p_i+\varepsilon).
$$

Each cell must lie in its own interval. The two sums add up the lower and
upper endpoints. The theorem `feasible_iff` proves that bracketing one is
sufficient. No upper cap at one is needed on individual cells because any
nonnegative unit-sum column already respects it. The intervals here are
closed. A rounding rule that excludes a tie would require a separate endpoint
check.

## The unique closest column

Write $n=|S|$, $m=\sum_{i\in S}p_i$ and $\delta=(1-m)/n$. Summing the signed
changes gives $1-m$, so every admissible tolerance satisfies

$$
|1-m| \le \sum_{i\in S}|q_i-p_i| \le n\varepsilon.
$$

**Equal shift.** If every $p_i+\delta$ is nonnegative, the unique minimizer
sets $q_i=p_i+\delta$ on $S$. Its radius is $|\delta|$. At that radius all
changes must equal their common signed average. This always works for a mass
deficit.

**Excess mass.** If equal subtraction would create negative entries, a subset
can force a larger radius. For any nonempty $T\subseteq S$, the corrected
cells in $T$ carry at most unit mass. For $m\ge 1$ the sharp answer is

$$
r=\max_{\varnothing\ne T\subseteq S}
\frac{\sum_{i\in T}p_i-1}{|T|},
\qquad q_i=\max(0,p_i-r).
$$

For a maximizing subset, subtracting $r$ from each of its entries leaves total
one before clipping. Clipping can only increase that total. Applying the same
bound to all cells with $p_i>r$ forces that total to be at most one. Every
competitor at radius $r$ lies coordinatewise above this clipped column. Equal
totals then force equality throughout.

## How zeros affect the answer

| Displayed values | Allowed changes | Smallest radius | Unique corrected values |
| --- | --- | --- | --- |
| $(49/100,49/100,0)$ | First two cells | $1/100$ | $(1/2,1/2,0)$ |
| $(49/100,49/100,0)$ | All three cells | $1/150$ | $(149/300,149/300,1/150)$ |
| $(4/5,3/5,1/20)$ | All three cells | $1/5$ | $(3/5,2/5,0)$ |

Allowing the zero cell to change in the second row reduces the required radius
by a third. In the last row the whole-column bound is $3/20$, but subtracting
it gives a negative last cell. The first two cells alone force $r\ge 1/5$.

## What Lean checks

All declarations are in `ColumnCorrection`. The coefficient type is any
linearly ordered field, including the rationals and the reals. Local
statements on a finite set constrain only its members. Global statements use a
finite index type and `LawOn`, which requires nonnegativity, total one and
zeros outside the allowed set. An allowed cell may itself become zero.

| Theorems | Scope |
| --- | --- |
| `mass_bound`, `radius_bound`, `shifted_sum` | The mass inequality and the unit-sum construction work even for signed input. Division uses a nonempty set. |
| `unique_at_bound`, `attainable_iff` | Equality forces a common signed change. Feasibility at the bound is exactly nonnegativity after that change. |
| `supported_bound`, `supported_minimax` | Global bound and unique optimizer when the equal shift is feasible and prescribed input zeros are retained. |
| `excess_bound`, `clipped_attainment`, `clipped_unique` | Subset bounds, attainment for a nonnegative column with mass at least one, and uniqueness on the adjustable cells. |
| `minimax`, `feasible_iff` | Global existence and uniqueness for nonnegative input with prescribed zeros, and the local two-sum criterion. |

The examples illustrate the general results. This supplemental proof imports
only Mathlib. It adds no catalog entries and makes no claims about a
particular model or renderer.

## Replay

From the top of the repository use the prepared Lean project.

```bash
cd lean
lake env lean --version
set -o pipefail
lake env lean -DwarningAsError=true ../specs/column-correction/ColumnCorrection.lean |
  diff -u ../specs/column-correction/axioms.txt -
```

The [axiom reports](axioms.txt) cover twelve public theorems. Each uses only
`propext`, `Classical.choice` and `Quot.sound`. The development uses the
repository's pinned Lean and Mathlib. This optional study does not alter
the catalogue, the GNN reader or the handling of any input probabilities.
