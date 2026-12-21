# Exact optima for binary tests of posterior information

A small perturbation can lower the number of tests while making every
minimum menu fragile. On the five [perturbed rows](decision-design/examples/near-line.json),
**redesigning the menu with a budget of four improves the best worst-case
gap by a factor of more than 272 billion** over the best three-test menu.
Appending a fourth test to a fixed menu would retain its smallest gap
or lower it. At the redesigned four-test optimum no larger budget helps.

The [Lean certificates](DecisionCertificates.lean) compare explicit rational
witnesses against arbitrary finite menus with real entries. Each test
has two action costs between zero and one for each hidden state. The
objective is the minimum absolute conditional loss difference across
every test and every occupied posterior. All pairs of distinct rows
must have a test with strictly opposite rankings.

| Posterior table | Test budget | Best worst-case gap | Lean theorem |
| --- | ---: | ---: | --- |
| [Square](decision-design/examples/square.json) | Any budget at least 2 | $1/6$ | `square_curve` |
| [Line](decision-design/examples/line.json) | 4, minimum | $1/11$ | `line_optimal` |
| Line | Any budget at least 4 | $1/11$ | `line_best` |
| [Perturbed line](decision-design/examples/near-line.json) | 3, minimum | $1/2999999999995$ | `nearLine_optimal` |
| Perturbed line | Any budget at least 4 | $41666666667/458333333333$ | `nearLine_best` |

A budget permits using fewer tests. The [complete curves](DecisionFrontier.lean)
`square_curve`, `line_curve` and `nearLine_curve` cover every natural-number
budget, including smaller infeasible ones. They represent infeasibility
by a zero boundary. The minimum-count results exclude all smaller
strict covers, even tests with ties on other rows.

The unperturbed rows are
$(i/8,1/4,(6-i)/8)$ for $i=0,\ldots,4$. The perturbation transfers
$10^{-12}$ from the last to the middle coordinate of row 1. Its
$\ell_1$ size is $2\cdot10^{-12}$.

## What a test certifies

Write $P_y$ for a posterior row and $a_x=L(x,1)-L(x,0)$ for a test.
Its conditional gap is $P_y\cdot a$. Every comparison with
$\lVert a\rVert_\infty\le 1$ is implementable by the costs
$\max(a_x,0)$ and $\max(-a_x,0)$, by `box_iff_loss`. A positive score
favors action zero.

`realizes` connects the row problem to a finite prior and experiment.
Use one indexed row per distinct occupied posterior. Several reports
can map to the same row. Duplicating an indexed row would make
`Covers` impossible, since a test cannot assign two different signs to
the same posterior. Reports with zero mass need no row. Multiplying each conditional gap by its report mass gives the
joint-risk gap. Thus a covering menu implements bounded tests satisfying
[posterior separation](PosteriorSeparation.lean). The
[fixed-test criterion](fixed-posterior-tests.md) then detects failure
of recovery on the prior support under any stochastic post-processing.
Additional distinct rows may impose extra constraints, so a minimum for
an enlarged table need not be the minimum for the experiment.

The conditional margin controls perturbations. By `score_lipschitz`
and `perturb`, changing each row by at most $\varepsilon$ in $\ell_1$
lowers each signed margin by at most $\varepsilon$. If the original
minimum is $b>\varepsilon$, every sign survives. Inferring an observed
risk increase also requires report masses and routing probabilities.

## Two certificates for one cut

For signs $s_y\in\{-1,1\}$, a primal witness is a unit-box vector
with $s_y(P_y\cdot a)\ge b$ for every row. A dual witness assigns
nonnegative weights summing to one. For every unit-box vector $d$,

$$
\min_y s_y(P_y\cdot d)
\le \sum_y w_y s_y(P_y\cdot d)
\le \left\|\sum_y w_y s_y P_y\right\|_1.
$$

`weak_duality` proves the second inequality. `obstruction` derives the
existence of a row at or below the dual bound. If the right side equals
the primal margin, `cut_optimal` proves attainment and optimality.
A zero bound precludes strictly realizing the word. The zero vector
attains zero. Swapping the two actions reverses every sign and
preserves the margin, so it suffices to check words starting with `+`.

## From cuts to an optimal menu

Assign one bit per test by asking whether its score is positive.
A strictly separated pair has different bits in some position even
when other tests have ties. Hence `count_bound` proves $m\le 2^k$
for $m$ rows covered by $k$ tests. This argument permits unbounded
real comparisons. On the line, every score is affine in $i$. The
[single-crossing bound](PosteriorThresholds.lean) forces four tests
because each of the four consecutive pairs needs its own separator.

To exclude a better margin, `optimal_of_guard` counts a multiset of
pairs. Call the number of pairs split by a word its load. Certify,
for every word, either a load at most $c$ or a dual bound at most $b$.
Every menu with all gaps strictly above $b$ can then cover at most
$kc$ pairs counting multiplicities. A larger multiset rules it out.
This criterion is sufficient and a suitable multiset may be difficult
to find. The Lean proof handles the constant word by its zero load.

* The square uses the words `++--` and `+--+`. Every word splitting
  rows 1 and 3 has dual bound at most $1/6$.
* The three-test perturbed menu uses `++++-`, `++---` and `+-+--`.
  Count the pairs $(0,1),(0,2),(1,2)$ once and $(2,3),(3,4)$ twice.
  With $b=1/2999999999995$, every word capable of exceeding $b$
  splits at most two of the seven pairs. Three tests can cover at
  most six. This proves the upper bound even for real comparisons.
* For both five-row tables the four successive prefix cuts attain
  the unrestricted optimum. `best_of_pair` uses a dual witness
  supported only on rows 0 and 1. For the perturbed table its weights
  are $(208333333333,250000000000)/458333333333$. Whatever the other
  signs, this bounds every separator of those two rows.

## General budgets and perturbations

At a positive target margin, `saturation` proves that a budget of
$m-1$ or more suffices exactly when every pair admits a separator with
that margin on **all** $m$ rows. The proof recursively splits row sets
while keeping the margin constraint global. A pair for which every
separator has some row with gap at most $b$ gives a matching upper bound
via `hard_pair`. This justifies the [solver's stopping rule](decision-design/README.md).

For two tables with the same row indices, `boundary_lipschitz` proves
that the change of each finite optimum is bounded by the largest
row-wise $\ell_1$ displacement. It assumes attainment of positive
optima and uses zero for infeasible budgets. The minimum feasible count
can jump even while all these boundaries vary continuously. The
[analytical perturbation family](decision-design/perturbed-line.md)
exhibits both effects and locates a change in the limiting pair.

## Reproduce the checks

From this directory, use the standard library and the repository's
pinned Lean environment.

```bash
python3 -IB check_decision_certificates.py
python3 -IB decision-design/test_frontier.py -v
bash verify_decision_policy.sh
```

The [Python checker](check_decision_certificates.py) runs the
[solver](decision-design/menu.py) for candidates. It checks all 37
nonconstant normalized words across the three examples using exact
fractions, exhausts subsets of strict cuts through the proposed
minimum size and checks the weighted pair witnesses. It also compares
the [retained certificate](decision-design/near-line-certificate.json)
and regenerates the marked Lean block in memory for a byte comparison.
One negative probe reverses the certificate's row order while leaving
the input JSON unchanged. Others change the word inventory, primal
vectors, dual weights, menu, claimed margin, pair multiset and generated
proof.

Lean checks all seven square and fifteen perturbed-line primal and
dual witnesses, the explicit menus, and the optimality arguments.
The original line uses its affine parametrization and one hard pair
directly. The [certificate audit](DecisionCertificatesChecks.lean)
and [frontier audit](DecisionFrontierChecks.lean) cover every public
theorem, including each generated cut. The proof uses
ordinary kernel reduction and rational arithmetic tactics. Neither
solver correctness nor the Python search is an assumption of the Lean
theorems. Python checks correspondence with the input files. The
[general solver](decision-design/README.md) accepts further examples
whose individual certificates require their own verification.
