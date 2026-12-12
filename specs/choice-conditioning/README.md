# When does observing a choice change the decision?

A recorded choice can carry information about a hidden state. Imposing the
same choice has a different interpretation. This finite calculation separates
the two operations and gives a sharp bound on their score discrepancy.

[Choice.lean](Choice.lean) imports the existing finite probability,
expectation and total variation definitions. It is a supplemental study.
It adds no production imports, catalogue entries or compiler claims.

## A payoff that wins only in the middle

Consider two equally likely hidden states. A binary report copies the state
with probability 4/5. Seeing report zero changes the state weights from
(1/2, 1/2) to (4/5, 1/5). Now replace the report with an independent draw
from its marginal with probability 1 − t. Its marginal stays uniform.

| Payoff by state | Score at t = 0 | Score at t = 1 | Score at t |
| --- | ---: | ---: | --- |
| A = (0, 1) | 1/2 | 1/5 | 1/2 − 3t/10 |
| B = (2/5, 2/5) | 2/5 | 2/5 | 2/5 |
| C = (3/5, 0) | 3/10 | 12/25 | 3/10 + 9t/50 |

**B loses at both endpoints.** It maximizes expected utility exactly on the
closed interval [1/3, 5/9]. It ties A at the left endpoint and C at the
right endpoint. Testing only the fully informative and uninformative cases
misses the entire interval. `Binary.score_formula` derives the affine scores
from Bayes' rule. `Binary.middle_wins` proves both directions of the interval
test for every real t in [0, 1].

## Which distribution should weight the score?

Let p be a finite predictive state law. For a fixed choice c, let
h(s) = Q(c ∣ s) and m = Eₚ h. Let v(s) be the expected score for that choice
given the state, integrating out any further outcome. The two calculations
use the same v. The intervention leaves the predictive state law p unchanged.
Conditioning on a report uses the posterior q(s) = p(s) h(s) / m, requiring
strictly positive m. These are explicit assumptions about timing and the
generating process. The result does not identify interventions from a trace.

| Theorem | Consequence |
| --- | --- |
| `scaled_gap` | m (E_q v − Eₚ v) = Covₚ(h, v). |
| `unchanged_iff` | q = p exactly when h(s) = m everywhere p(s) is positive. Unreachable states are unrestricted. |
| `score_upper` | For a score in [0, 1], E_q v − Eₚ v is at most TV(q, p). Swap the two laws for the opposite direction. |
| `sharp` | The indicator of q(s) ≥ p(s) attains this bound. |
| `ranking_stable` | A strict lead larger than the sum of the two candidates' TV bounds preserves the ranking. This sufficient test allows different laws for the candidates. |

The constant payoff B has zero covariance even when the report changes
the state distribution. Equality for one score therefore cannot establish
the law equality in `unchanged_iff`.

## Vary how informative the next report is

For each candidate, hold its predictive law fixed. Form a channel by
mixing its original report distribution with a draw independent of the state.

$$
Q_t(c\mid s) = (1-t)\sum_z p(z) Q(c\mid z) + t Q(c\mid s).
$$

The `masked` kernel supplies nonnegativity and normalization proofs.
`masked_predictive` shows that the new channel has the original marginal.
`masked_posterior` proves that the conditional state law is (1 − t)p + tq.
Thus `affine_score` and `linear_distance` give the exact interpolated
score and the distance t TV(q, p). This changes only the prospective
channel. Refiltering historical observations at each t would be a different
experiment.

The [ordered observation example](https://github.com/ActiveInferenceInstitute/Generalized_Notation_Notation/issues/584#issuecomment-7645111124)
illustrates the same distinction in a larger synthetic model. The binary
calculation here uses its own exact parameters. These are one-step
expected utilities. No policy prior or information bonus is assumed.

## Replay

From a prepared checkout run the following in the repository root.

```bash
cd lean
lake --wfail build FepSketches
lake env lean -DwarningAsError=true ../specs/choice-conditioning/Choice.lean
```

The last command prints twelve axiom reports. The checked dependencies are
`propext`, `Classical.choice` and `Quot.sound`. See the
[finite foundations](../mathematical-foundations/README.md) for the related
feedback and policy calculations.
