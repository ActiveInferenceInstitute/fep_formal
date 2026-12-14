# When equal cue probabilities hide different locations

The [Homeward example](Homeward.md#an-unchanged-evidence-value-with-a-reversed-posterior-ranking)
has 26 locations and 12 possible cues. Two agents can assign the same
probability to a cue and then favor opposite locations. How often is that
possible if the prior assigns positive probability to exactly two locations?

**541 cue and location-pair combinations admit a strict reversal at equal
evidence.** Each combination can have a different prior. The count gives
equal weight to every pair and cue, including locations never visited in a
particular run. It measures a property of the two observation matrices.

## Which prior equalizes predictive probability?

Choose locations i and j and prior masses p and 1 − p, with 0 < p < 1.
For one fixed cue, let (a, b) and (c, d) be the agents' likelihoods at
these locations. Their evidence values are weighted sums, as in
[the Lean definitions](Support.lean).

1. **Check support.** A row (0, 0) gives zero evidence, so conditioning
   is undefined. Otherwise nonnegative likelihoods give positive evidence
   by `supported_positive`.
2. **Compare posteriors.** Cross-multiplying the first posterior
   coordinates and canceling p(1 − p) leaves the condition ad = bc.
   By `agreement_iff`, either every interior prior on this pair gives
   equal posteriors or every such prior gives different posteriors.
3. **Find the crossing.** Write x = a − c and y = b − d. Equal evidence
   means px + (1 − p)y = 0. By `unique_iff` there is exactly one interior
   solution precisely when xy < 0. By `root_iff` it is p = y/(y − x).
   If x and y both vanish, every prior gives equal evidence. If exactly
   one vanishes, the only solution is an endpoint.
4. **Check the leaders.** At a crossing with positive evidence, multiply
   the two differences in joint masses, pa − (1 − p)b and pc − (1 − p)d.
   A negative product gives opposite strict rankings. Zero gives a
   posterior tie for at least one agent. A positive product gives the
   same leader. Each normalizer is positive, so `reversal_iff` applies
   even away from the crossing.

## Which cases occur in Homeward?

For cue 1 at sea and cell 17 the rows in units of 1/64 are (36, 1)
and (12, 2). Thus x = 24 and y = −1 in those units. The unique
crossing is p = 1/25. Both agents assign the cue probability 3/80.
The first assigns sea posterior probability 3/5 and the second 1/5.
The rational theorem `sea_cell17` checks the crossing and reversal.
A crossing alone is insufficient. In `nonreversal` the rows (3/4, 1/4)
and (2/3, 1/3) give equal evidence under the fair prior and both
agents favor the first location.

| Outcome across 12 × 325 combinations | Count |
| --- | ---: |
| At least one agent cannot condition | 1,046 |
| Both can condition and posteriors agree | 1,655 |
| Different posteriors with no interior crossing | 309 |
| Different posteriors at a crossing with a tied ranking | 213 |
| Different posteriors at a crossing with the same leader | 136 |
| Different posteriors at a crossing with opposite leaders | 541 |

Of the 1,199 combinations with different posteriors, 890 have a unique
interior crossing. A tie in evidence and a tie in location ranking are
different events.

## Reproduce the results

From the project root, use the [validator environment](../../CONTRIBUTING.md#environment)
and built pinned Mathlib workspace.

```bash
D=specs/cascadia-experiments
uv run python "$D/homeward_support.py"
uv run pytest "$D/test_support.py" tests/test_homeward_witness.py -q -n 0 --no-cov
(cd lean && lake env lean -DwarningAsError=true ../specs/cascadia-experiments/Support.lean)
```

[The census](homeward_support.py) verifies the existing [exact transcription](homeward_models.py)
and recomputes the weak odor table from the reference habitat marginals.
Its JSON groups counts by zero-based cue and reports the input digests.
The [tests](test_support.py) compare the classifier to direct conditioning
on all 256 possible likelihood quadruples with entries in {0, 1, 2, 3}
in units of 1/64. Every isolated interior crossing in this test has
denominator at most six, so the finite grid covers every candidate.

Lean proves the identities over linearly ordered fields and checks two
examples over the rationals. Python enumerates the matrix entries with
exact integers and fractions. The 3,900-case count has no separate Lean
proof. This comparison concerns one observation and holds the prior
support fixed within each case. It makes no claim about actions,
trajectory frequencies or salmon behavior in the wild.
