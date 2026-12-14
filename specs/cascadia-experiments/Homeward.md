# Homeward finite models and paired observations

When the salmon tries to swim upstream at sea, the reference agent gives
staying put probability 2/4. With both upstream moves disabled the process
assigns it 4/4. They are answering different questions. The agent predicts
what it thinks can happen. The process determines where the fish can go.

## Inspect a finished experiment

In GEO_INFER's locked environment, set `RESULT` to the absolute path of
the complete experiment or study directory and run the following check.

```bash
C=GEO-INFER-ACT/examples/cascadia
uv run --no-sync python "$C/homeward.py" check --output "$RESULT" --delivery --replay
```

For a legacy experiment without `delivery.json`, omit `--delivery`. Report
that its delivery inventory was unavailable. GEO owns replay, delivery
verification and study-wide seed coverage. GNN owns re-export of the
recorded sources.

Now work in FEP_Formal with Python 3.14. Set `EXPERIMENT` to `"$RESULT"`
for a single experiment. For a study, select one verified batch such as
`"$RESULT/batches/001"`, then repeat for each batch. Use a fresh output
path for each invocation.

```bash
D=specs/cascadia-experiments
uv run python "$D/homeward.py" "$EXPERIMENT" --output homeward-impact.json
uv run pytest "$D/test_homeward.py" tests/test_homeward_witness.py -m 'not serial_lean' -q --no-cov
```

The [worksheet](homeward.py) checks the scientific manifest chain, links
artifact bytes to raw SHA-256 and the normalized JSON model to its canonical
digest, and compares exact tables with [proof impact](proof_impact.py).
It reports each model's name separately from the supported mathematical
instance. A custom matrix without a matching instance has a null
`named_instance`. All worksheets retain `native_claim_ready: false`.
A manifest binds the supplied files to one another. It cannot authenticate
their source or establish that the original program produced them.

For each ordered pair, the process must permit each sampled cue and transition.
The agent starts with the positive support of D, intersects with its own cue
likelihood and propagates that support through its own action column. This
checks whether exact predictive evidence is positive on every recorded step.
It makes no assertion about unobserved paths. A path with no arrival is
censored at the last observation when home is reachable from sea. If no
sequence of actions can reach home, the worksheet reports it as unreachable.

## Read the first observation

Open `cases`, choose a case, then pick a seed under `trajectories`.
Its `first_update` records the cue index and label. Compare two numbers.

- `process_cue_given_start` is the chance of sampling the cue at the
  known start at sea. Only the process likelihood at that cell enters.
- `agent_evidence` is the chance the fish assigned to that cue before
  seeing it. Its uncertainty covers several possible starting cells.

The [first-update calculator](homeward_cues.py) reads the model's exact
decimal entries as fractions. In `agent_by_h3`, each cell with positive
prior mass has its prior, likelihood, joint weight and posterior as a
numerator and denominator. The two rows below show the reference
`marine|faint` cue (index 1) for seed 7.

| H3 cell | Prior D | Likelihood A | Joint weight | Posterior |
| --- | ---: | ---: | ---: | ---: |
| `88281c3663fffff` (sea) | 3/4 | 9/16 | 27/64 | 18/19 |
| `88281c3667fffff` (outlet) | 1/4 | 3/32 | 3/128 | 1/19 |

At sea the process gave the cue probability 9/16. The agent sums the two
joint weights to get 57/128. Dividing each weight by that sum yields the
posterior. For the same cue, an agent with uninformative odor gives
evidence 19/128. Both weights shrink by the same factor, so the normalized
posterior stays the same. A more surprising cue need not change where
the agent thinks it is.

The worksheet compares all 26 prior and posterior values with the saved
first step, including omitted zero-mass cells. Support must match exactly.
Absolute numerical error must be at most `1e-12` for each value and for
the recorded free energy compared with the negative natural logarithm of
the evidence. The logarithm uses floating point. A cue impossible at the
process start or with zero total agent evidence fails the review. With
positive evidence elsewhere, the agent can still assign zero probability
to the true start. Later steps receive the support checks described above.
These per-seed arithmetic comparisons carry no native proof claim.

## When can two agents agree about location?

Let \(x_s = d_s a_s\) and \(y_s = d_s b_s\) be integer joint weights
for the same cue, in the same state order. The prior has weights
\(d_s\), and \(a_s,b_s\) encode the two likelihoods. Write \(X\) and
\(Y\) for the respective sums. When both are positive, the agents
agree on the entire posterior exactly when some positive integers
\(u,v\) satisfy \(u x_s = v y_s\) at every state.

In one direction, equality of the normalized masses gives the
multipliers \(u=Y\) and \(v=X\). In the other, summing the scaled
weights gives \(uX=vY\). Multiplying each scaled equality by \(Y\)
and cancelling \(u\) gives \(x_sY=y_sX\). The Lean theorem
`same_posterior_iff_proportional` proves this for lists of any length.
A zero total rules out conditioning even if both lists are identical.

### A changed evidence value with an unchanged posterior

For the original prior, `initial_cue_partition` compares all 26 joint
weights under each of the 12 cues. The two models share denominators,
so the ratio of their positive totals equals the ratio of the cue
probabilities. `initial_posteriors` gives the exact support on which
their posteriors agree.

| Cue indices | Reference evidence divided by uninformative odor evidence | Posterior comparison |
| --- | ---: | --- |
| 0, 3, 6 | 1/4 | Equal |
| 1, 4, 7 | 3 | Equal |
| 2, 5, 8 | 1/2 | Equal |
| 9, 10, 11 | Undefined | Both totals vanish |

Only cues 0 through 5 can actually be sampled at sea under these two
laws. For cues 6 through 8, the outlet carries all the posterior mass.
The agent's predictive support includes cues the true start cannot emit.

### An unchanged evidence value with a reversed posterior ranking

Keep cue 1 and both likelihood tables. Change the prior to mass 1/25
at sea and 24/25 at cell 17 (`88281cadb3fffff`), zero elsewhere.
This is a mathematical control outside the named starting laws.

| Model | Joint numerators at sea and cell 17, denominator 1600 | Evidence | Posterior |
| --- | --- | --- | --- |
| Reference | 36, 24 | 3/80 | 3/5, 2/5 |
| Uninformative odor | 12, 48 | 3/80 | 1/5, 4/5 |

The Lean theorem `equal_evidence_reversal` verifies the equal totals
and opposite rankings. A comparison of negative log evidence alone
would miss the change. Compare both the normalizer and the normalized
weights. The [independent arithmetic checks](test_homeward.py) use
exact fractions and derive the odor law from habitat marginals.

The [two-location comparison](Support.md) characterizes the unique
prior at which evidence agrees and checks all 3,900 cue and pair
combinations. In 541 cases the equal-evidence prior produces opposite
strict rankings.

## Reproduce the finite proofs

[Homeward.lean](Homeward.lean) needs the pinned Lean compiler and its standard
library. The [transcription](homeward_models.py) starts with the retained
Smith River reference, derives the three interventions and compares all
transcribed input tables before compilation. No distribution is rounded.

```bash
uv run python "$D/verify_homeward.py" --compile --receipt homeward-native.json
uv run python "$D/verify_homeward.py" --check homeward-native.json
```

The second command recompiles the same inputs and nine false claims. It
requires the resulting receipt to match byte for byte, including the
compiler platform. On a different platform, create and recheck a new
receipt locally. The [current receipt](evidence/20261214-homeward-native.json)
records 30 theorem axiom audits and nine rejected mutations. The
[previous receipt](evidence/20261212-homeward-native.json) remains
bound to the earlier source. The
separate [reference receipt](evidence/20261212-reference-native.json) covers
the original Mathlib-backed [reference proof](../cascadia-geo-act-proof/README.md)
under the upgraded toolchain. The October receipt remains historical.

| Instance | Checked fact |
| --- | --- |
| Reference | The path from sea to home needs at least 14 transitions. A 14-transition path exists. The two-state initial support gives a tight bound of 13. |
| Uninformative odor | All habitat marginals are preserved. Each habitat has odor proportions 2, 1, 1. Movement is shared with the reference. |
| Uniform habit | The four habit weights are each 2/8. The reference movement witness still applies. |
| Blocked movement | Every positive move from sea returns to sea, so by induction home is unreachable at every finite step. |

Each model has checked probability sums and a first Bayes update for
the marine/faint cue. Evidence is 114/256 in the reference and 38/256
under uninformative odor. Both result in sea mass 18/19 and outlet mass
1/19. These are finite mathematical results. The proof does not establish
a floating-point implementation, actual movement under any particular
policy, or an ecological prediction.
