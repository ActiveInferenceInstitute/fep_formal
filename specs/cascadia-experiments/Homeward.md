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

## Reproduce the finite proofs

[Homeward.lean](Homeward.lean) needs the pinned Lean compiler and its standard
library. The [transcription](homeward_models.py) starts with the retained
Smith River reference, derives the three interventions and compares all
transcribed input tables before compilation. No distribution is rounded.

```bash
uv run python "$D/verify_homeward.py" --compile --receipt homeward-native.json
uv run python "$D/verify_homeward.py" --check homeward-native.json
```

The second command recompiles the same inputs and six false claims. It
requires the resulting receipt to match byte for byte, including the
compiler platform. On a different platform, create and recheck a new
receipt locally. The [retained native receipt](evidence/20261212-homeward-native.json)
records the compilation, theorem axiom audits and rejected mutations. The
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
