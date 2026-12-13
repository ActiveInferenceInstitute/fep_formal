# Homeward finite models and paired observations

When the salmon tries to swim upstream at sea, the reference agent gives
staying put probability 2/4. With both upstream moves disabled the process
assigns it 4/4. They are answering different questions. The agent predicts
what it thinks can happen. The process determines where the fish can go.

## Inspect a finished experiment

First run GEO_INFER's `homeward.py check --output EXPERIMENT --replay`
from its own locked environment. Run each command below in FEP_Formal with
Python 3.14. Set `EXPERIMENT` to the extracted experiment directory or a
verified batch such as `batches/001` within a completed study. Use a fresh
output path for each invocation. GEO owns replay, delivery verification and
study-wide seed coverage. GNN owns re-export of the recorded sources.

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
