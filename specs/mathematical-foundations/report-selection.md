# Lossless report selection

A finite report can preserve policy selection exactly when it preserves the
model's full support and predicted laws and leaves each policy's state
experiment recoverable. The [policy reversal](policy-distortion.md) shows the
other side of this boundary: a report can preserve every state decision while
still changing expected free energy and posterior policy odds. This guide
identifies the exact positive case.

## Result

The Lean module [ReportSelection.lean](ReportSelection.lean) defines the
public namespace `FEP.ReportSelection`. Its structure `LosslessReport M G`
requires:

- `support : FullSupport M` — every predicted state, predicted outcome and
  preference has positive mass;
- `outcome_preserved` — the reported kernel `G` fixes every policy's predicted
  outcome law;
- `preference_preserved` — `G` fixes the preference law;
- `recovers` — for every policy, some deterministic decoder recovers the
  predicted state experiment through `G`.

Under those assumptions:

| Claim | Declaration |
| --- | --- |
| The reported model retains full support | `fullSupport_report_of_lossless` |
| Expected free energy is unchanged for every policy | `efe_report_eq` |
| Every pairwise expected-free-energy order is unchanged | `report_preserves_efe_order` |
| The Boltzmann policy posterior is unchanged at every precision | `report_preserves_policy_posterior` |
| Every original finite minimizer remains a minimizer after reporting | `report_preserves_selected_policy` |

The proof composes [ObservationLoss.lean](ObservationLoss.lean) and
[PolicyDistortion.lean](PolicyDistortion.lean). A lossless report has zero
preference change and zero information loss; `policyPosterior` equality follows
from `posterior_eq_iff`, and the selected finite minimizer is preserved through
the finite argmin contract in `FepSketches.controlled_markov`. The finite
minimizer uses the standard `Classical.choice` principle; no `sorry` is used.

The assumptions are not redundant: without full support the logarithmic policy
comparison is outside the model's contract, and without a recoverable state
experiment the information-loss term can be positive even when outcomes and
preferences agree. The theorem makes no claim about lossy reports, external
registration, or stochastic processes outside the finite model carrier.

## Axiom audit and replay

[ReportSelectionChecks.lean](ReportSelectionChecks.lean) prints the axioms of
the five public theorem declarations. From the repository root with the pinned
Lean 4.37.1/Mathlib cache prepared, run:

```bash
mkdir -p output/margins
cd lean
lake env sh -ec '
  export LEAN_PATH="$PWD/../output/margins:$LEAN_PATH"
  D=../specs/mathematical-foundations
  for name in ObservationLoss PolicyDistortion ReportSelection; do
    lean -DwarningAsError=true -R "$D" \
      -o "../output/margins/$name.olean" "$D/$name.lean"
  done
  lean -DwarningAsError=true "$D/ReportSelectionChecks.lean"
'
```

The module is part of the `observations` replay group:

```bash
bash specs/mathematical-foundations/verify_decision_policy.sh --group observations --list
bash specs/mathematical-foundations/verify_decision_policy.sh --group observations
```

The expected axiom report for every public declaration is exactly `propext`,
`Classical.choice` and `Quot.sound`, with no `sorryAx`.
