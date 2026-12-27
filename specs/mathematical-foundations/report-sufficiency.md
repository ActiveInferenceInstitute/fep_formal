# Finite report sufficiency for exact scores

A deterministic finite report can preserve exact policy scores for a given
preference function exactly when that preference is measurable on every report
fibre. The [lossless report selection](report-selection.md) theorem gives the
stronger real-valued expected-free-energy condition; this guide characterizes
the finite-list, natural-number boundary where lossy report cells are allowed.

## Result

The Lean module [ReportSufficiency.lean](ReportSufficiency.lean) defines the
public namespace `FEP.ReportSufficiency`. A structure `FiniteReport Y X`
supplies a duplicate-free list `reports : List X` of report cells, a fibre
`fiber x : List Y` for each cell, duplicate-free and pairwise-disjoint fibres,
and the requirement that every fibre outside `reports` is empty. For a policy
weight function `w : Y → Nat` and a preference `s : Y → Nat`, the exact scores
are

```text
originalScore r w s = Σ y ∈ r.reports.flatMap r.fiber, w y * s y
reportedScore r w v = Σ x ∈ r.reports, (Σ y ∈ r.fiber x, w y) * v x.
```

The central characterization is:

```lean
theorem report_score_preservation_iff_measurable
    (r : FiniteReport Y X) (s : Y → Nat) (v : X → Nat) :
    (∀ w : Y → Nat, reportedScore r w v = originalScore r w s) ↔
      ∀ x y, y ∈ r.fiber x → s y = v x
```

`report_sufficiency` proves the backward direction by distributing the weighted
sum over each fibre and regrouping the flat map.
`report_sufficiency_converse` proves the forward direction using the point mass
`pointWeight y` at a member of a fibre: the reported score collapses to `v x`
while the unreported score equals `s y`.

| Claim | Declaration |
| --- | --- |
| Measurable preferences preserve every exact score | `report_sufficiency` |
| Universal score preservation forces fibre measurability | `report_sufficiency_converse` |
| Exact iff characterization of universal score preservation | `report_score_preservation_iff_measurable` |
| Each policy's score is preserved | `report_measurable_score` |
| Every pairwise policy score order is preserved | `report_measurable_preserves_order` |
| Every finite argmin and its global bound is preserved | `report_measurable_preserves_argmin` |
| A constant preference survives a lossy one-cell report | `constant_preference_preserved_by_lossy_report` |
| No scalar cell value preserves a nonconstant preference for all weights | `constant_report_cannot_preserve_nonconstant_preference` |
| A point mass witnesses any fibre measurability violation | `nonmeasurable_point_mass_counterexample` |

## Sharp one-cell example

`constantBoolReport` is a one-cell report collapsing both Boolean outcomes into
the single cell `()`. `constant_preference_preserved_by_lossy_report` proves
that the constant preference `fun _ => 3` still has equal reported and original
score for every Boolean policy weight function. By contrast,
`constant_report_cannot_preserve_nonconstant_preference` proves that no scalar
preference `v : Unit → Nat` preserves the nonconstant preference
`false ↦ 1, true ↦ 5` for every weight function: the single cell cannot retain
different values on the two Boolean outcomes. `nonmeasurable_point_mass_counterexample`
records the general point-mass witness for any fibre that violates
measurability.

## Scope

This module works over finite lists of outcomes and report cells and over
`Nat`-valued weights and scores. It does not formalize normalized probability
laws, real-valued logarithms, continuous channels, or stochastic report kernels.
Its `ReportPolicyFamily` corollaries preserve exact integer policy scores,
pairwise order, and finite argmin membership; they are the finite combinatorial
counterpart of the real-valued `FEP.ReportSelection` expected-free-energy
theorems.

## Axiom audit and replay

[ReportSufficiencyChecks.lean](ReportSufficiencyChecks.lean) prints the axioms
of all nine public theorem declarations. From the repository root with the
pinned Lean 4.37.1/Mathlib cache prepared, run:

```bash
mkdir -p output/margins
cd lean
lake env sh -ec '
  export LEAN_PATH="$PWD/../output/margins:$LEAN_PATH"
  D=../specs/mathematical-foundations
  lean -DwarningAsError=true -R "$D" \
    -o "../output/margins/ReportSufficiency.olean" "$D/ReportSufficiency.lean"
  lean -DwarningAsError=true "$D/ReportSufficiencyChecks.lean"
'
```

The module is part of the `observations` replay group:

```bash
bash specs/mathematical-foundations/verify_decision_policy.sh --group observations --list
bash specs/mathematical-foundations/verify_decision_policy.sh --group observations
```

The expected axiom report for every public declaration is exactly `propext`
and `Quot.sound`, with no `Classical.choice` and no `sorryAx`.
