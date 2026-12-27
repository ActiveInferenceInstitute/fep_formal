# Finite stochastic report channels: sufficiency and stability

A finite integer-scaled stochastic report channel assigns a normalized rational
distribution over report cells to each outcome. Its policy scores are compared
in common scaled integer units. The module
[StochasticReport.lean](StochasticReport.lean) characterizes exact score
preservation by a conditional-expectation equation and gives quantitative
stability bounds when that equation holds only approximately.

## Channel model

The public structure `FEP.StochasticReport.FiniteChannel Y X` supplies:

- duplicate-free finite outcome and report lists `outcomes : List Y` and
  `reports : List X`;
- nonnegative integer channel weights `channel : Y → X → Nat`;
- a common positive integer denominator `scale`;
- the row-normalization identity
  `∑ x ∈ reports, channel y x = scale` for every `y ∈ outcomes`.

For a policy weight `w : Y → Nat`, outcome preference `s : Y → Nat`, report
preference `v : X → Nat`, and channel `r`, the definitions are

```text
conditionalScore r v y = ∑ x ∈ r.reports, r.channel y x * v x
originalScore r w s = ∑ y ∈ r.outcomes, w y * (r.scale * s y)
reportedScore r w v = ∑ y ∈ r.outcomes, w y * conditionalScore r v y
totalWeight r w = ∑ y ∈ r.outcomes, w y.
```

Rows sum to `scale`, so dividing each row by `scale` gives a finite rational
probability law on reports. Taking `scale = 1` and 0/1 indicator rows recovers
the deterministic fibre reports of [ReportSufficiency.lean](ReportSufficiency.lean);
genuinely nondeterministic rows represent rational stochastic report channels.
Scores use scaled integer units so that no real arithmetic or normalization
side conditions are hidden.

## Exact sufficiency characterization

The central result is:

```lean
theorem stochastic_report_score_preservation_iff_conditional
    (r : FiniteChannel Y X) (s : Y → Nat) (v : X → Nat) :
    (∀ w : Y → Nat, reportedScore r w v = originalScore r w s) ↔
      ∀ y ∈ r.outcomes, conditionalScore r v y = r.scale * s y
```

`stochastic_report_sufficiency` proves the backward direction by rewriting
each outcome contribution. `stochastic_report_sufficiency_converse` uses the
point weight concentrated on one outcome to prove the forward direction. The
named policy-family corollaries preserve every policy's exact score
(`stochastic_channel_report_preserves_score`), every pairwise score order
(`stochastic_channel_report_preserves_order`), and every finite argmin with its
global bound (`stochastic_channel_report_preserves_argmin`). Every normalized
channel preserves a constant preference
(`stochastic_constant_preference_preserved`), and
`stochastic_originalScore_eq_scale_mul` records the exact scale identity.

## Nondeterministic witness and uniform boundary

`stochasticBoolFiniteChannel` is a concrete two-outcome, two-report channel
with row weights `[1, 1]` for `false` and `[0, 2]` for `true`, with `scale = 2`.
`stochastic_channel_has_nondeterministic_row` records that the first row gives
positive weight to both report cells. Its report preference
`false ↦ 0, true ↦ 2` preserves the nonconstant preference
`false ↦ 1, true ↦ 2` for every policy weight
(`stochastic_channel_preserves_nonconstant_preference`). Thus stochastic
channels can preserve nonconstant preferences without deterministic fibre
measurability.

The uniform channel `uniformBoolFiniteChannel` sends both outcomes to the same
report distribution (`channel y x = 1` for both cells, `scale = 2`). It
preserves constant preferences
(`uniform_channel_preserves_constant_preference`), but no report preference
can preserve the nonconstant preference `false ↦ 1, true ↦ 3` for every policy
weight (`uniform_lossy_channel_boundary`). These are finite integer witnesses,
not general probability-measure or continuous-channel claims.

## Quantitative stability

Let `δ : Nat` bound the pointwise scaled discrepancy

```lean
∀ y ∈ r.outcomes,
  natAbsDiff (conditionalScore r v y) (r.scale * s y) ≤ δ.
```

`stochastic_report_stability_bound` proves the two triangle bounds

```text
reportedScore r w v ≤ originalScore r w s + δ * totalWeight r w
originalScore r w s ≤ reportedScore r w v + δ * totalWeight r w.
```

`stochastic_report_stable_argmin` adds a uniform total-weight bound
`totalWeight r (family.weights p) ≤ W` and shows that an original strict
argmin margin larger than `2 * (δ * W)` survives reporting as a strict
reported argmin. The bound is sharp: `stochastic_stability_bound_sharp_reverse`
gives equality at positive discrepancy for the uniform channel.

## Axiom audit and replay

[StochasticReportChecks.lean](StochasticReportChecks.lean) requests the axioms
of all 15 public theorem declarations. From the repository root with the
pinned Lean 4.37.1/Mathlib cache prepared, run:

```bash
mkdir -p output/margins
cd lean
lake env sh -ec '
  export LEAN_PATH="$PWD/../output/margins:$LEAN_PATH"
  D=../specs/mathematical-foundations
  lean -DwarningAsError=true -R "$D" \
    -o "../output/margins/StochasticReport.olean" "$D/StochasticReport.lean"
  lean -DwarningAsError=true "$D/StochasticReportChecks.lean"
'
```

The module belongs to the `observations` replay group:

```bash
bash specs/mathematical-foundations/verify_decision_policy.sh --group observations --list
bash specs/mathematical-foundations/verify_decision_policy.sh --group observations
```

Every public theorem reports only `propext` and/or `Quot.sound`:
`stochastic_originalScore_eq_scale_mul` depends only on `propext`, and the
concrete `stochastic_channel_has_nondeterministic_row` witness has no axiom
dependencies. No declaration reaches `Classical.choice` or `sorryAx`.

## Scope limits

This is a finite-list, natural-number and rational-channel result. It does not
formalize normalized real-valued probability measures, real expected free
energy, continuous observation channels, stochastic-kernel composition,
production Python refinement, or a behavioral Axiom-of-Choice dependency. It
also does not establish independent review or any external scientific-claim
promotion.
