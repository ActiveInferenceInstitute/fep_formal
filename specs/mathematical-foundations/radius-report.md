# How much source error can a safe switch tolerate?

Start with a binary prediction problem and a fixed rule assigning one
prediction to each report. On the nominal joint table, let `G` be the sum
of positive differences between incorrect and correct mass at each report.
If the table is exact, [SafeReport](safe-report.md) gives the best guaranteed
improvement under replacement of a fraction of the population. Here even
the source table may be wrong.

With one report, suppose the baseline predicts false and the nominal
chance of true is 3/4. The nominal saving from switching is 1/2. Moving
1/8 of the population from true to false costs twice that mass in saving.
Replacing a further tenth of the resulting law by arbitrary cases leaves
a worst saving of `(9/10)(1/4) − 1/10 = 1/8`. At a fifth replacement
the best guaranteed saving falls to zero.

## Choosing a policy

The order matters. Fix a possibly randomized challenger before an adversary
chooses a source within total variation distance `ρ ≥ 0` of nominal `μ`.
The adversary may then replace a fraction `s ∈ [0,t]` by any joint law,
with `0 ≤ t ≤ 1`. Compare expected mismatch losses on this same final
population. [RadiusReport.lean](RadiusReport.lean) proves in `robust`
that the greatest uniform saving is

~~~text
max(0, (1 − t)(G − 2ρ) − t).
~~~

Keep the baseline when the expression inside the maximum is nonpositive.
Otherwise reverse it at every report with positive nominal difference.
Each unit of transported mass can change a fixed rule's saving by at most
two units. For the converse, `minimum_source` transports mass from errors
to correct predictions within profitable reports, in proportion to their
positive differences. This keeps every report frequency unchanged and
reduces the available upside to `max(0,G − 2ρ)`. Even a challenger that
knew this source could do no better against the subsequent replacement.

Strict improvement requires both `G > 2ρ` and
`t < (G − 2ρ)/(1 + G − 2ρ)`, as proved in `strictly_better`.
The theorem assumes a valid radius. Estimating that radius from observations
requires separate sampling assumptions. Try the [finite report
lab](report-lab.html) offline to vary `G`, `t`, and `ρ` on rational grids.

## Testing a proposed final law

For each label and report cell i, compare the mass retained from the
nominal source with the available mass under the proposed law ν. Define

~~~text
D(t) = sum_i max((1 − t) μ_i − ν_i, 0).
~~~

By `possible_iff`, ν is attainable exactly when `D(t) ≤ (1 − t)ρ`.
Any attainable ν can use the full replacement fraction. For `t < 1`,
`project` trims the excess in each cell of the retained table, then fills
the same fraction of every gap to restore total mass `1 − t`. Dividing
by that mass yields a source within radius. The remaining gaps give the
replacement in `realize`. The least radius is `D(t)/(1 − t)`. At `t = 1`
all final laws are attainable from the nominal source itself.

The simpler necessary condition `TV(μ,ν) ≤ t + (1 − t)ρ` can admit
impossible targets. In the opening example take ν concentrated on true.
TV is just 1/4. Even at half replacement, source radius 1/8 cannot suffice.
Every unreplaced portion must have zero false mass, requiring radius 1/4
for every `t < 1`. [The boundary proofs](RadiusReportChecks.lean)
cover this discontinuity as well as the two saving calculations.

## Reproduce

From the repository root run

~~~bash
bash specs/mathematical-foundations/verify_decision_policy.sh
uv run python -IB specs/mathematical-foundations/check_radius_report.py
~~~

The [integer replay](check_radius_report.py) compares the two risks
directly on two reports. It crosses 56 source tables of five observations
with 286 possible perturbed tables of ten, four baselines, nine half-step
challengers, five quarter-step replacement fractions and four replacement
atoms. Prefix minima implement both upper budgets. Of 12,320 games, 592
have positive value. Charging only `ρ` for transport would wrongly certify
496 positive values. Independently, a search over retained integer
subtables checks 6,125 projections between endpoint tables of four
observations. Across five radii, the outer TV condition admits 2,596
impossible targets in 30,625 tests. These counts describe the grids.
