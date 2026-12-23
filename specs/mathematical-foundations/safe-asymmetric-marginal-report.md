# Safe asymmetric decisions under fixed-report-marginal contamination

[SafeMarginalReport](safe-marginal-report.md) keeps the nominal report
marginal while replacing a fraction `t` of each report's state law. Here the
binary mismatch costs are asymmetric: a false positive costs `c01 > 0` and a
false negative costs `c10 > 0`, as in [SafeAsymmetricReport](safe-asymmetric-report.md).
The two extensions combine cleanly. The worst saving is a report-margin-weighted
sum of asymmetric departure charges—not a peak over reports—and the uniform
maximin is a sum of clipped per-report net balances. Keeping the baseline on
ties is again optimal.

For a finite report space `Y`, nominal mass array `μ : Bool → Y → ℝ`, fixed
deterministic baseline `b : Y → Bool`, challenger kernel `q : FiniteKernel Y Bool`,
budget `t ∈ [0,1]`, and a family of within-report laws `ρ : Y → FiniteLaw Bool`,
write the report margin `m(y) = μ(false, y) + μ(true, y)` and the contaminant

$$
\nu(x,y) = (1-t)\,\mu(x,y) + t\,m(y)\,\rho(y)(x).
$$

The definitions `margin`, `marginal`, and `baselineLaw` are reused from
[SafeMarginalReport.lean](SafeMarginalReport.lean); `aloss`, `aedge`, `acost`,
`arate`, and `asaving` are reused from
[SafeAsymmetricReport.lean](SafeAsymmetricReport.lean).

## Assumptions

- `Y` is finite. The maximin theorem does not need `Nonempty Y`, because the
  attaining deterministic rule is explicit and does not scan a peak report.
- `μ : Bool → Y → ℝ` is a real mass array. The linear identities hold for real
  arrays; the lower bound, protection characterization, and maximin assume
  `∀ y, 0 ≤ margin μ y`, which holds for any probability law. Asymmetric costs
  satisfy `c01 > 0` and `c10 > 0`.
- `b : Y → Bool` is fixed and deterministic; `q : FiniteKernel Y Bool` is a
  possibly randomized binary challenger. The baseline indicates the predicted
  state, so `!(b y)` is the flipped action at report `y`.
- `t ∈ [0,1]`. At `t = 0` the contaminant is absent; at `t = 1` only the
  report-proportional replacement remains.
- Each `ρ y` is an arbitrary law on `{false, true}`. The contaminant preserves
  the report marginal because `m(y)` weights `ρ y` at report `y`.

## Theorems

All declarations live in `FEP.SafeAsymmetricMarginalReport` in
[SafeAsymmetricMarginalReport.lean](SafeAsymmetricMarginalReport.lean). The
check driver [SafeAsymmetricMarginalReportChecks.lean](SafeAsymmetricMarginalReportChecks.lean)
holds two worked examples and every axiom report.

| Claim | Lean declarations |
| --- | --- |
| Within-report asymmetric contrast and lower bound | `acontrast`, `acontrast_ge`, `acontrast_pointMass` |
| Weighted report-marginal charge | `apenalty` |
| Marginal edge and exact contaminated saving | `aedge_marginal`, `asaving_marginal` |
| Sharp baseline-label attack and lower bound | `asaving_marginal_attack`, `asaving_marginal_lower` |
| Protection over all `ρ` | `protects`, `protects_iff` |
| Per-report net balance and clipped upside | `balance`, `upside` |
| Guarantee identity and upper bound | `guarantee_eq`, `guarantee_le_upside` |
| Deterministic switch rate and attainment | `switchRule`, `switch_rate`, `switch_guarantee` |
| Exact maximin over randomized challengers | `maximin` |
| `t = 0` nominal asymmetric recovery | `balance_zero`, `upside_zero`, `upside_zero_profit`, `upside_zero_avalue` |
| `t = 1` baseline optimality | `upside_one`, `apenalty_nonneg`, `guarantee_one_nonpos`, `baseline_protects`, `maximin_one` |
| Equal-cost scaling of the marginal model | `asaving_equal`, `balance_equal`, `upside_equal`, `maximin_equal` |
| Zero margin, zero/negative edge, ties | `balance_of_margin_zero`, `balance_nonpos_of_aedge_nonpos`, `term_zero_of_aedge_nonpos`, `switchRule_of_balance_nonpos`, `switchRule_of_balance_pos`, `switchRule_of_aedge_nonpos`, `switchRule_tie` |

## Derivation

Let

$$
\delta(x,y) = L(x,b(y)) - L(x,!(b y)), \qquad
a_y = \mathrm{aedge}(c_{01},c_{10},\mu,b,y) = \sum_x \mu(x,y)\delta(x,y),
$$

let `r_y = rate b q y = q(y, !(b y))` be the departure probability, let
`k_y = acost c01 c10 b y` be `c01` when `b(y) = false` and `c10` when
`b(y) = true`, and let `A_y = arate c01 c10 b q y = k_y r_y`.

1. The asymmetric edge is linear in the nominal mass array:

   $$
   \mathrm{aedge}(\nu,b,y)
   = (1-t)\,\mathrm{aedge}(\mu,b,y)
     + t\,m(y)\,\mathrm{acontrast}(b,y,\rho(y)),
   $$

   where `acontrast(b,y,σ) = ∑_x σ(x) δ(x,y)`. Summing with weight `r_y`
   gives the exact contaminated saving formula

   $$
   \mathrm{asaving}(\nu,b,q)
   = (1-t)\,\mathrm{asaving}(\mu,b,q)
     + t\sum_y m(y)\,r_y\,\mathrm{acontrast}(b,y,\rho(y)).
   $$

2. For a binary law `σ`, the conditional contrast is at least `-k_y`. If
   `b(y) = false`, it equals `c10 σ(true) - c01 σ(false)`, whose minimum
   `-c01 = -k_y` is attained at `σ = pointMass false`. If `b(y) = true`, it
   equals `c01 σ(false) - c10 σ(true)`, whose minimum `-c10 = -k_y` is
   attained at `σ = pointMass true`. Since `m(y) ≥ 0` and `r_y ∈ [0,1]`,
   choosing `ρ y = pointMass (b y)` at every report attains the worst saving

   $$
   W(q;t)
   = (1-t)\,\mathrm{asaving}(\mu,b,q)
     - t\sum_y m(y)\,\mathrm{arate}(c_{01},c_{10},b,q,y)
   = (1-t)\,\mathrm{asaving}(\mu,b,q) - t\,\mathrm{apenalty}.
   $$

   The charge is the weighted sum `∑_y m(y) k_y r_y`, not a maximum over
   reports.

3. Consequently `q` protects threshold `r` against every `ρ` exactly when

   $$
   r \le (1-t)\,\mathrm{asaving}(\mu,b,q) - t\,\mathrm{apenalty}.
   $$

4. Write the per-report net balance

   $$
   \mathrm{balance}(y)
   = (1-t)\,a_y - t\,m(y)\,k_y.
   $$

   Expanding the guarantee gives the exact identity

   $$
   (1-t)\,\mathrm{asaving}(\mu,b,q) - t\,\mathrm{apenalty}
   = \sum_y r_y\,\mathrm{balance}(y)
   \le \sum_y \max(\mathrm{balance}(y),0).
   $$

   The deterministic rule `switchRule` flips to `!(b y)` exactly when
   `t m(y) k_y < (1-t) a_y`, which is equivalent to `0 < balance(y)`, and keeps
   `b(y)` otherwise. Its departure rate is `1` where the balance is positive
   and `0` elsewhere, so its guarantee equals the clipped upside exactly.

5. Maximizing over all randomized binary kernels `q` attains
   `upside = ∑_y max(balance(y),0)`: the switching rule attains it, and every
   challenger's guarantee is bounded by it because each `r_y ∈ [0,1]`. Thus
   `maximin` proves the `IsGreatest` characterization of the protection set.

## Worked examples

`worked` in [SafeAsymmetricMarginalReportChecks.lean](SafeAsymmetricMarginalReportChecks.lean)
uses one report with mass `(1/4, 3/4)`, baseline `false`, costs `(1, 2)`, and
`t = 1/4`. The balance is `(3/4)(5/4) - (1/4)(1)(1) = 11/16`, so the rule
flips, the maximin upside is `11/16`, and the baseline-label contaminant
attains the same contaminated saving `11/16`.

`worked_two` uses two reports with margins `1/2` each, baseline `b(y) = y`,
costs `(1, 2)`, and `t = 1/4`. Only report `false` has positive balance
`1/16`; report `true` has balance `-23/32`. The weighted charge for the
switching rule is `apenalty = 1/2` while the peak `arate` is `1`, and the
worst saving and maximin value are both `1/16`.

## Recoveries and boundaries

- `t = 0`: `balance_zero` reduces `balance` to `aedge`; `upside_zero`,
  `upside_zero_profit`, and `upside_zero_avalue` identify the maximin with the
  nominal positive-edge sum, the two class profits, and
  `SafeAsymmetricReport.avalue` at zero contamination.
- `t = 1`: `upside_one` gives value `0` under nonnegative report margins;
  `apenalty_nonneg` and `guarantee_one_nonpos` show every challenger has
  nonpositive worst saving, while `baseline_protects` and `maximin_one` show
  keeping the baseline attains the optimum `0`.
- Equal costs `c01 = c10 = c > 0`: `asaving_equal`, `balance_equal`,
  `upside_equal`, and `maximin_equal` recover `c` times the
  `SafeMarginalReport` model. In particular the maximin value is
  `c * SafeMarginalReport.upside μ b t`.
- Zero margin `m(y) = 0`: `balance_of_margin_zero` removes the contamination
  charge at that report and leaves `(1-t) a_y`.
- Zero or negative edge `a_y ≤ 0`: under `0 ≤ t ≤ 1`, nonnegative margin, and
  positive costs, `balance_nonpos_of_aedge_nonpos` and
  `term_zero_of_aedge_nonpos` show the report contributes zero to the maximin
  and `switchRule_of_aedge_nonpos` keeps the baseline.
- Equality ties `t m(y) k_y = (1-t) a_y`: `switchRule_tie` shows
  `balance(y) = 0` and the deterministic rule keeps `b(y)`; the clipped term
  is zero. Any mixture at that report is also optimal at the tie.
- Zero or negative nominal arrays are outside the probabilistic reading; the
  explicit `0 ≤ margin μ y` hypothesis is kept in the lower-bound, protection,
  maximin, and boundary theorems that use it.

## Scope limits

The result assumes a finite report type, binary state and action, a
deterministic baseline, a single common budget `t`, report-independent costs
`c01, c10 > 0`, and a contaminant constrained to be report-marginal
proportional. It does not cover report-specific budgets or costs, arbitrary
joint replacement as in `SafeReport`/`SafeAsymmetricReport`, source-error
balls, unknown laws, or statistical estimation of `t`. The linear identities
allow real arrays; the probability interpretation and all inequalities assume
the stated margin and cost hypotheses. The maximin is over randomized binary
kernels, and the threshold is a finite worst-case model calculation rather
than a confidence level.

## Reproduction

From the repository root with the pinned Lean toolchain and shared Mathlib
cache, the following compiles the local import closure warning-free, builds the
new proof and check modules, and prints the axiom reports requested in the
check driver:

~~~bash
cd lean
tmp="$(mktemp -d)"
base="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$tmp:$base"
for m in BinaryObservation JointRiskMargins FiniteActions SelectiveReport \
  SwitchReport DriftReport SafeReport SafeMarginalReport SafeAsymmetricReport \
  SafeAsymmetricMarginalReport SafeAsymmetricMarginalReportChecks; do
  lake env lean -DwarningAsError=true -R ../specs/mathematical-foundations -o "$tmp/$m.olean" "../specs/mathematical-foundations/$m.lean"
done
lake env lean -DwarningAsError=true -R ../specs/mathematical-foundations ../specs/mathematical-foundations/SafeAsymmetricMarginalReportChecks.lean
~~~

Every new public theorem reports only `propext`, `Classical.choice`, and
`Quot.sound`. The independent exact integer checker is:

~~~bash
uv run python -IB specs/mathematical-foundations/check_safe_asymmetric_marginal_report.py
~~~

It enumerates two reports, binary states, 35 nominal count tables of total
four, four baselines, two equal and two unequal cost pairs, five quarter-step
budgets, 25 quarter-step challengers, and 25 quarter-step contaminant laws.
All 1,750,000 direct contaminated-table comparisons satisfy the exact formula
and the sharp lower bound; 70,000 attack checks and 140,000 protection
thresholds agree with the weighted-sum formula; 2,800 maximin games agree
with the clipped sum and its deterministic switch witness, with every baseline
guaranteeing `0`. Boundaries include 560 games each at `t = 0` and `t = 1`,
1,400 equal-cost games, 800 zero-margin report rows, 1,280 zero-edge rows,
2,160 negative-edge rows, 1,104 balance ties, and 912 positive-balance rows.
These counts describe the finite grid only.

The Markdown and Python hygiene checks are:

~~~bash
uv run python docs/md_hygiene.py --strict --include-root
uv run python docs/check_links.py --strict --include-root
uv run ruff check specs/mathematical-foundations/check_safe_asymmetric_marginal_report.py
uv run ruff format --check specs/mathematical-foundations/check_safe_asymmetric_marginal_report.py
uv run mypy specs/mathematical-foundations/check_safe_asymmetric_marginal_report.py
~~~
