# Finite report and decision program

How much is a second report worth when time, slots, or truth itself are
uncertain? This page maps a connected set of finite results about report
selection, report sufficiency, decision value, contamination, and observation
loss. Most results use a finite set equipped with a normalized law and a finite
kernel, sharing the probability foundation and decision-risk definitions in
[`src/fep_formal/formal/`](../../src/fep_formal/formal/). The report-sufficiency
characterization uses finite lists of report cells and nonnegative integer
weights; its stochastic extension uses finite integer-scaled channel rows. The
proofs and worked derivations live under
[`specs/mathematical-foundations/`](../../specs/mathematical-foundations/README.md).

Try the [offline finite report lab](../../specs/mathematical-foundations/report-lab.html)
for interactive versions of the safe override, capacity pricing, two-world
minimax lottery, source-error radius, marginal contamination, and asymmetric
mismatch costs. Its source and rebuild instructions are in the
[lab README](../../specs/mathematical-foundations/report-lab/README.md).

## Three evidence layers

| Layer | What it establishes | What it does not establish |
| --- | --- | --- |
| Lean theorems | The exact finite proposition stated in the named module under its listed hypotheses. The replay compiles proof and check drivers with warnings as errors and audits imported axioms. | Empirical truth, population behavior, or a stronger interpretation of the symbols. |
| Finite arithmetic | Independent Python integer or exact-rational programs and Node tests replay examples, small grids, and boundary cases. | A proof for arbitrary inputs; grid counts describe only the tested grid. |
| Explanatory lab | [`report-lab.html`](../../specs/mathematical-foundations/report-lab.html) evaluates six worked examples in local JavaScript with editable controls. | Proof evidence, coverage of the other topics, or high-precision certification. |

The report pages and checkers print finite-grid counts. This page does not
duplicate those changing totals; run the commands in each section or in the
[replay guide](../../specs/mathematical-foundations/replay/README.md) for the
current output.

## Program map

| Question | Report and derivation | Lean owner | Independent check |
| --- | --- | --- | --- |
| Which reports fit a hard cap? | [Hard capacity](../../specs/mathematical-foundations/capacity-report.md) | [CapacityReport.lean](../../specs/mathematical-foundations/CapacityReport.lean) | [check_capacity_report.py](../../specs/mathematical-foundations/check_capacity_report.py) |
| What if two shared conditions compete? | [Two operating conditions](../../specs/mathematical-foundations/mixture-report.md) | [MixtureReport.lean](../../specs/mathematical-foundations/MixtureReport.lean) | [check_mixture_report.py](../../specs/mathematical-foundations/check_mixture_report.py) |
| Can shared uncertainty force more draws? | [Finite shared uncertainty](../../specs/mathematical-foundations/simplex-report.md) | [SimplexReport.lean](../../specs/mathematical-foundations/SimplexReport.lean) | [check_simplex_report.py](../../specs/mathematical-foundations/check_simplex_report.py) |
| What does changing an action buy? | [Switching after a second report](../../specs/mathematical-foundations/switch-report.md) | [SwitchReport.lean](../../specs/mathematical-foundations/SwitchReport.lean) | [check_switch_report.py](../../specs/mathematical-foundations/check_switch_report.py) |
| How much contamination is safe? | [Randomized rules under drift](../../specs/mathematical-foundations/drift-report.md) | [DriftReport.lean](../../specs/mathematical-foundations/DriftReport.lean) | [check_drift_report.py](../../specs/mathematical-foundations/check_drift_report.py) |
| When may a baseline be overridden? | [Safe binary decisions](../../specs/mathematical-foundations/safe-report.md) | [SafeReport.lean](../../specs/mathematical-foundations/SafeReport.lean) | [check_safe_report.py](../../specs/mathematical-foundations/check_safe_report.py) |
| What if contamination preserves the report marginal? | [Fixed-report-marginal contamination](../../specs/mathematical-foundations/safe-marginal-report.md) | [SafeMarginalReport.lean](../../specs/mathematical-foundations/SafeMarginalReport.lean) | [check_safe_marginal_report.py](../../specs/mathematical-foundations/check_safe_marginal_report.py) |
| What if false positives and false negatives cost differently? | [Asymmetric mismatch costs](../../specs/mathematical-foundations/safe-asymmetric-report.md) | [SafeAsymmetricReport.lean](../../specs/mathematical-foundations/SafeAsymmetricReport.lean) | [check_safe_asymmetric_report.py](../../specs/mathematical-foundations/check_safe_asymmetric_report.py) |
| What if asymmetric costs meet report-marginal contamination? | [Asymmetric costs under marginal contamination](../../specs/mathematical-foundations/safe-asymmetric-marginal-report.md) | [SafeAsymmetricMarginalReport.lean](../../specs/mathematical-foundations/SafeAsymmetricMarginalReport.lean) | [check_safe_asymmetric_marginal_report.py](../../specs/mathematical-foundations/check_safe_asymmetric_marginal_report.py) |
| What if the source law is uncertain? | [Source error and replacement](../../specs/mathematical-foundations/radius-report.md) | [RadiusReport.lean](../../specs/mathematical-foundations/RadiusReport.lean) | [check_radius_report.py](../../specs/mathematical-foundations/check_radius_report.py) |
| What is lost by reporting? | [Observation loss and policy choice](../../specs/mathematical-foundations/observation-loss.md) | [ObservationLoss.lean](../../specs/mathematical-foundations/ObservationLoss.lean) | [test-observation-loss.mjs](../../specs/mathematical-foundations/test-observation-loss.mjs) |
| When does reporting preserve policy selection? | [Lossless report selection](../../specs/mathematical-foundations/report-selection.md) | [ReportSelection.lean](../../specs/mathematical-foundations/ReportSelection.lean) | [ReportSelectionChecks.lean](../../specs/mathematical-foundations/ReportSelectionChecks.lean) |
| When does a finite report preserve a policy score? | [Report sufficiency](../../specs/mathematical-foundations/report-sufficiency.md) | [ReportSufficiency.lean](../../specs/mathematical-foundations/ReportSufficiency.lean) | [ReportSufficiencyChecks.lean](../../specs/mathematical-foundations/ReportSufficiencyChecks.lean) |
| When does a rational stochastic report preserve a score? | [Stochastic report sufficiency](../../specs/mathematical-foundations/stochastic-report-sufficiency.md) | [StochasticReport.lean](../../specs/mathematical-foundations/StochasticReport.lean) | [StochasticReportChecks.lean](../../specs/mathematical-foundations/StochasticReportChecks.lean) |
| What happens when rational stochastic reports compose? | [Stochastic report composition](../../specs/mathematical-foundations/stochastic-report-composition.md) | [StochasticComposition.lean](../../specs/mathematical-foundations/StochasticComposition.lean) | [StochasticCompositionChecks.lean](../../specs/mathematical-foundations/StochasticCompositionChecks.lean) |

The [finite recovery and feedback links](#finite-recovery-and-feedback-links)
connect the same primitives to reconstruction tests, adaptive simulation, and
replanning.

## Commands and evidence boundary

From the repository root with the locked Python environment prepared, run any
individual check named below. For Lean checks, first prepare the pinned Lake
workspace and Mathlib cache as described in the [Lean 4 workspace](lean4.md)
and [replay guide](../../specs/mathematical-foundations/replay/README.md).

```bash
# Lean proofs, axioms, and all capacity/robustness arithmetic checks
bash specs/mathematical-foundations/verify_decision_policy.sh \
  --group capacity --group robustness --all

# Finite recovery and feedback group
bash specs/mathematical-foundations/verify_decision_policy.sh --group feedback --all

# Observation-loss build and Node check
(cd lean && lake env lean -DwarningAsError=true \
  ../specs/mathematical-foundations/ObservationLoss.lean)
node --test specs/mathematical-foundations/test-observation-loss.mjs

# Rebuild-guard the lab and run its tests
node specs/mathematical-foundations/report-lab/build.mjs --check
node --test specs/mathematical-foundations/report-lab/test.mjs
```

The replay compiles the selected proof and check modules against the pinned
Lean/Mathlib environment, rejects warnings, and reports the axioms used by
each audited declaration. Allowed axioms are propositional extensionality,
classical choice, and quotient soundness. Lean establishes the stated finite
theorem, the exact arithmetic checkers test separate small instances, and
the lab illustrates six examples. None of them validates a sampling model,
estimates a contamination or error radius, or identifies a causal mechanism.

## Hard capacity

**Question.** After a whole batch of free reports is observed, which subset of
at most `k` paid reports should be bought when each has a known conditional net
saving?

**Finite model and quantities.** A finite offer type `I`, a capacity `k : ℕ`,
and conditional scores `v : I → ℝ` with fees already subtracted. The
fractional relaxation is `Feasible k q`: `0 ≤ q i ≤ 1` and `∑ i, q i ≤ k`.
Payoff is `payoff v q = ∑ i, q i * v i`. For any nonnegative price `t`, the
upper bound is `bound v k t = k*t + ∑ i, max 0 (v i - t)`. The module also
handles a finite family of batches with a common price through `meanUse`,
`meanPayoff`, and the conditional score `net loss p K c y` extended by zero on
impossible free reports.

**Main Lean declarations.** Namespace `FEP.CapacityReport` in
[CapacityReport.lean](../../specs/mathematical-foundations/CapacityReport.lean):
`gap`, `weak`, `tight_iff`, `choose_sum`, `feasible_choose`,
`attainment_price`, `attainment`, `duality`, `support`, `diminishing`,
`mean_bound`, `common_iff`, `net_joint`, and `net_shift`. The two-batch example
is proved in `CapacityReportChecks` through `hard_maximum`, `pooled_maximum`,
`overspend`, and `tie`.

**Sharp witness and boundary.** The gap identity `gap` splits
`bound v k t - payoff v q` into the capacity slack term plus nonnegative
per-offer mismatches; `tight_iff` lists equality conditions. A supporting
price can be chosen at zero or at a positive score, and `attainment_price`
covers an empty batch, zero capacity, slack capacity, and ties. The worked
two-batch example shows a pooled rule can spend both slots on the same batch:
a hard cap can strictly reduce the saved value. `diminishing` gives the
marginal-capacity inequality for a feasible chain of capacities.

**Check.** `uv run python -IB specs/mathematical-foundations/check_capacity_report.py`
exhaustively enumerates small batches, fractional inclusion vectors, prices,
and two-batch pooled comparisons with integer arithmetic. The finite report
lab offers three editable scores and capacity `k` as an explanatory view.

**Scope limits.** Scores are conditional on the already observed batch, and
no spillovers or cross-case decision improvements are modeled. The `common_iff`
statement assumes every batch is hard feasible and connects mean payoff with
a single common price; attainment for arbitrary mean-capacity rules that may
overspend on individual batches is not claimed. Finite-grid counts are not
population proportions.

## Two-condition minimax lotteries

**Question.** If a single unknown shared condition selects one of two gain
vectors, can a lottery over two cap-feasible subsets attain minimax regret?

**Finite model and quantities.** Finite offer type `I`, capacity `k`, and two
gain vectors `a b : I → ℝ`. `mix p a b` is their linear blend;
`regret v q x = payoff v x - payoff v q` compares a rival feasible vector `x`
with plan `q`. `Covers k a b q r` requires regret at most `r` for every blend
weight in `[0,1]` and every feasible rival. The certificate combines endpoint
prices `ta`, `tb` with an adversarial mixture weight `z` and a shared price
`d` through `guarantee`.

**Main Lean declarations.** Namespace `FEP.MixtureReport` in
[MixtureReport.lean](../../specs/mathematical-foundations/MixtureReport.lean):
`payoff_mix`, `mix_payoff`, `regret_mix`, `mix_regret`, `feasible_mix`,
`endpoints`, `upper`, `lower`, `certified`, `balance_mem`, `pure`, `cross`,
`finite_pair`, and `attainment_two`. The opening example's optimality,
uniqueness of inclusion probabilities, and dominance over deterministic rules
are checked in `MixtureReportChecks` as `optimal`, `necessary`, `unique`, and
`deterministic`.

**Sharp witness and boundary.** With gains `a = (1,0)` and `b = (0,1/2)` on two
offers and `k = 1`, the lottery placing probability `2/3` on the first subset
equalizes both regrets at `1/3`; no deterministic subset attains that value,
and the optimal inclusion probabilities are unique. The proof enumerates pure
subsets and equalizing pairs, proves the lower and upper constraints share a
common adversarial weight, and prices one blended vector with the hard-cap
theorem. Empty offer sets, zero capacity, signed gains, slack capacity, and
ties are included.

**Check.** `uv run python -IB specs/mathematical-foundations/check_mixture_report.py`
uses exact rationals to compare primal regret, the pair construction, and a
dual scan over blended-score breakpoints on ordered small lists. The finite
report lab plots both world regrets against the lottery probability.

**Scope limits.** Only two endpoint gain vectors and their linear blend are
covered. Blending generative probability laws need not interpolate optimal
conditional gains or terminal actions linearly; any adaptation of actions to
the condition needs separate justification. The condition is fixed before the
private random draw, and the comparator may react to the realized gain vector
only when comparing against `Covers`. For a finite family of worlds, use the
simplex result below.

## Simplex and shared uncertainty

**Question.** With any finite nonempty family of possible gain vectors, do
matching minimax certificates exist, and how many lottery draws can an
adversary force?

**Finite model and quantities.** Finite offer type `I`, finite nonempty world
type `W`, capacity `k`, and gain table `A : W → I → ℝ`. `weights W` is the
probability simplex on `W`, and `blend z A` takes one common weight vector
across all offers. `Covers k A q r` requires regret at most `r` for every
blended vector and every feasible rival. A plan is a lottery `p` over feasible
subsets, with inclusion vector `plan k p` (`choices I k`). `guarantee` uses a
world distribution `z`, rival choices `u w`, and one shared price `d` for the
blended gain vector.

**Main Lean declarations.** Namespace `FEP.SimplexReport` in
[SimplexReport.lean](../../specs/mathematical-foundations/SimplexReport.lean):
`single_weight`, `mean_le`, `payoff_blend`, `blend_payoff`, `feasible_blend`,
`feasible_plan`, `endpoints`, `upper`, `lower`, `gap`, `active`, `certified`,
`saddle`, `attainment`, and `minimax`. The sharp family is in
`SimplexReportChecks` as `optimal`, `necessary`, `unique`, `insufficient`,
`three`, and `two_insufficient`.

**Sharp witness and boundary.** Let `m` worlds reward only their own offer by
one unit and let `k = 1`. Any feasible inclusion vector has some coordinate at
most `1/m`, so worst regret is at least `1 - 1/m`; the uniform lottery attains
it, is the unique optimal inclusion vector, and every optimal lottery needs
`m` positive-probability draws. In the three-world case, `two_insufficient`
proves that even the best two-draw lottery falls strictly short of the
three-draw optimum. Thus the two-world construction has no fixed support bound
as the number of worlds grows.

**Check.** `uv run python -IB specs/mathematical-foundations/check_simplex_report.py`
searches pure draws, pairs, and three-draw equalizers and independently
certifies a dual over score-tie vertices of the world-weight triangle on a
finite small grid.

**Scope limits.** Gains are assumed to mix linearly with one common weight
vector; the comparator knows the realized vector but the observer's draw is
private. The existence proof is noncomputable and rests on a finite saddle
point and hard-cap attainment; it supplies no general efficient algorithm and
no uniform upper bound on support size.

## Switching and localized transfer

**Question.** When a second report changes the chosen action, how does the
signed saving change, and how much can a change of joint law alter that value?

**Finite model and quantities.** Finite state, report, and action types
`X, Y, A`, a loss `loss : X → A → ℝ`, and joint mass tables `μ` and `ν` on
`X × Y`. For deterministic rules `a b : Y → A`,
`gain loss μ a b = risk loss μ a - risk loss μ b` is the signed saving.
`disagreement μ ν a b` sums `|ν x y - μ x y|` only on cells where the two rules
choose different actions (unhalved). In the joint-report section, the coarse
report `Y` is observed alone or the pair `(Y,Z)` is observed, giving Bayes
risks and incremental value `increment loss p L`.

**Main Lean declarations.** Namespace `FEP.SwitchReport` in
[SwitchReport.lean](../../specs/mathematical-foundations/SwitchReport.lean):
`gain_eq`, `shift`, `localized`, `transfer`, `exists_bayes`, `risk_lower`,
`bayes_risk`, `bayes_gain`, `gain_positive_iff`, `reuse`, `lift_risk`,
`refinement`, `increment_nonneg`, `sandwich`, and `value_transfer`. The parity
example and sharp constants are `marginals`, `complementary`, `increment_eq`,
`optimal`, `sharp`, and `harmful` in `SwitchReportChecks`.

**Sharp witness and boundary.** Start with a fair hidden bit and two uninformative
fair bits, each independent of the state and each other. Either bit alone
leaves error at `1/2`; together their parity reveals the state exactly, raising
the incremental value from `0` to `1/2`. The rule that outputs the opposite of
parity instead has error `1`, showing that a specific policy change can be
harmful. The transfer bound is attained here: both joint laws differ on every
cell, but only odd-parity cells have disagreeing actions, the localized mass
distance is `1/2`, and with range `M = 1` the upper bound is sharp. The
`sandwich` inequalities relate the value change under a new joint law to
cross-pairings of old and new optimal rules.

**Check.** `uv run python -IB specs/mathematical-foundations/check_switch_report.py`
enumerates integer joint tables, all coarse and fine policy pairs, and exact
optimized transfer comparisons for two loss tables, including a loss with
asymmetric action ranges.

**Scope limits.** The general transfer statements assume a common loss
function and an explicit bound on action contrasts; the optimal-value version
requires joint laws (or bounds on their discrepancies), not marginal report
quality alone. `harmful` shows signed savings carry no automatic sign. The
fixed-rule and optimal-rule bounds are distinct and should not be conflated.

## Randomized rules under drift

**Question.** Under a known source joint law, how much worst-case regret can a
possibly randomized decision tolerate when a fraction of the population is
replaced by an arbitrary joint law and a rival reoptimizes?

**Finite model and quantities.** Finite state, report, and action types with
action kernels `p q : Y → A` (randomized rules), a loss `loss : X → A → ℝ`,
source joint mass `μ`, and contaminating law `ξ` on `X × Y`. At report `y`,
`tv p q y = (1/2) * ∑ a, |p y a - q y a|`; the gain contrast is
`contrast p q (loss x) y`. `charge` sums changed joint mass weighted by action
total variation, and `marginCharge` allows state-dependent loss ranges.
Contamination is `contaminate μ t ξ = (1-t) μ + t ξ`.

**Main Lean declarations.** Namespace `FEP.DriftReport` in
[DriftReport.lean](../../specs/mathematical-foundations/DriftReport.lean):
`tv_zero_iff`, `tv_bound`, `center`, `variation`, `attains`, `realized`,
`transfer`, `hard_gain`, `hard_tv`, `hard_charge`, `localized`, `excess_eq`,
`gain_excess`, `excess_transfer`, `margin_eq`, `affine`, `against_atom`,
`upper`, `witness`, `robust_iff`, and `worst`. The worked examples are `sharp`,
`scores`, and `exact_budget` in `DriftReportChecks`.

**Sharp witness and boundary.** With one uninformative report and hidden state
true with probability `1/4`, always predicting false is Bayes optimal with a
regret margin. After replacing fraction `t` of the joint law, the original
decision's exact worst regret is `max 0, (3t - 1)/2`, with threshold `t = 1/3`;
`exact_budget` verifies the piecewise formula. For a fixed source, rule, and
fraction, `worst` shows that an optimal contaminating law can concentrate on a
single state-report cell, with a rival overridden only at that report, while
using a source Bayes action elsewhere. Thus the infinite family of
contaminating laws and randomized rivals reduces to the finite maximum of
`score` over `(x, y, a)` (`robust_iff`).

**Check.** `uv run python -IB specs/mathematical-foundations/check_drift_report.py`
compares direct target risk across all deterministic rivals and point-mass
contaminants with the finite-score formula, checks randomized transfer
comparisons, and verifies the discrete action-TV bounds on small integer grids.

**Scope limits.** The model assumes the source joint law and contamination
fraction are known and externally specified; it does not estimate either from
a sample. The contamination law may change state and report marginals and
their dependence, so restricting a marginal would change the problem. The
state-dependent range bound is a sufficient localized certificate, not an
empirical calibration.

## Safe baseline override

**Question.** When may a possibly randomized challenger safely replace a fixed
deterministic binary baseline under one common replacement budget?

**Finite model and quantities.** Binary state `Bool`, nonempty finite report
type `Y`, nominal joint array `μ : Bool → Y → ℝ` (interpreted as a law when
nonnegative and summing to one), deterministic baseline `b : Y → Bool`, and
challenger kernel `q : FiniteKernel Y Bool` using zero-one mismatch loss
`err`. Define `edge μ b y = μ (!(b y), y) - μ (b y, y)`, `upside μ b =
∑ y, max (edge μ b y) 0`, and `rate b q y = q y (!(b y))`. The signed nominal
saving is `saving μ b q = ∑ y, rate b q y * edge μ b y`.

**Main Lean declarations.** Namespace `FEP.SafeReport` in
[SafeReport.lean](../../specs/mathematical-foundations/SafeReport.lean):
`rate_mem`, `contrast_eq`, `saving_eq`, `upside_nonneg`, `keep`, `revise_eq`,
`ceiling`, `lower`, `attack`, `protects_iff`, `worst`, `hard_iff`,
`break_even`, `scaled_upper`, `strict_hold`, `temper_rate`, `temper_eq`,
`temper_iff`, and `maximin`. The two-report example and boundary are `law`,
`single`, `both`, `threshold`, and `boundary` in `SafeReportChecks`.

**Sharp witness and boundary.** For any challenger, `worst` gives exact worst
saving `(1 - t) * saving μ b q - t * max_y rate b q y`: an adversary can place
the entire replacement mass on the largest departing report paired with a
baseline-correct state. `protects_iff` turns protection into this single
peak-rate test. Every nonempty deterministic change pays the same subtraction
`t` (`hard_iff`), and `maximin` proves the greatest guaranteed improvement over
all randomized challengers is `max 0, ((1 - t) * upside μ b - t)`. The break-even
budget is `t = G / (1 + G)` with `G = upside μ b` (`break_even`). Below it the
profitable reversal is strictly positive; at equality with a profitable row,
tempering all profitable rows at one common probability guarantees zero
(`temper_iff`); above it `strict_hold` forces every departure rate to vanish.
In the worked example both reports are `3/4` true, so `G = 1/2`. At `t = 1/4`,
either single switch has worst saving `-1/16` while switching both guarantees
`1/8`: two individually unsafe switches pool safely because the adversary
spends the budget only once.

**Check.** `uv run python -IB specs/mathematical-foundations/check_safe_report.py`
directly scores joint tables, baselines, quarter-step budgets, randomized
challengers, and contaminating laws against the finite formula and maxmin
characterization. The report lab explains the same formula with sliders for
budget and two report edges.

**Scope limits.** The replacement budget is a single common fraction of the
entire joint law, and the baseline is fixed before the adversary acts. Separate
per-report budgets, uncertain nominal estimates, asymmetric costs, and
contamination constrained by a report marginal require different arguments.
The threshold is an exact worst-case model calculation, not a confidence
level or statistical test.

## Fixed-report-marginal contamination

**Question.** What changes when the contaminant must preserve the nominal
report marginal instead of spending one common budget across the whole joint
law?

**Finite model and quantities.** Binary state, finite report type `Y`, nominal
joint mass array `μ : Bool → Y → ℝ`, baseline `b`, challenger kernel
`q : FiniteKernel Y Bool`, and budget `t ∈ [0,1]`. The report margin is
`margin μ y = μ(false, y) + μ(true, y)`. For a family of contaminant laws
`ρ : Y → FiniteLaw Bool`, the marginal contaminant is
`marginal μ t ρ x y = (1 - t) * μ x y + t * margin μ y * (ρ y).mass x`, and
`penalty μ b q = ∑ y, margin μ y * rate b q y`.

**Main Lean declarations.** Namespace `FEP.SafeMarginalReport` in
[SafeMarginalReport.lean](../../specs/mathematical-foundations/SafeMarginalReport.lean):
`saving_marginal`, `saving_marginal_attack`, `saving_marginal_lower`,
`protects`, `protects_iff`, `guarantee_eq`, `guarantee_le_upside`,
`switch_rate`, `switch_guarantee`, and `maximin`, with the per-report
`balance`, clipped `upside`, and deterministic `switchRule`. The worked
one-report example at budget `1/4` is `worked` in `SafeMarginalReportChecks`.

**Sharp witness and boundary.** `saving_marginal` expands the contaminated
saving as the retained nominal saving plus a report-marginal-weighted term
from each `ρ y`. Because the within-report difference is at least `-1` and is
attained by putting all contaminant mass on the baseline label, `baselineLaw`
achieves the worst saving
`(1 - t) * saving μ b q - t * penalty μ b q` (`saving_marginal_attack`,
`saving_marginal_lower`). `protects_iff` reduces protection against every
contaminant family to that single inequality. Rewriting it with
`balance μ b t y = (1 - t) * edge μ b y - t * margin μ y` gives the exact
maximin `∑ y, max (balance μ b t y) 0`, attained by switching where the net
edge is strictly positive and keeping the baseline on ties (`maximin`,
`switch_guarantee`). At `t = 0` this recovers `SafeReport`; at `t = 1` keeping
the baseline is optimal; zero-margin reports and nonpositive edges contribute
zero. With one report of nominal true chance `3/4`, the maximin at `t = 1/4`
is `1/8`.

**Check.** `uv run python -IB specs/mathematical-foundations/check_safe_marginal_report.py`
enumerates joint tables, baselines, challengers, contaminant families, and
quarter-step budgets with integer arithmetic, comparing the exact formula,
lower bound, maximin clipped sum, and deterministic witness directly.

**Scope limits.** The contaminant is constrained to be report-marginal
proportional at each report, so this is neither arbitrary joint replacement
nor a source-error radius. Real-valued mass arrays are allowed by the linear
identities; nonnegative report margins are an explicit hypothesis for the
inequalities and maximin. The result is a finite worst-case model calculation.

## Asymmetric mismatch costs

**Question.** How do the worst replacement, break-even threshold, and optimal
challenger change when one binary error costs more than the other?

**Finite model and quantities.** Binary state and action, finite nonempty
report type `Y`, deterministic baseline `b`, and randomized challenger
`q : FiniteKernel Y Bool`. The mismatch costs are `c01 = L(false, true) > 0`
and `c10 = L(true, false) > 0`, with zero correct cost and `aloss`. At report
`y`, `aedge c01 c10 μ b y = ∑ x, μ x y * (aloss x (b y) - aloss x (!(b y)))`,
and the baseline-class charge is `acost c01 c10 b y = c10` if `b y = true`
and `c01` otherwise. The weighted departure is
`arate c01 c10 b q y = acost c01 c10 b y * rate b q y`. Define the positive
class profits `profit c01 c10 a = ∑ y, if b y = a then max (aedge y) 0 else 0`.

**Main Lean declarations.** Namespace `FEP.SafeAsymmetricReport` in
[SafeAsymmetricReport.lean](../../specs/mathematical-foundations/SafeAsymmetricReport.lean):
`aedge_eq`, `asaving_eq`, `contrast_ge`, `lower`, `attack`, `worst`,
`peak_arate`, `aprotects_iff`, `profit_add`, `nominal_le`, `scalar_le`,
`probKernel`, `mKernel`, `protects_mKernel`, `protects_cand0`,
`protects_cand1`, `maximin`, and the equal-cost recovery `aloss_equal`,
`aedge_equal`, `arate_equal`, `asaving_equal`, `worst_equal`, `profit_equal`,
and `avalue_equal`. The worked one-report example is `worked` in
`SafeAsymmetricReportChecks`.

**Sharp witness and boundary.** For every fixed challenger, `worst` and
`aprotects_iff` give the exact worst saving
`(1 - t) * asaving ε μ b q - t * max_y arate ε b q y`: an adversary places the
replacement mass at the weighted peak report together with the state where
the baseline is correct. Maximizing over challengers reduces to the concave
one-dimensional profile in the weighted peak `m`, whose breakpoints are the
two costs. `maximin` proves the closed-form value `max 0 (cand0) (cand1)` with
`cand0 = (1 - t)(P0 + min 1 (c01/c10) P1) - t c01` and the symmetric `cand1`,
where `P0` and `P1` are positive edges grouped by baseline action. It is
attained by the baseline or one of the structured mixed kernels `mKernel` at
`m = c01` or `m = c10`. At `t = 0` the value is the nominal positive-edge sum;
at `t = 1` only the baseline is optimal; equal costs `c01 = c10 = c > 0`
recover `c` times the `SafeReport` value.

**Check.** `uv run python -IB specs/mathematical-foundations/check_safe_asymmetric_report.py`
directly computes integer risks over joint source tables, baselines, cost
pairs, budgets, randomized challengers, and finite replacement tables,
comparing the exact worst formula, discrete maximin, structured witnesses,
and equal-cost/unequal-cost sign changes.

**Scope limits.** The result assumes a finite nonempty report space, binary
state and action, deterministic baseline, known nominal law, one common
contamination budget, and report-independent asymmetric costs `c01, c10 > 0`.
It does not cover report-specific budgets, fixed report marginals, unknown
source laws, report-dependent costs, or estimating `t`.

## Asymmetric costs under marginal contamination

**Question.** What happens when asymmetric binary mismatch costs are combined
with contamination that preserves the nominal report marginal?

**Finite model and quantities.** Binary state and action, finite report type
`Y`, nominal mass array `μ : Bool → Y → ℝ`, fixed deterministic baseline `b`,
challenger `q : FiniteKernel Y Bool`, budget `t ∈ [0,1]`, and costs
`c01, c10 > 0`. The report margin is `margin μ y = μ(false, y) + μ(true, y)`,
and the marginal contaminant is
`marginal μ t ρ x y = (1 - t) * μ x y + t * margin μ y * (ρ y).mass x` for a
family `ρ : Y → FiniteLaw Bool`. The weighted report charge is
`apenalty c01 c10 μ b q = ∑ y, margin μ y * arate c01 c10 b q y`, and the
within-report contrast is
`acontrast c01 c10 b y σ = ∑ x, σ.mass x * (aloss x (b y) - aloss x (!(b y)))`.

**Main Lean declarations.** Namespace `FEP.SafeAsymmetricMarginalReport` in
[SafeAsymmetricMarginalReport.lean](../../specs/mathematical-foundations/SafeAsymmetricMarginalReport.lean):
`acontrast_ge`, `acontrast_pointMass`, `aedge_marginal`, `asaving_marginal`,
`asaving_marginal_attack`, `asaving_marginal_lower`, `protects`, `protects_iff`,
`balance`, `upside`, `guarantee_eq`, `guarantee_le_upside`, `switchRule`,
`switch_rate`, `switch_guarantee`, and `maximin`, with recoveries
`balance_zero`, `upside_zero`, `upside_zero_profit`, `upside_zero_avalue`,
`upside_one`, `baseline_protects`, `maximin_one`, `asaving_equal`,
`balance_equal`, `upside_equal`, `maximin_equal`, and tie/zero-margin lemmas.
Two worked examples are `worked` and `worked_two` in
`SafeAsymmetricMarginalReportChecks`.

**Sharp witness and boundary.** `asaving_marginal` expands the contaminated
saving into the retained nominal asymmetric saving plus a report-margin-weighted
conditional contrast. `acontrast_ge` and `acontrast_pointMass` show the smallest
conditional contrast is `-acost`, attained by putting the contaminant at the
baseline label. Thus `asaving_marginal_attack` and `asaving_marginal_lower`
give the exact worst saving
`(1 - t) * asaving c01 c10 μ b q - t * apenalty c01 c10 μ b q`, a weighted sum
over reports rather than a peak. `protects_iff` reduces protection against
every `ρ` to this single inequality. With per-report balance
`balance y = (1 - t) * aedge y - t * margin y * acost y`, `maximin` proves the
exact value `∑ y, max (balance y) 0`, attained by switching where the balance
is strictly positive and keeping the baseline on ties (`switch_guarantee`). At
`t = 0` this recovers the nominal asymmetric upside (`upside_zero_avalue`), at
`t = 1` the baseline is optimal (`maximin_one`), and equal costs `c01 = c10 = c`
recover `c` times the `SafeMarginalReport` value (`maximin_equal`).

**Check.** `uv run python -IB specs/mathematical-foundations/check_safe_asymmetric_marginal_report.py`
uses exact integer arithmetic over two-report nominal tables, baselines, cost
pairs, budgets, challengers, and within-report contaminant laws, comparing the
exact formula, attack, protection threshold, clipped maximin, and switching
witness directly.

**Scope limits.** The result assumes a finite report type, binary state and
action, deterministic baseline, known nominal array, report-independent
positive costs, one common budget, and report-marginal-proportional
contamination. It does not cover report-specific budgets or costs, arbitrary
joint replacement, source-error balls, unknown laws, or estimating `t`.

## Source-error radius and replacement

**Question.** What if the nominal source law itself may be wrong within a
total-variation radius, and then a fraction of the resulting law may be
replaced?

**Finite model and quantities.** Binary state and finite report type `Y`, a
nominal law `μ` (`Law μ`: nonnegative cells summing to one),
`discrepancy μ ν = ∑ x y, |ν x y - μ x y|` (twice total variation), and
`Close μ ν ρ` meaning `Law ν` and `discrepancy μ ν ≤ 2ρ`. A challenger `q`
and baseline `b` must protect simultaneously over every source `v` with
`Close μ v ρ` and every replacement fraction `s ∈ [0,t]`; this is `uniform μ b
q ρ t r`. For a proposed final law `ν`, define
`deficit μ ν t = ∑ x y, max ((1 - t) * μ x y - ν x y, 0)`.

**Main Lean declarations.** Namespace `FEP.RadiusReport` in
[RadiusReport.lean](../../specs/mathematical-foundations/RadiusReport.lean):
`actual`, `unchanged`, `shift_legal`, `shift_size`, `shift_edge`,
`saving_bound`, `minimum_source`, `optimal_source`, `robust`,
`strictly_better`, `twice_deficit`, `required`, `project`, `realize`,
`possible_iff`, `least_radius`, and `outer`. The worked source and target laws,
boundary, and TV warning are `source_law`, `target_law`, `improvement`,
`no_strict`, `tv_insufficient`, `zero_cell`, and `full_replacement` in
`RadiusReportChecks`.

**Sharp witness and boundary.** `robust` proves the greatest uniform guarantee
over all randomized challengers is exactly
`max 0, ((1 - t) * (G - 2ρ) - t)` with `G = upside μ b`. `strictly_better`
characterizes positive improvement by `2ρ < G` and
`t < (G - 2ρ) / (1 + G - 2ρ)`. The lower bound is attained by a least-favorable
source that transports mass from baseline errors to baseline-correct cells
within each report, preserving every report frequency and reducing upside to
`max 0, (G - 2ρ)` (`minimum_source`, `optimal_source`). A target law `ν` is
attainable through radius `ρ` and replacement up to `t` exactly when
`deficit μ ν t ≤ (1 - t) * ρ` (`possible_iff`); `project` and `realize` construct
the source and contaminant, and for `t < 1` the least radius is
`deficit μ ν t / (1 - t)` (`least_radius`). The simpler necessary condition
`discrepancy μ ν ≤ 2 * (t + (1 - t) * ρ)` (`outer`) is not sufficient. With one
report and nominal chance `3/4` of true, `G = 1/2`; at `ρ = 1/8` and `t = 1/10`
the guarantee is `(9/10)(1/4) - 1/10 = 1/8`, and at `t = 1/5` it reaches zero.
A target concentrated on true passes the outer TV inequality even at `t = 1/2`
and `ρ = 1/8`, yet every unreplaced portion would already need radius `1/4`.

**Check.** `uv run python -IB specs/mathematical-foundations/check_radius_report.py`
directly compares risks across perturbed tables, challengers, replacement
fractions, and contaminating atoms, and independently searches retained
subtables to test the deficit membership rule and the false positives of the
outer TV test.

**Scope limits.** The radius `ρ` is a supplied bound, not an estimated
confidence region; estimating it needs sampling assumptions. The result covers
binary mismatch loss with one common replacement budget and an adversary free
to transport mass across labels within reports. It is not a population or
robust-statistics guarantee.

## Observation loss

**Question.** When a finite reporting channel sends hypotheses, path laws, or
generative-model outcomes and preferences through a lossy map, what exact
information is lost, and when does a Fisher check certify recovery?

**Finite model and quantities.** Finite sets `X, Y, Z, A`. Normalized laws
`p q : FiniteLaw X` satisfy relative support `Supports p q` when `p x ≠ 0`
implies `0 < q x`. A stochastic matrix `K : FiniteKernel X Y` induces output
laws `K.predictive p` and posterior rows. `lost p q K` is the expected
conditional KL between the two Bayesian reverse rows,
`D(p || q) - D(pK || qK)` under relative support. `Reconstructs p q K` means
some `R : FiniteKernel Y X` recovers both original laws through `K`. For a
generative model, `report M G` replaces the likelihood by `G.comp M.likelihood`
and preferences by `G.predictive M.preferences`. For score geometry,
`projected p K s` is the posterior mean of a score `s`, `residual` is its
weighted squared prediction error, and `energy` is its weighted second moment.

**Main Lean declarations.** Namespace `ObservationLoss` in
[ObservationLoss.lean](../../specs/mathematical-foundations/ObservationLoss.lean):
`lost_nonneg`, `balance`, `cascade`, `zero_iff`, `cascade_recovery`,
`hidden_symmetry`, `hidden_path_loss`, `risk_balance`, `efe_balance`,
`reported_choice_iff`, `epistemic_preserved`, `projected_mass`,
`projected_cascade`, `residual_nonneg`, `energy_balance`, `fisher_balance`,
`residual_zero_iff`, `ratio_mass`, `projected_ratio`, `kl_zero_iff_quadratic`,
`residual_center`, `fisher_preserved_iff`, `reported_fisher`, and
`fisher_iff_kl`.

**Sharp witness and boundary.** `balance` and `cascade` give lossless additivity
of KL loss across one channel or a composition; `zero_iff` and
`cascade_recovery` say the loss vanishes exactly when a single stochastic
decoder recovers both laws, and for a cascade exactly when each stage admits
its own recovery. On four uniform states, merging the first two and last two
states preserves the Fisher norm when moving toward `(3,3,1,1)/8` but loses
all distinguishing information when moving toward `(3,1,3,1)/8` for the same
channel and reference law: an arbitrary Fisher direction is not a certificate,
while `fisher_iff_kl` certifies the specific mixture direction at the reference
endpoint. For active inference, `efe_balance` decomposes the expected-free-energy
shift into risk reduction and ambiguity change; a deterministic binary report
can reverse a strict expected-free-energy ranking even with zero ambiguity.
`hidden_path_loss` shows a hidden coordinate symmetry can account for the full
path divergence. `epistemic_preserved` identifies preserved epistemic value
with experiment recovery on occupied states. The worked examples include a
fair independent report raising expected free energy by `log 2` through
ambiguity and a reflected five-step biased three-cycle with nonzero current
whose observed report law is unchanged.

**Check.** `node --test specs/mathematical-foundations/test-observation-loss.mjs`
replays supported sparse experiments for KL, Fisher, and reconstruction
agreement, checks the unrelated-direction counterexample, both policy-effect
examples, and the path reflection with integer likelihood-ratio comparisons
and floating-point scores. The Lean module compiles and reports its axiom
dependencies when checked with `lake env lean` as above.

**Scope limits.** The KL identities use natural logarithms and relative
support; without it, real-valued finite KL cannot represent infinite
divergence. The Fisher statements are finite algebraic score identities, not
infinite-dimensional differentiability claims, and a single direction tests
only that pair of laws. The path comparison concerns forward and aligned
reverse experiments with a separately specified physical reversal; it does
not assign a heat interpretation. A local report channel does not imply that a
quantized encoder of a continuous flow inherits its exponential decay rate.

## Lossless report selection

**Question.** When does a finite report preserve the policy comparisons and
selection of the original model?

**Finite model and assumptions.** `FEP.ReportSelection.LosslessReport M G`
requires full support of a finite generative model, preservation of every
policy's predicted outcome law and the preference law by the report kernel,
and a deterministic decoder recovering each policy's predicted state
experiment. The carrier and report kernel are finite throughout.

**Main Lean declarations.** Namespace `FEP.ReportSelection` in
[ReportSelection.lean](../../specs/mathematical-foundations/ReportSelection.lean):
`fullSupport_report_of_lossless`, `efe_report_eq`,
`report_preserves_efe_order`, `report_preserves_policy_posterior`, and
`report_preserves_selected_policy`.

**Sharp boundary.** A lossless report has zero distortion: preference change
vanishes because both outcome and preference laws are fixed, and information
loss vanishes because each state experiment is recoverable. Therefore expected
free energy, pairwise order, the Boltzmann posterior at every precision, and
every finite minimizer are preserved exactly. The companion
[policy distortion](../../specs/mathematical-foundations/policy-distortion.md)
guide supplies the lossy counterexample: preserving state decisions alone
does not preserve expected free energy or policy odds.

**Check.** [ReportSelectionChecks.lean](../../specs/mathematical-foundations/ReportSelectionChecks.lean)
requests the axioms of all five public theorems, and the module is part of the
`observations` replay group. The expected dependency set is `propext`,
`Classical.choice`, and `Quot.sound`, with no `sorryAx`.

**Scope limits.** The theorem is a finite exact preservation statement under
its explicit full-support, law-preservation, and recovery assumptions. The
[report-sufficiency characterization](#report-sufficiency) covers deterministic
finite report fibres with nonnegative integer weights and permits lossy cells
where the preference is measurable on each fibre; the
[stochastic report extension](#stochastic-report-sufficiency) covers finite
integer-scaled rational channels, and the
[composition extension](#stochastic-report-composition) covers aligned finite
channel composition, the tower property, deterministic no-rescue, and additive
discrepancy budgets. These results do not establish a stochastic-process limit
or change the repository's external registration or confirmation gates.

## Report sufficiency

**Question.** When does a deterministic finite report preserve every policy's
exact score for a preference function?

**Finite model and assumptions.** A `FiniteReport Y X` carries duplicate-free
report cells `reports : List X` and duplicate-free, pairwise-disjoint fibres
`fiber : X → List Y`, empty off `reports`. Policy weights `w : Y → Nat` and
preferences `s : Y → Nat`, `v : X → Nat` are nonnegative integers.
`originalScore` sums `w y * s y` over the reported fibres; `reportedScore`
aggregates policy weights within each fibre and multiplies by `v x`.

**Main Lean declarations.** Namespace `FEP.ReportSufficiency` in
[ReportSufficiency.lean](../../specs/mathematical-foundations/ReportSufficiency.lean):
`report_sufficiency`, `report_sufficiency_converse`,
`report_score_preservation_iff_measurable`, `report_measurable_score`,
`report_measurable_preserves_order`, `report_measurable_preserves_argmin`,
`constant_preference_preserved_by_lossy_report`,
`constant_report_cannot_preserve_nonconstant_preference`, and
`nonmeasurable_point_mass_counterexample`.

**Sharp boundary.** Exact score preservation for every nonnegative integer
weight function is equivalent to measurability of the preference on every
report fibre: `s y = v x` whenever `y ∈ fiber x`. A measurable preference
preserves every policy score, pairwise score order, and any selected finite
argmin with its global bound. The one-cell Boolean report with fibre
`[false, true]` preserves the constant preference `3` for every weight
function; no scalar preference on that cell preserves the nonconstant
preference `false ↦ 1, true ↦ 5` for every weight function. Thus a one-cell
lossy report witnesses that measurability is strictly weaker than injectivity,
and `nonmeasurable_point_mass_counterexample` records the failing score for a
point-mass weight.

**Check.** [ReportSufficiencyChecks.lean](../../specs/mathematical-foundations/ReportSufficiencyChecks.lean)
requests the axioms of all public theorem declarations, and the module belongs
to the `observations` replay group. The expected dependency set is `propext`
and `Quot.sound`, with no `Classical.choice` or `sorryAx`. From the repository
root with the pinned Lean workspace prepared, run:

```bash
bash specs/mathematical-foundations/verify_decision_policy.sh --group observations --list
bash specs/mathematical-foundations/verify_decision_policy.sh --group observations
```

**Scope limits.** The characterization concerns deterministic finite report
fibres and nonnegative integer weights with exact scores. It does not cover
normalized real-valued probability measures, real logarithms, or continuous
observation channels. The
[stochastic report-channel extension](#stochastic-report-sufficiency) treats
finite integer-scaled rational channels and their exact stability bounds, not
real-valued measures or continuous kernels. The
[lossless report selection](#lossless-report-selection) result handles
real-valued expected-free-energy preservation under full-support,
law-preservation, and recovery assumptions.

## Stochastic report sufficiency

**Question.** When does a finite integer-scaled stochastic report channel
preserve every policy's exact score, and how much can a pointwise discrepancy
move that score?

**Finite model and assumptions.** A `FiniteChannel Y X` supplies duplicate-free
finite outcome and report lists, nonnegative integer row weights
`channel : Y → X → Nat`, a positive denominator `scale`, and the row-sum
identity `∑ x, channel y x = scale` for every outcome. `conditionalScore`
computes the scaled report expectation at each outcome; `originalScore` and
`reportedScore` compare policy-weighted scaled scores, and `totalWeight` is
the policy-weight sum. Scores stay in exact natural-number units.

**Main Lean declarations.** Namespace `FEP.StochasticReport` in
[StochasticReport.lean](../../specs/mathematical-foundations/StochasticReport.lean):
`stochastic_report_sufficiency`,
`stochastic_report_sufficiency_converse`,
`stochastic_report_score_preservation_iff_conditional`,
`stochastic_constant_preference_preserved`,
`stochastic_originalScore_eq_scale_mul`,
`stochastic_channel_report_preserves_score`,
`stochastic_channel_report_preserves_order`,
`stochastic_channel_report_preserves_argmin`,
`stochastic_report_stability_bound`, `stochastic_report_stable_argmin`,
`stochastic_channel_preserves_nonconstant_preference`,
`stochastic_channel_has_nondeterministic_row`,
`uniform_channel_preserves_constant_preference`,
`stochastic_stability_bound_sharp_reverse`, and
`uniform_lossy_channel_boundary`.

**Sharp boundary.** Exact preservation for every nonnegative integer policy
weight is equivalent to the conditional-expectation identity
`conditionalScore r v y = r.scale * s y` at every outcome. The concrete
two-report channel `stochasticBoolFiniteChannel` has a genuinely
nondeterministic row and preserves a nonconstant preference for every policy.
The uniform channel preserves constant preferences but cannot preserve the
nonconstant preference `false ↦ 1, true ↦ 3`. Under
`natAbsDiff (conditionalScore r v y) (r.scale * s y) ≤ δ`, both score
directions move by at most `δ * totalWeight r w`, and an original strict argmin
margin larger than `2 * (δ * W)` survives under a uniform weight bound `W`;
the sharp equality witness shows the stability constant is attained.

**Check.** [StochasticReportChecks.lean](../../specs/mathematical-foundations/StochasticReportChecks.lean)
requests the axioms of all 15 public theorem declarations, and the module
belongs to the `observations` replay group. Every public theorem depends only
on `propext` and/or `Quot.sound`: `stochastic_originalScore_eq_scale_mul`
depends only on `propext`, and the concrete nondeterministic-row witness has no
axioms. No declaration may reach `Classical.choice` or `sorryAx`.

**Scope limits.** This is a finite-list, natural-number and rational-channel
result. It does not formalize normalized real-valued probability measures, real
expected free energy, continuous observation channels, or measure-theoretic
stochastic-kernel composition. The [composition extension](#stochastic-report-composition)
treats aligned finite integer-scaled channels only. It does not formalize
production Python refinement or a behavioral Axiom-of-Choice dependency, and
does not establish independent review or any external scientific-claim
promotion.

## Stochastic report composition

**Question.** What happens to conditional expectations, exact sufficiency, and
discrepancy bounds when two finite integer-scaled report channels are composed
along an aligned middle carrier?

**Finite model and assumptions.** For `r : FiniteChannel Y X` and
`g : FiniteChannel X Z` with `r.reports = g.outcomes`, the composite
`compose r g hmid : FiniteChannel Y Z` has the matrix product channel
`∑ x, r.channel y x * g.channel x z` and denominator `r.scale * g.scale`.
The same finite record lists, positive scales, and row-sum assumptions apply.

**Main Lean declarations.** Namespace `FEP.StochasticComposition` in
[StochasticComposition.lean](../../specs/mathematical-foundations/StochasticComposition.lean):
`natAbsDiff_le_iff`, `natAbsDiff_le_left`, `natAbsDiff_le_right`,
`natAbsDiff_triangle`, `natAbsDiff_mul_left_le`,
`conditionalScore_compose`, `compose_preserves_score`,
`compose_sufficiency_left_of_right`, `compose_sufficiency_iff`,
`identity_channel_preserves`, `identity_channel_sufficient`,
`deterministic_channel_preserves`,
`deterministic_postprocessing_cannot_rescue`, `compose_stability_bound`, and
`compose_score_stability_bound`.

**Sharp boundary.** `conditionalScore_compose` identifies the composite
conditional expectation as the upstream channel applied to the downstream
conditional score. Exact upstream and downstream preservation imply composite
score preservation. When the downstream channel already preserves `v` through
`u`, `compose_sufficiency_iff` proves the finite tower property: composite
sufficiency for `s` is equivalent to upstream sufficiency for `s`; equivalently,
sufficient stochastic post-processing cannot create sufficiency upstream.
Deterministic post-processing cannot rescue an insufficient upstream channel
through any pulled-back preference. Discrepancy bounds add as
`δg * r.scale + δr * g.scale` at every outcome, with the matching score-level
`totalWeight` bound. The module also proves identity and deterministic channel
preservation.

**Check.** [StochasticCompositionChecks.lean](../../specs/mathematical-foundations/StochasticCompositionChecks.lean)
requests the axioms of all 15 public theorem declarations, and the module
belongs to the `observations` replay group. Every theorem depends only on
`propext` and/or `Quot.sound`; the arithmetic helpers
`natAbsDiff_le_iff`, `natAbsDiff_le_left`, `natAbsDiff_le_right`, and
`natAbsDiff_mul_left_le` depend only on `propext`. No declaration reaches
`Classical.choice` or `sorryAx`.

**Scope limits.** This is finite integer-scaled channel composition with
exact natural-number arithmetic. It does not formalize normalized real-valued
probability measures, real expected free energy, continuous channels,
Blackwell order for arbitrary kernels, production Python refinement, or a
behavioral Axiom-of-Choice dependency. It does not establish independent review
or any external scientific-claim promotion.

## Finite recovery and feedback links

The report and decision modules feed two finite reconstruction programs that
also share the finite law/kernel carriers and the bounded-loss requirement
`loss ∈ [0,1]`.

| Link | Question and finite model | Main Lean declarations | Report and checker |
| --- | --- | --- | --- |
| Decision sufficiency | For a fixed finite prior `p`, sensor `K`, and garbling `G`, do at most `|X||Z|` two-action ticket decisions detect recovery of the report experiment? | `FEP.DecisionSufficiency.tests_iff_recovery`, `tests_iff_information`, `tests_iff_decisions`, `strict_loss_iff`, `row_bound`, `reconstruction_error`, `value_bound`, `test_bound` | [Decision sufficiency](../../specs/mathematical-foundations/decision-sufficiency.md), [check_decision_sufficiency.py](../../specs/mathematical-foundations/check_decision_sufficiency.py) |
| Adaptive feedback | Simulate a fixed finite-depth policy tree from reconstructed reports using a nominal filter; how do local decoder errors accumulate? | `FEP.AdaptiveRecovery.adaptive_bound`, `budget_eq_filter`, `budget_zero_iff`, `charge_zero_iff`, `exact_simulation`, `single` | [Adaptive recovery](../../specs/mathematical-foundations/adaptive-recovery.md), [check_adaptive_recovery.py](../../specs/mathematical-foundations/check_adaptive_recovery.py) |
| Selection then execution | If a plan is sampled once from an EFE policy posterior and then executed under a changed sensor and garbled reports, what bounds terminal risk? | `FEP.MixtureRecovery.overlap_bound`, `uniform_bound`, `select_then_run` | [Mixture recovery](../../specs/mathematical-foundations/mixture-recovery.md), [check_mixture_recovery.py](../../specs/mathematical-foundations/check_mixture_recovery.py) |
| Replanning | If both the original and replacement policies resample an action after every reconstructed report, what recursive overlap bound applies? | `FEP.Replanning.replanning_bound`, `bound_range`, `rollout` | [Online replanning](../../specs/mathematical-foundations/replanning.md), [check_replanning.py](../../specs/mathematical-foundations/check_replanning.py) |

The sharp feedback witnesses are built into these modules: erasing a fair bit
leaves a known bit untouched, a fair-bit reveal followed by erasure has a
strict loss, a reset transition can produce zero terminal discrepancy while
the local budget remains positive, and a nominally impossible output requires
the explicit fallback rule. The sufficiency tests are exact for a specified
garbling chain; they do not claim that dominance on binary problems alone
implies a garbling between arbitrary experiments. The feedback bounds apply
to fixed finite trees or finite horizons with bounded terminal losses; they do
not assert optimal policies across different preference alphabets, infinite
horizons, or unbounded log losses.

## Evidence index and open boundaries

The detailed derivations, worked arithmetic, and per-module declaration tables
remain owned by the linked report pages. The
[replay guide](../../specs/mathematical-foundations/replay/README.md) explains
how to select groups, record a replay receipt, and detect stale inputs. The
[finite report lab README](../../specs/mathematical-foundations/report-lab/README.md)
records its modules and their rebuild checks.

Across this program, the proofs establish finite statements under explicit
hypotheses; they do not supply empirical calibration, causal identification,
portability to infinite state spaces, or a universal decision rule. The
finite arithmetic checks are independent sanity checks on small rational or
integer grids, and the interactive lab is a visual and algebraic illustration
of six results only.



