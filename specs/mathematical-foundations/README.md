# Information, control and entropy in Lean

[Roadmap #338](https://github.com/ActiveInferenceInstitute/fep_formal/issues/338)
asks when a change of representation preserves information, how that information
changes a decision, and how much relative entropy it costs to change the law of
a process. The links below identify each issue, the source of its theorem,
an intermediate proof and two ways to test the statement. The
[kernel methods](../../docs/research/formal-kernel-methods.md) give the
derivations. The [finite decision guide](../finite-map-information/README.md)
describes the independent comparison modules and their checker.

## Start with a policy reversal

Download the [research workbench](research-workbench.html) and open it
offline. The first experiment changes the favored policy just by refining
the right half of an observation grid. Correct for bin width, carry the
grid into a loss calculation and see how much resolution a longer horizon
requires. The [walkthrough](workbench/README.md) explains the six experiments,
saved examples and searchable Lean sources.

For a quick check without Lean, run the following from the repository root
with the project Python interpreter on your path.

```bash
bash specs/mathematical-foundations/verify_decision_policy.sh --list
bash specs/mathematical-foundations/verify_decision_policy.sh --group resolution --numerical
```

## Decision extensions

| Question | Result and reproduction guide |
| --- | --- |
| When does greater control increase the value of sensing? | [Delayed evidence and authority](agency.md) derives a break-even information budget and compares tracking with a position subject to adverse impact. |
| When can incomplete records identify an optimal policy? | [Finite feedback](feedback/README.md) connects path regret to dropout, delayed evidence and repeated weak interventions. The [interactive study](feedback/figure.html) includes a retry where improved transmission can hide a policy difference. |
| How much reconstruction error can binary decisions miss? | [Geometric calibration](geometric-calibration.md) gives a universal lower bound and sharp factors 3 and 4 for two four-report geometries. |
| How many binary tests suffice, and how stable are they? | [Decision certificates](decision-certificates.md) verify exact minima and optimal margins against real-valued competitors. The [budget curve](decision-design/perturbed-line.md) shows what a fourth test can buy. |
| Does physical mixing erase accumulated decision error? | [Discounted control](discounted-control.md) bounds the infinite sum and exhibits persistent history error under total state reset. |
| What survives finer observations? | [Continuous observations](observation-limit.md) derive a volume correction, convergence rates and a nested interval model. The [resolution rule](resolution-to-return.md) carries the error through replanning to discounted loss. |
| When should a second report be bought? | [Selective purchase](selective-report.md) gives the exact advantage over a fixed schedule and certifies risk at a purchase budget. |
| What if several cases compete for limited slots? | [Hard capacity](capacity-report.md) gives a deterministic optimum, a finite price certificate and a strict loss from imposing a per-batch cap. |
| What if the gains depend on an unknown shared condition? | [Two operating conditions](mixture-report.md) shows why a lottery over at most two subsets attains minimax regret under a hard cap. |
| Can more worlds force larger lotteries? | [Finite shared uncertainty](simplex-report.md) gives matching prices for any finite family and examples requiring one draw per world. |
| When does changing actions help, and can the value transfer? | [Switching after a second report](switch-report.md) relates signed savings to changed actions and bounds the effect of changing the joint law. |
| When does reporting preserve policy selection? | [Lossless report selection](report-selection.md) proves that full support, preserved outcome and preference laws, and a recoverable state experiment preserve each policy's expected free energy, order, posterior and selected minimizer. |
| When does a finite report preserve every policy score? | [Report sufficiency](report-sufficiency.md) characterizes exact score preservation for every nonnegative integer weight function by preference measurability on each report fibre; measurable preferences preserve order and finite argmin, and a one-cell lossy report shows that measurability is strictly weaker than injectivity. |
| When does a rational stochastic report preserve a score, and how stable is it? | [Stochastic report sufficiency](stochastic-report-sufficiency.md) characterizes exact finite rational-channel score preservation by a conditional-expectation equation, supplies nondeterministic and uniform-lossy witnesses, and bounds score displacement and stable argmin margins under pointwise discrepancy. |
| What happens when stochastic report channels compose? | [Stochastic report composition](stochastic-report-composition.md) composes conditional expectations and sufficient channels, proves the finite tower property and deterministic no-rescue, and adds discrepancy budgets under aligned channel composition. |
| How much contamination can a decision tolerate? | [Randomized rules under drift](drift-report.md) derives an exact finite test for worst regret and a transfer bound weighted by action overlap. |
| When may we safely override a baseline? | [Safe binary decisions](safe-report.md) solves the maximin comparison against a fixed rule and shows how to pool individually unsafe switches. |
| What if contamination preserves the report marginal? | [Fixed-report-marginal contamination](safe-marginal-report.md) derives the exact saving formula and clipped per-report maximin under report-proportional replacement. |
| What if false positives and false negatives cost differently? | [Asymmetric mismatch costs](safe-asymmetric-report.md) proves the exact weighted-peak worst replacement and closed-form maximin with structured mixed optimizers. |
| What if asymmetric costs meet report-marginal contamination? | [Asymmetric costs under marginal contamination](safe-asymmetric-marginal-report.md) combines both extensions into a weighted-sum attack and clipped per-report maximin. |
| What if the source itself is uncertain? | [Source error and replacement](radius-report.md) gives the sharp two-budget value and an exact test for attainable final laws. |

Try the [finite report lab](report-lab.html) offline for six worked
calculations: a safe binary override under a common contamination budget,
hard capacity with a supporting price certificate, a two-world minimax
report lottery, source-error radius with replacement, fixed-report-marginal
contamination, and asymmetric mismatch costs. The lab names the
corresponding Lean files and can be rebuilt
and tested from the repository root with
`node specs/mathematical-foundations/report-lab/build.mjs` and
`node --test specs/mathematical-foundations/report-lab/test.mjs`.

Run `bash specs/mathematical-foundations/verify_decision_policy.sh` from
the repository root for the common Lean replay. The [replay guide](replay/README.md)
explains how to select proof groups, include independent arithmetic checks,
record a run and detect a stale result. The two square
examples have different state spaces and answer different questions.

## Finite tests and feedback

[Can finite decisions certify recovery?](decision-sufficiency.md) connects
[arbitrary finite actions](finite-actions.md) to information preservation
using at most one two-action comparison per state and output. The same
tests bound the value lost by approximate recovery. A [fixed family](fixed-posterior-tests.md)
can also be chosen before the second channel is known. Its size is
optimal for binary states. The [normalized midpoint tests](sharp-calibration.md)
attain the best possible uniform error coefficient even against all
binary tests. An [exact solver](decision-design/README.md)
compares count and robustness on small higher-dimensional examples. The
[feedback proof](adaptive-recovery.md) controls terminal risk for a simulated
policy at any finite depth. A [policy reversal](policy-distortion.md)
shows why preserving every state decision can still change the one-step
expected free energy and posterior policy odds. The
[lossless-report bridge](report-selection.md) proves the complementary
positive case: full support, preserved outcome and preference laws, and a
recoverable state experiment preserve every policy's expected free energy,
order, posterior and selected minimizer. The
[report-sufficiency characterization](report-sufficiency.md) covers
deterministic finite report fibres with nonnegative integer weights: exact
score preservation for every weight function holds exactly when the preference
is measurable on every fibre. A measurable preference preserves policy order
and any finite argmin, and a one-cell lossy report shows that measurability is
strictly weaker than injectivity. The
[stochastic report-channel extension](stochastic-report-sufficiency.md) keeps
integer-scaled rational weights, characterizes exact preservation by a
conditional-expectation equation at every outcome, and gives sharp
`δ * totalWeight` stability bounds. The
[stochastic composition theorem](stochastic-report-composition.md) aligns
channel carriers, composes sufficient channels, proves a finite tower property
with deterministic no-rescue, and adds discrepancy budgets as
`δg * r.scale + δr * g.scale`. The
[joint bound](mixture-recovery.md) controls the resulting change in
terminal risk when a sampled plan is then executed under feedback.
[Online replanning](replanning.md) lets each policy randomize again
after every action and report.
The [preference correction](preference-correction.md) restores policy
comparisons, establishes a minimax property and proves an obstruction
when no decoder exists. The [cascade identity](refinement-cascade.md)
computes how much a sequence of corrections adds to each policy score.

[Observation models, perturbations and estimator choice](continuity.md) separates
normalization, directed information on realized paths, a finite one-step
policy stability bound and covariance optimality under normal equations.

[What decision value survives a noisy report?](joint-risk-margins.md)
derives the exact saving for two actions under any finite prior and channel.
It identifies exactly which reports can be combined without losing value.

[What is one binary observation worth?](binary-observation.md) derives the
exact reduction in expected loss, the strict fee cutoff and an attained
bound for a fixed sensor with a fair prior and two actions.

[When can one preference change beat two fixed actions?](selector-margin.md)
proves an attained minimax formula for a state-dependent selector.
The [interactive sensor](selector-margin.html) shows why separately
optimizing preferences can predict a joint improvement that is impossible.

[Which preference budgets permit a strict win?](selector-budget/README.md)
characterizes the first tie, the eventual slope and the onset of a plateau.
[Two selectors with the same forecast](selector-budget/sensor.html) isolate
the expected ambiguity term in a concrete observation model.

[When does a hidden transition beat both fixed actions?](hidden-transition.md)
derives the weighted information gain, strict and weak comparisons, and the
exact range of shared logit changes that can produce a joint win.

[Three free energy functionals](energy-functionals.md) separates observed VFE, predictive EFE and generalized free energy. A constant sensor gives a strict counterexample to unrestricted substitution. The [interactive example](energy-lab.html) also shows why a perfect sensor gives a different optimum.

[Sharp preference bounds for noisy parity](preference-bounds.md) gives
the complete attainable interval for joint and separate report costs.
It proves distinct reversal thresholds with free and fixed preference
marginals and separates them at a ratio bound of 1.9.

[Preference thresholds at every noise level](variable-noise/README.md)
extends this comparison to every real flip probability. Use the
[interactive chart](variable-noise/index.html) to locate the separation
between the free and fixed thresholds. The
[width proof](variable-noise/width.md) identifies the two noise levels
where the interval in the smallest allowed ratio is widest. The
[coordinate comparison](variable-noise/coordinates.md) explains why
the upper-bound span and ratio instead peak at deterministic flips.

[How far should a future belief move?](channel-descent.md) works through a
two-state oscillation and derives a step that decreases the future
objective for a general finite observation channel. The accompanying
[Lean proof](ChannelDescent.lean) bounds the divergence to a supplied
minimizer and the objective error after repeated half steps.

[Optimizing coupled futures](path-descent.md) extends the comparison to a
single path law with weighted observation blocks. In a persistent binary
system two separate optima can have incompatible marginals. The
[Lean proof](PathDescent.lean) bounds the error of the joint update.

[How grouping reports changes the objective](report-grouping.md) derives
the signed difference between two unit-weight reports and their joint
transcript. The [Lean proof](ReportGrouping.lean) covers sparse laws
and gives strict inequalities in two independence regimes.

[Feedback and loss of information](feedback.md) extends the programme to changing hidden states, competing observers, garbled reports and hard preferences.

[Gaussian descent and blanket mixtures](flow-and-mixtures.md) gives the exact
Euler stability interval and tests conditional independence after averaging
over starting states. Both proofs include the limiting cases.

[Observation loss and policy choice](observation-loss.md) connects finite
recovery, conditional scores, Fisher information, expected free energy and
time reversal. The examples give a strict policy reversal and a current
hidden by a binary sensor.

<a id="five-experiments"></a>

## Six experiments

Download [Information, decisions and paths](finite-lab.html) using the
**Download raw file** button on GitHub. Open the saved file in a browser.
The examples run locally with no packages or network requests. Links to
the Lean sources open GitHub. Each panel has two controls, a reset button
and a calculation to check by hand. Use the arrow keys on a focused slider.
Print with A4 paper and browser headers disabled to keep one experiment per
page. The printout preserves the selected values. Without JavaScript the file
shows the six worked examples at their initial settings.

![Fresh reports and copies agree after one reading. At three readings, independent attempts yield 7/8 bit and copies yield 1/2 bit.](information.svg)

| Panel | Change one assumption | What to check |
| --- | --- | --- |
| Information | Make the sensor perfect | After the first reading a fresh report contributes zero additional bits. |
| Decisions | Raise the price of B to 1/2 | The paid reading ties with guessing in group B. The adaptive advantage disappears. |
| Geometry | Vary the proportion assigned to each child | Fisher energy stays fixed while squared Euclidean length changes. The positive simplex excludes a zero child. |
| Bridges | Replace the positive table with a diagonal one | The requested unequal endpoint laws are incompatible. A row fit and column fit undo each other. |
| Currents | Raise the clockwise probability to 3/4 | A one-way edge yields infinite same-rule path KL at any positive horizon. At zero steps both comparisons cost zero. |
| Observers | Switch to Sparse and change the action after report 1 while keeping action 0 at the root | The branch is impossible under the actual model. Its action changes neither side of the KL balance. |

[Two observers under feedback](feedback.md#compare-two-observers) derives the
sixth calculation, including the posterior for the report pair 10.
The [calculation guide](../../docs/research/formal-kernel-methods.md#reproduce-a-result)
derives the default values. The [manuscript map](../../docs/manuscript/README.md#read-the-mathematical-argument)
gives the longer arguments. The figures use floating-point arithmetic and
round for display. The bridge panel treats marginal errors below 10⁻¹⁴ as
zero. A small residual at a finite step gives no proof of convergence.
The control ranges illustrate families of examples. Read the linked
declarations for their precise hypotheses and quantified scope.

### Rebuild and test the reader

The reader is a companion to the paper. Its optional build and test commands
use Node.js with the built-in test runner and no npm dependencies. From the
repository root, run

```sh
node specs/mathematical-foundations/lab/build.mjs
node specs/mathematical-foundations/lab/build.mjs --check
node --test specs/mathematical-foundations/lab/test.mjs
```

Edit [calculations](lab/model.mjs), [SVG drawings](lab/figures.mjs),
[lesson text and controls](lab/lessons.mjs), [browser interactions](lab/reader.mjs)
or [layout](lab/reader.css). The [builder](lab/build.mjs) generates the HTML
and SVG, resolving each theorem name to a unique source line. Rebuild when
a linked declaration moves. The [tests](lab/test.mjs) independently enumerate
blank patterns, legal sensor menus, short reversed paths and 32 joint
state and report paths under each of 16 observer settings. They check
mass conservation, tangency, the cross ratio, the incompatible support case
and the rendering of every selectable pair of controls.

## Two distinctions to test

A fair hidden bit has entropy log 2. A perfect observation reveals it. A second
perfect observation has zero conditional information because the updated
belief is already a point mass. Scoring both observations from the initial
belief instead gives twice the marginal gain. The existing static-state
open-loop sum remains useful for that separate calculation.

A stationary three-cycle can keep the same state law at every time while its
forward and reverse paths have different probabilities. Comparing a path to
the experiment driven by the stationary adjoint measures the relaxation term.
Comparing it to the same transition rule run in reverse time also detects
directed currents. State both experiments and their starting laws.

## Implementation matrix

The planning baseline is [2c013aaf87](https://github.com/ActiveInferenceInstitute/fep_formal/commit/2c013aaf8797791644d837c5d8396e446cf7b529).
The proof environment uses Lean and Mathlib v4.37.1 with Mathlib at
`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The assertions below concern
the finite or measure-theoretic laws stated in the linked code. Topic
membership and scientific classifications remain unchanged. The associated
pull request records the tested tree and the [research contract](../../docs/design/fep-research-program/research-contract.md)
sets the review boundary for terminal claims.

### Bayesian information and expected free energy

| Package | Proof owner | Proof step | Positive check | Boundary check |
| --- | --- | --- | --- | --- |
| [FEP-1](https://github.com/ActiveInferenceInstitute/fep_formal/issues/318) | [`efe_policy_selection.lean`](../../src/fep_formal/formal/efe_policy_selection.lean) · `extendedExpectedFreeEnergy_eq_top_iff` | Rewrite sparse mutual information via entropy | One revealing bit and one unused output | Impossible preferences give infinite extended risk |
| [FEP-2](https://github.com/ActiveInferenceInstitute/fep_formal/issues/319) | [`policy_tree.lean`](../../src/fep_formal/formal/policy_tree.lean) and [`efe_policy_selection.lean`](../../src/fep_formal/formal/efe_policy_selection.lean) · `history_efe_budget` | Reconstruct prefix mass from the posterior | An adaptive read gives 3(log 2)/2 | Two exact reads reveal only one bit |
| [ENT-1](https://github.com/ActiveInferenceInstitute/fep_formal/issues/317) | [`decision_risk.lean`](../../src/fep_formal/formal/decision_risk.lean) · `finiteKL_eq_iff_common_reverse` | Split joint KL with null rows | Loss (log 2)/4 after merging two atoms | Disjoint inputs invalidate real KL contraction |
| [ENT-2](https://github.com/ActiveInferenceInstitute/fep_formal/issues/320) | [`variational_duality.lean`](../../src/fep_formal/formal/variational_duality.lean) · `constrainedKL_projection` | Minimize a coercive exponential objective on the span of centered statistics | Construct the optimizer for two bit means | A forced zero needs a smaller face |
| [ENT-3](https://github.com/ActiveInferenceInstitute/fep_formal/issues/321) | [`variational_duality.lean`](../../src/fep_formal/formal/variational_duality.lean) · `klDiv_eq_iSup_boundedTest` | Apply monotone convergence to clipped Fenchel objectives | Attainment for a positive biased bit | A point mass against a fair bit has no bounded maximizer |

### Information geometry and sufficiency

| Package | Proof owner | Proof step | Positive check | Boundary check |
| --- | --- | --- | --- | --- |
| [GEO-1](https://github.com/ActiveInferenceInstitute/fep_formal/issues/322) | [`geometric_optimization.lean`](../../src/fep_formal/formal/geometric_optimization.lean) · `categorical_lower_replicator` | Expand the centered score pairing | Fisher energy 5 on a nonuniform triangle | The ambient score has a null direction |
| [GEO-2](https://github.com/ActiveInferenceInstitute/fep_formal/issues/323) | [`geometric_optimization.lean`](../../src/fep_formal/formal/geometric_optimization.lean) · `invariant_iff_scaled_fisher` | Classify the uniform tangent form | Preserve energy 9/2 under splitting | Euclidean energy changes under splitting |
| [GEO-3](https://github.com/ActiveInferenceInstitute/fep_formal/issues/324) | [`information_geometry.lean`](../../src/fep_formal/formal/information_geometry.lean) and [`exponential_family.lean`](../../src/fep_formal/formal/exponential_family.lean) · `fisher_sufficiency` | Compute the conditional mean score | Recover a three-atom exponential family | A quadratic curve defeats global recovery |

### Path laws, control and the Schrödinger bridge

| Package | Proof owner | Proof step | Positive check | Boundary check |
| --- | --- | --- | --- | --- |
| [PATH-1](https://github.com/ActiveInferenceInstitute/fep_formal/issues/325) | [`temporal_inference.lean`](../../src/fep_formal/formal/temporal_inference.lean) · `smooth_mass` | Normalize one more time step | Condition a three-step path on its last bit | A reachable row can have zero backward weight |
| [PATH-2](https://github.com/ActiveInferenceInstitute/fep_formal/issues/326) | [`temporal_inference.lean`](../../src/fep_formal/formal/temporal_inference.lean) · `unique_optimum` | Prove the conditional partition identity | Tilt a fair row to (3/4, 1/4) | Global normalization can change the initial marginal |
| [PATH-3](https://github.com/ActiveInferenceInstitute/fep_formal/issues/327) | [`temporal_inference.lean`](../../src/fep_formal/formal/temporal_inference.lean) · `bridge_minimum` | Lift a specified endpoint coupling | The intermediate conditional is 1/16 | Identity dynamics cannot join unequal marginals |
| [PATH-4](https://github.com/ActiveInferenceInstitute/fep_formal/issues/328) | [`variational_duality.lean`](../../src/fep_formal/formal/variational_duality.lean) and [`temporal_inference.lean`](../../src/fep_formal/formal/temporal_inference.lean) · `tendsto_tv` | Telescope one rescaling step | Recover the endpoint coupling of PATH-3 | Incompatible diagonal marginals yield a cycle |

### Markov evolution and entropy production

| Package | Proof owner | Proof step | Positive check | Boundary check |
| --- | --- | --- | --- | --- |
| [DYN-1](https://github.com/ActiveInferenceInstitute/fep_formal/issues/329) | [`continuous_time_markov.lean`](../../src/fep_formal/formal/continuous_time_markov.lean) · `transition_pos_iff_reachable` | Bound a transition by one series term | A directed cycle reaches its two-step neighbor | A disconnected block stays unreachable |
| [DYN-2](https://github.com/ActiveInferenceInstitute/fep_formal/issues/330) | [`continuous_time_markov.lean`](../../src/fep_formal/formal/continuous_time_markov.lean) · `entropyProfile_hasDerivAt` | Differentiate an occupied coordinate | Strict KL decrease on a directed cycle | Steady current can coexist with zero derivative |
| [DYN-3](https://github.com/ActiveInferenceInstitute/fep_formal/issues/331) | [`path_thermodynamics.lean`](../../src/fep_formal/formal/path_thermodynamics.lean) · `entropyProduction_markov_adjoint_split` | Expand the stationary adjoint at one step | The stationary biased cycle costs n(log 2)/4 | At zero horizon both terms vanish |
| [DYN-4](https://github.com/ActiveInferenceInstitute/fep_formal/issues/332) | [`continuous_time.lean`](../../src/fep_formal/formal/compositions/continuous_time.lean) · `sampledProduction_tendsto_atTop` | Derive the small-time off-diagonal limit | Biased cycle rate (log 2)/4 | One-way edges give infinite limiting rate |

### Comparison of experiments and adaptive decisions

| Package | Proof owner | Proof step | Positive check | Boundary check |
| --- | --- | --- | --- | --- |
| [EXP-1](https://github.com/ActiveInferenceInstitute/fep_formal/issues/333) | [`MathlibDeficiencyMinimum.lean`](../../specs/finite-map-information/MathlibDeficiencyMinimum.lean) · `deficiency_triangle` | Contract total variation under a rectangular kernel | Simulate a split report and recombine it | Lower bounds cannot be added |
| [EXP-2](https://github.com/ActiveInferenceInstitute/fep_formal/issues/334) | [`MathlibDeficiencyDuality.lean`](../finite-map-information/MathlibDeficiencyDuality.lean) · `payoff_duality` | Elaborate the finite bilinear minimax lemma | Rectangular deficiency 3/8 | A constant reward gives no positive certificate |
| [EXP-3](https://github.com/ActiveInferenceInstitute/fep_formal/issues/335) | [`MathlibRandomization.lean`](../finite-map-information/MathlibRandomization.lean) · `native_randomization_value` | Identify finite Bayes risk with row minima | Blind versus perfect bit has gap 1/2 | A point prior can hide a positive defect |
| [EXP-4](https://github.com/ActiveInferenceInstitute/fep_formal/issues/336) | [`MathlibReadingHorizon.lean`](../../specs/finite-map-information/MathlibReadingHorizon.lean) · `adaptivity_gap` | Expand one unnormalized purchase score | Adaptive cost 3/16 versus 5/16 | Buying and stopping can tie |
| [EXP-5](https://github.com/ActiveInferenceInstitute/fep_formal/issues/337) | [`MathlibPosteriorOrder.lean`](../finite-map-information/MathlibPosteriorOrder.lean) · `posterior_comparison` | Prove the posterior barycenter identity | Split signals preserve posterior laws | Equal information does not order experiments |

## Integration and review

- Reuse `FiniteLaw` and `FiniteKernel` for finite calculations. Explicitly
  identify the support needed to pass from native extended KL to a real score.
  Establish finiteness before subtracting or taking real values.
- Keep a proof in its owning module. Place an implication needing two
  foundations in a downstream consumer. Regenerate the workspace and coverage
  projections using the [source owners](../../AGENTS.md#source-of-truth).
  Coordinate changes sharing an owner and serialize native checks.
- Require an imported consumer, the positive and boundary proofs, and named
  axiom reports on the same revision. Run the [Full integration tier](../../CONTRIBUTING.md#check-tiers).
  For the [finite decision modules](../finite-map-information/README.md#proofs-and-executable-checks),
  include their independent native checker.
- Have a mathematical reviewer check the assumptions and the issue's
  interpretation question. Apply the independent review requirements of the
  research contract to terminal claims. Keep topic identifiers, primary
  declarations, semantic classifications and the frozen study unchanged unless
  separately reviewed.
