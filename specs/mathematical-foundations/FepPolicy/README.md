# Prediction, sampling and the last action

These independent research modules supplement the maintained FEP foundations.
They use the same Lean and Mathlib pins as the [Lake project](../../../lean/README.md).
They are source imports for research consumers. They add no catalog entry,
package export, scientific relation or acceptance status.

| Import | What the public theorems establish |
| --- | --- |
| [FepPolicy.Timing](Timing.lean) | Switching from pre-action to post-action costs replaces an endpoint. Last actions tie under the first convention. A shared prefix cancels in the second convention for natural costs with additive tolerance. A symmetry of the score input must fix any equivariant output. |
| [FepPolicy.Mixture](Mixture.lean) | For a finite law on actions and an outcome kernel, averaging row KL before mixing exceeds or equals the KL of the mixture. The difference is mutual information. Equality holds precisely when every positive-weight row equals the predictive law. |
| [FepPolicy.Sampling](Sampling.lean) | For a uniform sample of distinct ranks, the count for each winning rank, normalization, mean regret and miss count are exact. The sample is guaranteed to hit the first r ranks exactly when its size exceeds the size of the complement. |
| [FepPolicy.Scoring](Scoring.lean) | Deterministic observations have zero entropy. Their risk against a Gibbs law is the energy plus log partition. If a loss map carries transitions to an integer machine, both path scores refine to integer sums with a common offset. Scaling by a positive factor preserves inclusive tolerance comparisons. |
| [FepPolicy.BinaryMixture](BinaryMixture.lean) | Executable finite-grid rounding and termination for rational Bernoulli channels. |
| [FepPolicy.BinaryRisk](BinaryRisk.lean) | Bernoulli risk bounds and real regret for the finite-grid solver. |
| [FepPolicy.BinaryFEP](BinaryFEP.lean) | The solver and the finite KL carrier agree, including clipped optima. |
| [FepPolicy.Comparison](Comparison.lean) | Products of natural powers compare rational Bernoulli risks exactly at a log-rational tolerance, including zero masses. |
| [FepPolicy.Observation](Observation.lean) | Risk plus ambiguity equals expected energy plus log partition less state information. A binary symmetric sensor gives interval-shaped strict risk sublevel sets. |
| [FepPolicy.TwoAction](TwoAction.lean) | For two scored actions with attained opposing extremes, the minimax lottery has a sharp regret guarantee. With two strict extremes the optimum is unique and improves on both pure actions. |
| [FepPolicy.SensorBand](SensorBand.lean) | On any closed Bernoulli sensor interval the projected target and the two endpoints certify the regret of any fixed lottery. The integer comparison program decides both pure tests and the equal lottery for the entire interval at a log-rational tolerance. |
| [FepPolicy.SensorCut](SensorCut.lean) | A dyadic probe certifies either a feasible lottery or an obstruction to all real weights. A bounded search always returns a checkable rational test and can explicitly remain inconclusive. |
| [FepPolicy.WeightBank](WeightBank.lean) | An executable finite interval packing and hitting-set proof. Calculates the minimum number of shared weights and the exact cost of reserving zero. Uses only Std, with no axioms in the theorem audit. |
| [FepPolicy.Verify](Verify.lean) | Public imports and named axiom queries for all modules. |

## Real weights and executable search

* [RealGate](RealGate.lean) gives closed constraints by rational tests and unit reals by rounded, located cuts. The left edge works exactly when no rational blocks both sides. For a family with a gap-located union of lower failures, pairwise feasibility suffices for a shared weight. The exact attainment criterion also gives the converse for that union. Finite conjunction computes that envelope.
* [LogPower](LogPower.lean) proves monotonicity and open strict failures by integer powers. [ChannelGate](ChannelGate.lean) supplies the binary channel and proves that the executable probe implements this constraint.
* [RealSearch](RealSearch.lean) verifies all three outcomes on every positive denominator. A gap confines all possible weights to one open cell. Absence of rejection at every scale characterizes real feasibility. The power constraints meeting at log base three of two give a feasible point and a proved open cell at every denominator.
* [GridBank](GridBank.lean) proves that decoding every grid window and packing it returns a minimum bank, or certifies grid infeasibility, including empty inputs.
* [BinaryGibbs](BinaryGibbs.lean) proves maximum self likelihood and the two monotone branches of binary KL by integer smoothing. [LogRisk](LogRisk.lean) proves that the logarithmic likelihood order is invariant under positive changes of scale. [CutKL](CutKL.lean) gives the constructive interpretation for arbitrary located sensor and lottery cuts. Universal enclosure safety agrees with safety on every rational refinement. For a rational lottery this reduces to the executable three inequalities. The zero-budget examples cover a feasible fair reference and an impossible biased reference. These proofs use at most propositional extensionality. The order tests do not compute a decimal logarithm.
* [KLRealization](KLRealization.lean) gives the external interpretation for all real weights and sensors in a rationally presented band with an interior target and nonnegative log-rational tolerance in Mathlib. Every located unit cut has a representative. This interpretation uses the classical Mathlib real library. The eight constructive modules above import only Std and one another or WeightBank, with at most `propext` in their theorem closures.

## Scope

The mixture proof reuses the sparse identities in
[variational duality](../../../src/fep_formal/formal/variational_duality.lean).
The reference must cover the support of the predictive marginal. An action of
zero mass can assign probability to other outcomes. Its term uses the carrier's
total real convention, weighted by zero. The excess expected row risk relative
to the predictive reference equals the forward KL from that predictive law
to the candidate. Consequently, the predictive reference uniquely minimizes
expected row risk over covering references. This is an optimization over
references for a fixed experiment and prior.

For a known hidden state with a noisy finite sensor, the KL risk of
the observation law plus its ambiguity equals expected energy plus log
partition. The same formula works at deterministic and sparse sensor
laws. When the state is uncertain, conditional entropy can differ from
predictive entropy and this cancellation need not hold.

The scoring proof uses finite laws and Gibbs duality. The loss map need
only simulate the transitions on its image. Distinct observations may have
the same loss. For comparisons, use a positive units-per-nat scale,
equal horizons and the same preference law. This excludes changes in the
partition function across candidate paths.

For sampling, rank zero is best. Break ties by any fixed order before drawing.
The budget is k+1 and must be at most the population for a probabilistic
interpretation. The universal guarantee is vacuous at larger budgets.
For timing, the same step and state cost are used at both epochs. A terminal
action reward or action-dependent observation can change this model.

## Recheck the public imports

Start at the repository root with the pinned toolchain and prepared dependencies.
The build directory is separate from the maintained workspace projections.

```bash
set -eu
root="$PWD"
cd lean
lake build FepSketches.variational_duality
libs=$(lake env printenv LEAN_PATH)
export PATH="$(lake env printenv PATH)"
cd "$root/specs/mathematical-foundations"
out=$(mktemp -d)
mkdir "$out/FepPolicy"
export LEAN_PATH="$out:$libs"
for module in Timing Mixture Sampling Scoring BinaryMixture BinaryRisk BinaryFEP RealGate LogPower ChannelGate BinaryGibbs LogRisk CutKL WeightBank GridBank RealSearch Comparison Observation TwoAction SensorBand SensorCut KLRealization; do
  lean -DwarningAsError=true -o "$out/FepPolicy/$module.olean" "FepPolicy/$module.lean"
done
lean -DwarningAsError=true FepPolicy/Verify.lean
```

Check that the timing proofs use no classical selector. The analytic interpretation and finite-set proofs use Mathlib. A compiler axiom list describes the dependency
closure of those terms. It does not diagnose any implementation's behavior.
