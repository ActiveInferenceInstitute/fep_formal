# The price of using a report

[Explore the six panels offline](figure.html) or read the
[finite kernel chapter](../../../docs/manuscript/04g_finite_active_inference_kernel.md).
The first panel asks whether to buy information. The second holds a
recognition algorithm fixed and asks how much its measured error can
change when the controller adapts. They use different tasks. The remaining panels compare whole and partial records, weak interventions, a two-step retry and finite-sample power.

[Which records preserve every decision?](frontier.md) compares the
five-word recorder at a single size with a sufficient statistic for the
whole testing curve. It includes a kernel proof of the five-word minimum.

## Composing a finite model

Reuse `FEP.PolicyTrees.PolicyTreeModel` with finite memory, action and
report types. Provide a normalized report law for each memory and
choice, a deterministic next memory given that choice and report, and
a stage cost. A clock index of zero means the final **choice**. A
horizon of zero means no choices. In the functions below, the reference
may vary with memory and clock. Use the support obligation even when
a reachable state has a point-mass reference.

1. Define a reference `Rule`, a candidate `Rule` and precision in inverse
   loss units. Apply `Supported` to rule out candidate actions forbidden
   by the reference. Use `value`, `optimal` and `evaluate` on the same model.
2. For an EFE task use `EFEPolicyTreeModel` and its positive-support
   hypothesis. A `Recognition` is a distribution on states given clock,
   memory, action and report. The input `update` stays fixed. Do not
   silently replace it by the recognizer being evaluated.
3. Use `priced` to incorporate action-specific recognition cost before
   planning. Compare against the initial controller using
   `adaptation_budget`. To change the memory update too, treat it as a
   model change and evaluate the discrepancy with `transfer`.
4. If memory includes delayed packets, represent the queue explicitly.
   Distinguish observation time from arrival time and retain enough
   history to reconstruct the appropriate likelihood. Do not add a
   replayed packet twice. See the [sensing and motion guide](../agency.md).

## Assumption and evidence map

Each row names a theorem in the
[dynamic foundation](../../../src/fep_formal/formal/adaptive_value.lean)
under `FEP.AdaptiveValue.Dynamic`, or in the
[deadline example](../../../src/fep_formal/formal/agency_witness.lean)
under `FEP.AgencyWitness.Deadline`.

| Question | Lean declarations | Boundary to test |
| --- | --- | --- |
| Whose trajectories weight the gap? | `telescope`, `regret`, `minimizes_iff` | Changing a choice off the candidate path is invisible. |
| Does the sign of precision matter? | `residual`, `optimality` | Signed identities use nonzero precision. Minimization uses positive precision. |
| What does EFE change? | `efe_model_eq`, `joint_gap`, `joint_exact_iff` | EFE equals risk plus ambiguity under full support. A positive recognition price is required for identification. |
| What can improve at fixed recognition? | `priced_evaluation`, `adapts`, `adaptation_budget` | Visiting easier cases changes average excess without changing any conditional estimate. |
| What if reports or updates change? | `transfer`, `transfer_bound` | Compare both backups at the surrogate continuation. The span bound requires a uniform interval. |
| What is a timely report worth? | `informed_value`, `threshold`, `reversal` | The arrival bit represents an exact timely report. Labels follow or oppose use symmetry of the fair target. |
| What happens near zero authority? | `premium_envelope`, `origin_response` | The derivative is in effective loss, at fixed positive precision. A separate internal payoff changes the question. |
| Does a delayed trade signal still matter? | `late_trade_odds` | Impact cancels in the change in log odds for a fixed impact parameter. Absolute odds still depend on it. |

The posterior divergence in Lean is totalized. The executable checker
instead rejects a positive candidate mass on a zero reference atom.
The example uses strictly positive predicted and posterior masses.
A sparse action reference is exercised separately. An entropy identity
with missing support cannot be justified by the finite real convention
alone.

## Reproduce and try to refute

Run these commands at the repository root in the project environment.
The last two require a built Lean workspace. An invalid or stale supplied
audit receipt makes the script fail before emitting a combined ledger.

```sh
python specs/mathematical-foundations/feedback/experiment.py
python specs/mathematical-foundations/feedback/render.py --check
FEP_FORMAL_LIVE_TESTS=0 python -m pytest -q tests/test_feedback_episode.py
python scripts/audit_formalisms.py --receipt output/feedback-audit.json
python specs/mathematical-foundations/feedback/experiment.py --audit output/feedback-audit.json
```

The [numerical program](experiment.py) computes the Gibbs choices
backwards. It then enumerates complete histories forwards and evaluates
realized log ratios, bypassing the value recursion. It also computes
the recognition gap directly from the latent joint, evaluates EFE via
two factorizations and propagates occupancy through the true report
law for a third check of the transfer identity. The tolerance is
absolute. Keep the parameter grid in the script when reproducing the
reported counts. Floating-point examples do not certify the theorems.
The audit validates the canonical declarations and their axiom
dependencies. It does not certify correspondence between Lean and Python.

To vary the example, edit the parameters of `World` or the finite
horizon in `episode`. The path enumerator limits horizons to five for
runtime. The Lean identities have no such cap. Regenerate the embedded
controller and recording data with [render.py](render.py). The first panel computes
its closed form locally. The [tests](../../../tests/test_feedback_episode.py)
also compare paper values with the numerical output.

### A useful negative control

Set actuator authority to zero but keep action-dependent recognition
errors. The EFE-only controller stays at its fair reference while the
priced controller can favor the easier action. Removing recognition
corruption restores their agreement. Conversely, in the sensor purchase
example setting either authority or timely arrival to zero removes
the entire external benefit. It leaves the fee in place.

The results characterize an optimum within the stipulated model.
An empirical test would compare inference rules on matched histories
as well as comparing their realized trajectories. A reported reduction
in average error alone cannot separate estimation from selection.

## What a record can establish

The [history proof](../FeedbackPaths.lean) imports both package foundations.
It is a separate Lean consumer in the research workbench. Run
`python -m pytest -q tests/test_agency_lean.py` to compile and import it
and inspect its axiom dependencies. Its declarations are outside the
package audit count. The third panel of the figure uses this proof.

- `run` constructs a normalized law on finite sequences of action-report
  pairs. `run_kl` applies the chain rule to successive pairs. Identical
  conditional report laws contribute zero even if the unconditional
  report laws differ. Relative support allows deterministic branches.
- `path_regret` identifies expected control regret times precision with
  complete-history KL. `hidden_regret` identifies what a shared recording
  channel removes with conditional KL between the two posterior laws of
  the histories. `sufficient_iff` uses a single recovery channel for both laws.
- `censoring_identity` separates the contribution of a missing record from
  that of the retained records. `random_logging` is the independent special
  case. `regret_interval` and `identifies` require only a lower bound on each
  retention probability for the quantitative and identification conclusions,
  with strict positivity for identification.

The Python replay computes complete history probabilities directly. It
checks the KL identity against accumulated action log ratios, computes the
last-report marginal, and compares the posterior gap for biased logging
and independent erasure. Entire-history retention is different from
independent dropout at each sensor time. An informative miss must itself
be modeled as an observation. Treating the missing symbol as an absent
likelihood factor can invalidate the inference.

### Local dropout and missing actions

With `patch` a logger makes one decision per action-report pair after
the history has been generated. It writes either the pair or a missing
symbol in that slot. Retention can depend on contents and remaining
time. The kernel factors conditionally on the whole history.
`patch_extraction` collapses partial records to a single failure flag.
`patch_bound` then sandwiches visible KL between $a^n D$ and $D$, where
each retention probability is at least $a$, $n$ is the horizon and $D$
is full path KL. This argument also works for any correlated logger
with a separately established probability of complete retention at
least $a^n$ on every history. One-time retention rates cannot by
themselves establish that fact.

For the sharp two-bit example in the manuscript, the independent mask
keeps the correlation exactly when it keeps both slots. A logger that
always keeps just one of two slots destroys the entire contrast.
`test_complete_case_floor_needs_conditional_independence` compares
the two record laws explicitly.

Dropping actions is different again. `passive_invisible` needs both
report and update to be independent of the action. `decoded_exact`
allows sequential decoding using the reconstructed memory. When the
readout is further compressed, `postprocess` rules out any gain in
visible divergence.

### Weak, mixed and total effects

[FeedbackImpact](../FeedbackImpact.lean) consumes the missing-record
channel. After a failure it draws from a shared background $s$ and
forgets the branch. Let $p$ and $q$ be the laws transmitted on success,
with $p$ supported by $q$. In the fourth panel the same $p,q$ are used in
all rows. Only the background changes.

- `attenuate`, `revealed_bound` and `monotone` give the exact composition
  rule and two comparisons for transmission rates in the unit interval.
  `total_effect` handles the sparse limit at one.
- `weak_response` computes both derivatives of an extension at zero.
  Only the right-hand behavior has a probability interpretation.
  `weak_limit` verifies the normalized first-order limit. `linear_floor`
  and `mixed_bound` hold at finite rates below one. `linear_exact` applies
  when the candidates agree on every atom of positive passive mass.
- `path_flat_iff` connects simultaneous vanishing of both derivatives for
  the **whole history** with reachable optimality. A response calculated
  from external reports alone may lose this property.

Run `python specs/mathematical-foundations/feedback/impact.py` for
[the independent computation](impact.py). It uses 72-digit decimal
arithmetic and direct log ratios. It checks each of three backgrounds
at 101 rates, then estimates both derivatives using steps of $10^{-18}$
and $2\cdot10^{-18}$. The checks use absolute tolerances. They provide
a numerical cross-check at the chosen inputs, with no certified
rounding bounds.

### Repeated intervention

[FeedbackLoop](../FeedbackLoop.lean) imports the other two consumers.
An observer given the initial memory must be able to reconstruct the
next memory from the old memory and the report. A queue of outstanding
commands may be private. Check the update before applying these results.

| Question | Lean declaration | What has to be supplied |
| --- | --- | --- |
| What does a report sequence measure? | `marginal`, `chain` | A shared report-based shift and relative action support. |
| Can authority depend on memory? | `decomposition`, `exposure`, `regret_cap` | A passive law, an active kernel, and a success probability at each memory. |
| What if commands have the same observable effect? | `silent_iff` | Only active output laws must agree at reached states with positive authority. |
| Can zero KL certify optimality? | `certifies` | Positive transmission and injectivity on action distributions at every memory. |
| How weak can a signal be? | `support_budget`, `weak_cap` | The latter uses a uniform positive passive floor and an upper bound below one on transmission. |
| Can improved transmission erase a policy difference? | `link_exact`, `retry_visible`, `retry_peak` | The two-stage retry rule changes its second command only after a miss. |

In the three-step simulation the previous report is the memory.
`public_observer` propagates its distribution and sums divergences
of one-step predictions. `records` independently marginalizes every
action from the full path law. These quantities must agree. The
separate retry calculation enumerates both policies at 101 link
reliabilities, including both endpoints. The fifth panel shows why
the fixed-source monotonicity theorem cannot be applied to a changing
source distribution.

A useful falsification test copies a command into private memory,
then lets the next sensor read that memory. An instantaneous mixture
with zero active probability can still disclose a previous command
through this path. See `test_public_reports_and_private_memory`.
Estimating divergence from finite samples and propagating uncertainty
in a hidden memory state remain separate problems.

### From visibility to a test

[FeedbackTesting](../FeedbackTesting.lean) treats an entire observed
episode as a single draw. The sample kernel resets the model between
draws. The test can randomize. `sample_kl` and `binary_floor` give
`necessary` by data processing. `weak_limit_test` combines the
result with the public-memory bound. `retry_limit` applies it to a
test with power at least 90% and false positives at most 10%.

At half reliability the possible reports on a visible retry have
likelihood ratios $8/5$ and $2/5$. Every other report pattern has
ratio one. A count of the two kinds of visible retries therefore
suffices to order all samples. A likelihood-ratio threshold maximizes
power at its attained false-positive rate. `most_powerful` proves
this comparison, `lift_threshold` permits a common conditional
weight in each count class, and `sample_boundary` shows how to certify
a minimum from a failed count and a successful next count.

[RetryDecision](../RetryDecision.lean) proves the concrete boundary
on full report histories. For $n$ episodes let $k$ count visible retries
and $j$ count those that echo zero. Use `likelihood` to compare raw
records and `count_mean` to compute expectations of count statistics.
The uninformative class has probability $30/40$ under either law.
The candidate probability of a count pair is

$$
\binom{n}{k} \binom{k}{j} 30^{n-k}8^j 2^{k-j}/40^n.
$$

The comparator replaces the last two factors in the numerator by
$5^k$. The proof connects both formulas to an integer loop checked
by the Lean kernel in [RetryCounts](../RetryCounts.lean). At 63
and 64 the likelihood cutoff is $2^{35}/5^{15}$. On a tie, accept
with probability $(1/10-A)/B$, for comparator probability $A$ strictly
above the cutoff and $B$ exactly at it. The validity check includes
positive tie mass, normalization and exact budget use. `feasible_iff`
compares any target power to the integer expression. `exact_minimum`
quantifies over **all** randomized tests on the original reports.
`power_63` and `power_64` bound optimal power in the half-open intervals
$[0.8965605,0.8965615)$ and $[0.9003575,0.9003585)$.

Run `FEP_FORMAL_LIVE_TESTS=0 python -m pytest -q tests/test_agency_lean.py`
with a built Lean workspace. The consumer test imports both new modules
and checks the theorem dependencies. For a separate numerical check run
`python specs/mathematical-foundations/feedback/testing.py`.
The [enumerator](testing.py) uses rational arithmetic.
`test_exact_retry_testing_boundary` recomputes all count probabilities
by convolution. There is no claim of verified Python execution.

### How many draws does a long record represent?

The sixth panel fixes reliability at one half, independent of the
fifth panel's slider. Its rising curve requires independent resets.
The horizontal line asks for a guarantee under **every** dependence
structure consistent with the two known per-episode laws.

[FeedbackDependence](../FeedbackDependence.lean) proves that for
any finite laws and any positive sample count, these guarantees are
exactly the single-episode guarantees. Both `independent_marginals`
and `repeat_marginals` meet the constraints. A decision on the first
entry works under every such joint law. Conversely, the diagonal
coupling replays one draw at every position, so every decision has
a single-draw equivalent on that coupling. This proves `robust_iff`.

In the example the largest likelihood ratio is $8/5$. Accept on a
visible retry of command zero with probability $4/5$, and reject
otherwise. The false-positive rate is $(5/40)(4/5)=1/10$. The hit rate
is $(8/40)(4/5)=4/25$. The theorem `robust_retry` proves that no
larger uniform guarantee is possible. Specifying partial dependence
or learning the two episode laws requires further analysis.

Applying the independent 64-episode rule to 64 copies of one draw
is a concrete failure. The rule then always accepts a visible retry
of zero, giving 20% power at **12.5% false positives**. This violates
the nominal budget. The separate executable test
`test_replaying_a_draw_breaks_the_independent_budget` evaluates all
nine raw report pairs under both rules.

## How much evidence survives dependence and delay?

* [Regeneration](../Regeneration.lean) proves that a fixed selection of
  one entry per block suffices when every such selection has the product
  law. Repeating each fresh draw within its block proves the converse.
  In the retry experiment the exact boundary is 64 fresh blocks.
* [RobustThreshold](../RobustThreshold.lean) constructs the optimal
  randomized test from any finite statistic that preserves the likelihood
  ratio. It bounds drift in power and size separately by the number of
  fresh blocks times the corresponding one-block total variation error.
* [MaskLoss](../MaskLoss.lean) characterizes equality at a fixed size
  and gives a lower bound for the power lost when a single visible word
  combines two histories on opposite sides of the threshold.
* [PrivateObserver](../PrivateObserver.lean) projects hidden command
  histories by a forward recursion. It separates the initial blind step
  from the informative second step and gives a sufficient decoder
  condition for witnessing a regularized optimality gap.
* [JetEvidence](../JetEvidence.lean) charges a Taylor remainder for each
  arrived packet, then bounds posterior error and finite-horizon regret
  under a strict evidence floor and a common bounded continuation cost.

The block guarantee concerns complete experimental draws. Repeated
readings of the same hidden command may improve knowledge of that
command while contributing only one draw from its policy. A known
delivery time alone does not establish the sampling assumption.

## How few report sequences need extra metadata?

[Recorder](../Recorder.lean) gives a criterion for preserving optimal
power at a specified positive likelihood cutoff. No public class may
mix strict acceptance and strict rejection. Even then, the comparator
mass of classes forced to accept must be low enough to fit the budget.
The mass of classes free of a forced rejection must also be high enough.
If both conditions hold, randomizing on free classes fills the budget.

For the four-slot experiment in the chapter, write a blank as a dash.
A visible word has four symbols. The observer sees the word, then gets
an extra bit only if the word is on a predetermined list. Which lists
preserve the optimum at size 1/10 with the fewest entries?

The four words `0001`, `0010`, `0100` and `1000` each mix strict
decisions. Even revealing every refresh flag on these words forces
acceptance on comparator mass 3805/32768, above the budget. Adding
`--00` or `00--` releases tie mass 21/1024. The new feasible interval
is [3133/32768, 7165/32768]. The free classes use probability 719/20160.
For the four mandatory words report whether all three refreshes took
place. For the fifth report the coin between the two zeros. A single
bit on those five words recovers power 482359/2560000. The criterion
counts words requiring a message, without optimizing a general code.

Run `python specs/mathematical-foundations/feedback/recorder.py` from
the project root. The [rational audit](recorder.py) enumerates all 192
supported histories. Only ten words mix strict decisions or ties.
It checks all 638 subsets of up to five such words, even allowing
full flags on those selected for the lower bound. The optional argument
`--study study.json` compares the marked and hidden four-slot decisions
with the GNN example. The Recorder proof covers the general criterion
and the interval arithmetic.
[Counts](../Counts.lean) and [Sharp](../Sharp.lean) independently check
the integer table, optimal decision and lower bound. The two programs use
different enumerations of the same finite experiment.
