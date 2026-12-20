# Can a finite list of decisions certify recovery?

A sensor gives a report $Y$ about state $X$. A second device sees only
$Y$ and emits $Z$. Consider one fixed prior $p$, sensor $K$ and second
channel $G$. The state, report and output alphabets are finite. Can we
tell whether $Z$ retains everything relevant for decisions without
enumerating every possible loss table?

**At most $|X||Z|$ two-action decisions suffice.** For each pair $(x,z)$,
set a price $t_{xz}=P(X=x\mid Z=z)$. One action costs that constant and
the other costs one unit if the state is $x$ and zero otherwise. Freeze
the price *before* comparing the two experiments. Both decision makers
can optimize their action at each of their reports. The test loss
$T_{xz}$ is optimal risk using $Z$ minus optimal risk using $Y$ for this
same table. A null output may use the prior as its price.

The following statements are equivalent.

1. All these test losses vanish.
2. One stochastic decoder $R$ satisfies $RGK(\cdot\mid x)=K(\cdot\mid x)$
   for every state of positive prior mass.
3. The two observations have the same mutual information with the state.
4. Every real loss table on a nonempty finite action set has the same
   optimal risk before and after reporting.

Recovery here means reproducing the **conditional law** of the original
report. It need not reproduce the particular sample that generated $Z$.
The decoder can depend on the prior. For example, erasing an already
known bit passes all tests. Erasing a fair bit fails them.

## Why use the posterior as the price?

Put $m_y=P(Y=y)$ and $b_y(x)=P(X=x\mid Y=y)$. At output $z$ the
two actions tie by construction. At the original reports the signed
differences in joint risk arriving at that output are

$$
d_{xzy}=G(z\mid y)m_y [b_y(x)-t_{xz}].
$$

These differences sum to zero over $y$. Thus their positive and negative
parts have the same total. By the [binary loss formula](joint-risk-margins.md),
the contribution from this output to the test loss is

$$
D_{xz}=\tfrac12\sum_y |d_{xzy}|, \qquad 0\le D_{xz}\le T_{xz}.
$$

The full test at price $t_{xz}$ can also lose value at *other* outputs.
Summing the full losses may count some discrepancies more than once.
All expressions involving a null report are multiplied by zero.

## From one decoder to every loss table

Use the same decoder for every state, $R(y\mid z)=P(Y=y\mid Z=z)$,
with fallback $m$ on null outputs. Expanding both joints gives

$$
p(x)[K(y\mid x)-(RGK)(y\mid x)]=\sum_z d_{xzy}.
$$

Summing absolute values over $y$ bounds the prior-weighted total
variation of the two rows by $\sum_z D_{xz}$. Zero test loss therefore
gives exact recovery. Conversely a decoder can simulate the original
decision rule, so recovery preserves every optimum. The
[decision-risk foundation](../../src/fep_formal/formal/decision_risk.lean)
identifies this same recovery condition with mutual information equality.

For loss bounds $\ell_x\le L(x,a)\le u_x$, let $V_L$ be the saving over
the best fixed action. A decision maker seeing $Z$ can always apply $R$
and then act. The [finite-action sensitivity bound](finite-actions.md#approximate-reconstruction)
applied to $K$ and $RGK$ yields

$$
0\le V_L(K)-V_L(GK)
\le \sum_x (u_x-\ell_x) \sum_z D_{xz}
\le \sum_x (u_x-\ell_x) \sum_z T_{xz}.
$$

The first upper bound is attained. Reveal a fair bit and then erase it.
For the active output the two prices are $1/2$. Each state contributes
$1/4$ to the bound. Under zero-one prediction loss the risk rises from
zero to $1/2$. For a known bit the corresponding contributions vanish.

## What this tests in active inference

Run the tests separately under the predicted state law of each policy.
Apply the reporting channel to the preference law as well. Assume every
predicted outcome has positive preference wherever it has positive
probability. Then the change in one-step expected free energy equals the
change in expected negative log preference **if and only if** that
policy passes the tests. Any excess is exactly its lost state information.

For the model's normalized policy posterior, assume full support as in
the [policy calculation](policy-distortion.md). If the tests pass on
the prior support of the policies, the posterior stays fixed exactly
when the change in expected negative log preference times precision is
constant there. Splitting one report into two recognizable labels can
therefore reverse a policy choice while preserving every decision about
the state under each fixed policy.

## Scope and research questions

The proof uses the supplied chain $X\to Y\to Z$. For two arbitrary
experiments, dominance on all binary problems alone can fail to give
a garbling. See Proposition 9 and Example 18 of
[Bertschinger and Rauh](https://arxiv.org/abs/1401.3146).
The [finite comparison modules](../finite-map-information/README.md)
cover the broader comparison problem. For the epistemic and preference
terms in active inference see [Sajid et al.](https://arxiv.org/abs/2110.04074).

The [fixed test construction](fixed-posterior-tests.md) answers the
question of uniform detection for an unknown second channel. It needs
at most one fewer test than there are distinct occupied posteriors.
The count is optimal for a binary hidden state.

How much can the upper bound shrink if the decoder is optimized for
the loss ranges? Compare its value against the attained fair-bit case.
For adaptive histories,
the [feedback extension](adaptive-recovery.md) bounds the terminal
expectation error of a fixed simulated policy at every finite depth.
Comparing optimal policies across different preference alphabets still
requires tracking their separate score changes.

## Proof and replay

| Lean source | Declarations to inspect |
| --- | --- |
| [FiniteActions](FiniteActions.lean) | `garbling_loss_eq`, `value_sub_le_of_range`, `value_eq_of_recovery` |
| [DecisionSufficiency](DecisionSufficiency.lean) | `residual_centered`, `deviation_eq`, `reconstruction_error`, `row_bound` |
| [Exact and approximate tests](DecisionSufficiency.lean) | `tests_iff_recovery`, `tests_iff_information`, `tests_iff_decisions`, `strict_loss_iff`, `value_bound`, `test_bound` |
| [PolicyDistortion](PolicyDistortion.lean) | `efe_change`, `refinement_distortion`, `posterior_eq_iff` |
| [DecisionPolicy](DecisionPolicy.lean) | `passes_iff`, `efe_correction_iff`, `posterior_criterion` |
| [Boundary cases](DecisionSufficiencyChecks.lean) | Fair and known bits, a null output and the attained bound |

From the repository root with the pinned Lean workspace prepared, run

```bash
bash specs/mathematical-foundations/verify_decision_policy.sh
uv run python -IB specs/mathematical-foundations/check_decision_sufficiency.py
```

The [source replay](verify_decision_policy.sh) builds the dependencies,
compiles the research modules and check files with warnings treated
as errors and checks the printed axioms. The [independent calculation](check_decision_sufficiency.py)
compares 2,592 tests and 1,728 three-action decisions on 432 experiments
using exact arithmetic. A separate floating-point calculation recomputes
the posterior mode reversal. These research modules leave the sealed catalog
and its scientific dispositions unchanged.
