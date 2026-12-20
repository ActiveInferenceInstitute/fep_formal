# How do local recovery errors accumulate under feedback?

A policy moves a hidden state and selects a sensor at every node. The next
action depends on the reports so far. Suppose the apparatus now reveals
only a noisy version of each report. Can a simulator use those readings to
run the same decision tree?

The [finite decision tests](decision-sufficiency.md) give a bound for every
finite depth. **Weight the local errors by the probabilities of histories
in the original experiment.** The simulator can use a different distribution
over histories. It keeps a copy of the original Bayesian filter and feeds
it reconstructed reports. That copy need not equal the true conditional
state of the simulator.

## One step of the simulator

Use an original [policy tree](../../src/fep_formal/formal/policy_tree.lean)
with deterministic actions. At a node with original belief $p$ and action $a$,
let $T_a$ be the state transition, $q=T_ap$ the predicted law, $K_a$ the
sensor of the new state, and $G_a$ the channel from original to visible
reports. Let $m=K_a q$ and $n=G_a m$. Each kernel can have zero entries.

1. Move the actual state using $T_a$. The simulator sees $z$ from $G_a K_a$.
2. Draw $y$ from $R(y\mid z)=m(y)G_a(z\mid y)/n(z)$ when $n(z)>0$.
   Use $m$ on a null output.
3. Follow the original branch indexed by $y$. Update the nominal belief by
   conditioning $q$ with the **original** sensor $K_a$ and the reconstructed
   $y$, falling back to $q$ at a null report.

Repeating these steps defines a stochastic implementation of the original
tree. It uses the chosen actions, a predictive model and the visible reports.
It does not require observing the actual hidden state. The Lean definition
`run` takes that state as a separate argument to evaluate the implementation.

## Occupancy bound

At each node compute $D_{xz}$ from the local prior $q$, sensor $K_a$ and
channel $G_a$ as in the [one-step proof](decision-sufficiency.md#why-use-the-posterior-as-the-price).
Define $c=\sum_{x,z}D_{xz}$. Equivalently, $c$ is the expected total
variation between the two state posteriors given the fine and coarse
reports, under their joint law. At a leaf set $B=0$. At an internal node
use the recursion

$$
B=c+\sum_y m(y)B_y.
$$

For any loss $f$ of the terminal state and complete fine report history
with $0\le f\le1$, the difference in expected losses satisfies

$$
\left|\mathbb E_{\rm simulated} f-\mathbb E_{\rm original} f\right|
\le B.
$$

In the simulation $f$ receives the reconstructed history. At depth zero
both experiments use the same terminal loss. For the induction step insert
a third evaluation that draws the current report from the original sensor
and then simulates the rest. Changing just the current sensor costs at most
$c$. To see this, center its bounded continuation loss at $1/2$ and use
the row bound for $R G_a K_a$. The remaining difference uses the same
original report on both sides. Conditional on $y$, both start that
continuation with the fine posterior as their true state law. Apply the
induction hypothesis and average with $m$. This argument never conditions
the full simulator on a history and replaces its hidden law by the nominal
one.

The budget is zero exactly when the binary tests pass at every reachable
node. Then every such terminal expectation agrees. The converse for one
terminal loss fails even for a constant loss. A positive budget may
overestimate the discrepancy because later transitions can erase earlier
differences. The comparison fixes a tree. It does not identify the optimal
policy for a new preference alphabet or bound unbounded log losses.

## A strict feedback example

Start with a fair bit. The first action keeps the state and reveals it
exactly. Erase this first report. For the second action, keep the bit
after report 0 and flip it after report 1. The original policy always
ends in state 0. In the simulation the first report is a fresh fair bit,
so the final state is fair. Make the second sensor constant. For the loss
equal to the final bit the error is $1/2$, exactly the first node's
charge. The second node contributes zero. The simulator's nominal terminal
state is always 0 even though its actual terminal state can be 1.

Two variations keep the first step fixed.

* **Reset.** Replace the second transition by a fresh fair bit, then
  observe it through the same noisy sensor in both experiments with no
  further garbling. The final state and report are independent of the
  first report. Both experiments have the same complete terminal joint
  law, even though the first charge still gives a budget of $1/2$.
* **A nominally impossible output.** Keep the bit and reveal it exactly
  on the second step, with no further garbling. The nominal model expects
  to see the reconstructed first bit again. The simulator sees the
  opposite bit with probability $1/2$. Its decoder must use the fallback
  $m$ on this event. Here $m$ puts all its mass on the reconstructed first
  bit, so the two reconstructed reports always agree. Each of the
  histories 00 and 11 has mass $1/4$ with each possible terminal bit.
  Sending every null output to 0 instead would assign mass $1/4$ to
  history 10, which is impossible under the original experiment. The
  total variation alone would miss this error.

When the distribution over plans also changes, the
[joint bound](mixture-recovery.md) weights this execution error by the
probability mass common to the two plan distributions.

## Proof and checks

[AdaptiveRecovery.lean](AdaptiveRecovery.lean) uses the existing finite
laws, kernels, sensed belief and policy tree. Histories are lists with the
newest report first. The examples and checker write histories in
chronological order. The [axiom checks](AdaptiveRecoveryChecks.lean) cover
all twelve theorems.

| Statement | Declaration |
| --- | --- |
| One observation and any bounded continuation | `single`, `bounded` |
| Finite-depth comparison | `adaptive_bound` |
| Agreement with the library's occupancy calculation for any fallback | `budget_eq_filter` |
| Local and reachable equality conditions | `charge_zero_iff`, `budget_zero_iff` |
| Exact simulation under the tests | `exact_simulation` |

The [independent checker](check_adaptive_recovery.py) propagates both joint
laws with exact fractions and compares their terminal total variation to
the budget. It covers 1,668 experiments at depths zero through three,
including actions that flip or reset the state. It uses all deterministic
binary trees at each tested depth, two priors and six choices of dynamics
and reporting. It found 913 zero budgets and 315 positive equalities.
Of the 440 strict inequalities, 424 had positive total variation and 16
had zero variation. Three additional checks cover the feedback example
and both variations above. The checker also rejects any reconstructed
history with positive mass and zero original probability.

```bash
bash specs/mathematical-foundations/verify_decision_policy.sh
uv run python -IB specs/mathematical-foundations/check_adaptive_recovery.py
```
