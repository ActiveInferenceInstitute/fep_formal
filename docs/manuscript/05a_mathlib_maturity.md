# Discussion {#sec:discussion}

## What survives observation? {#sec:observation_limits_discussion}

A sensor can preserve one measure of information and still lose a
distinction needed for a decision. Consider two independent fair bits.
One sensor reveals the first and the other reveals the second.
Each observation removes one bit of uncertainty about the pair.
If the task is to report the first bit under zero-one loss, the first
sensor permits zero error and the second leaves error $1/2$. Changing
the task to the other bit reverses the ranking. Neither sensor can
simulate the other [@sec:experiment_risk_order].

This example helps distinguish three questions about a channel.

- **Can it preserve a particular comparison?** For two finite input
  laws $p\ll q$, preservation of KL is equivalent to the existence of a
  common reverse channel recovering both. The posterior discrepancy in
  [@sec:gap_analysis] also quantifies the loss when exact recovery fails.
- **Can it preserve all members of a family?** In a finite scalar
  exponential family with positive base weights and a fixed channel,
  preservation of Fisher information at one parameter suffices. The
  statistic must be constant among inputs that can produce the same
  output. This makes one reverse channel valid for the entire family.
  A smooth curve outside that class can preserve the score at one
  point while hiding a second-order change [@sec:fisher_after_observation].
- **Can it replace a different sensor in every decision?** Directed
  deficiency minimizes the largest total variation error across truths
  when postprocessing the first experiment to simulate the second.
  For finite experiments this minimum equals the maximum excess Bayes
  risk over priors and losses in $[0,1]$. A single prior suffices for an
  exact order test if it charges every truth and we compare **all**
  convex functions of the posterior [@sec:experiment_risk_order].

The quantifiers explain why equal mutual information could not settle
the two-bit comparison. It gives one averaged number for one prior.
An experiment that can replace another must also work for the loss
that distinguishes them.

## What changes with the decision rule? {#sec:decision_limits_discussion}

In the repeated-bit model the sensor is fixed and the agent's
information changes. With uniform preferences the second exact reading
has a pragmatic cost of $\log 2$ and no additional information value.
Reusing the original prior instead credits another $\log 2$ of
information. Only the first calculation conditions on what the agent
has already seen [@sec:adaptive_transcript].

In the sensor-purchase problem the first reading changes what the agent
can do. A free observation reveals which of two paid sensors will
identify the target. The cheaper sensor works in group zero and costs
$1/8$. The other works in group one and costs $1/4$. Because both
groups have probability $1/2$, buying the appropriate sensor after
observing the group costs $3/16$. Committing in advance to the cheaper
sensor and stopping in the other group costs $1/16+1/4=5/16$.
The Bellman proof establishes optimality in the two policy classes
[@sec:finite_adaptive_prices]. These values use purchase prices and
zero-one report loss. They are distinct from the EFE calculation.

The same distinction matters when evaluating a learning agent.
In [@sec:feedback_recognition] an agent can reduce its measured
recognition error while using exactly the same inference rule.
The policy changes which reports it encounters. A comparison under
a common report distribution would isolate recognition performance.
Evaluating both controllers under their own trajectories answers the
separate question of how much the change is worth in use.

There is a related choice in path optimization. Weighting a passive
path law by an exponential of its total cost and normalizing globally
can change the initial marginal. If an experimenter fixes that marginal,
the optimization must respect it [@sec:path_control_initial]. If the
experimenter also prescribes the final law, the endpoint coupling
becomes part of the solution [@sec:finite_bridge_scaling]. The admissible
laws determine the comparison.

## How much can a belief move before a choice changes? {#sec:policy_margin_discussion}

A small change in a belief can reverse a close decision. To quantify
"small", fix two policies with losses $L_A$ and $L_B$ on the same finite
state space. Write $d=L_B-L_A$ and $g(p)=\sum_s p_s d_s$. Policy A has
lower expected loss exactly when $g(p)>0$. If $\ell\le d_s\le u$, then

$$
|g(q)-g(p)|\le (u-\ell)\,\mathrm{TV}(p,q),
\qquad \mathrm{TV}(p,q)=\tfrac12\sum_s|q_s-p_s|.
$$ {#eq:belief-tv-lipschitz}

To see why the **range of the difference** appears, subtract
$(u+\ell)/2$ from every $d_s$. The change in score is unaltered
because both laws have mass one. Each centered term has magnitude at
most $(u-\ell)/2$. The triangle inequality gives the bound. Thus A
remains strictly better throughout the closed ball of radius $r$ if
$g(p)>(u-\ell)r$. Adding any common state-dependent cost to both
policies leaves the test unchanged.

When the extrema are distinct and an upper-end state holds at least
$r$ mass, moving $r$ from it to a lower-end state attains the full
drop. Equality in the margin test then permits a tie. With less mass
available at the top, the test can be conservative.

A sharper calculation accounts for the available mass. Let $\ell$
be the minimum of $d$, and choose a threshold $c\ge\ell$ satisfying
$p(d>c)\le r\le p(d\ge c)$. Then

$$
\min_{\mathrm{TV}(p,q)\le r} g(q)
=\sum_s p_s\min(d_s,c)-(c-\ell)r.
$$ {#eq:clipped-gap-minimum}

Indeed, the range bound applied to the capped score gives a lower
bound on every feasible gap. To attain it, remove all mass above $c$,
take the remaining amount from the states tied at $c$, and place the
removed mass at a minimizer. When $c=\ell$, this construction can
spend less than the allowed budget.

For example, let $L_A=(1,1,0)$ and $L_B=(0,2,3)$, so that
$d=(-1,1,3)$. Starting at $p=(0.20,0.70,0.10)$ gives $g(p)=0.80$.
At $r=0.20$ the bound reaches zero. But only $0.10$ can move from
the third state. Moving another $0.10$ from the second state gives
$q=(0.40,0.60,0)$ and a gap of $0.20$. This is the minimum because
$g(q)=1-2q_1+2q_3$ and $q_1\le 0.40$. The first tie occurs at
$r=0.30$, at $(0.50,0.50,0)$.

This comparison holds the losses fixed. If a policy score includes
information gain that is recomputed from the belief, its change needs
a separate bound. The supplemental Lean study in
\texttt{specs/robust-policy-margins} treats the finite comparison
separately from the main catalogue.

**When the information gain moves.** For one-step expected free energy
we can keep the gain inside the comparison. Let $p$ and $q$ be two
initial beliefs. Hold the transition $T_a$ of policy $a$, the likelihood
$L$ and the positive preference law $C$ fixed. Write $K_a=T_a L$ in
row-vector order and assume $m_a=pK_a$ is positive on each outcome.
Let $H$ denote entropy and $H(v,w)$ the cross-entropy of $v$ against $w$,
in nats. For an initial state $s$, form the score

$$
t_a(s)=H(K_a(s),C)-H(K_a(s),m_a)+
       \sum_x T_a(s,x)H(L(x)).
$$ {#eq:statewise-action-score}

Averaging over $q$ makes both cross-entropies depend on $qK_a$.
Subtracting $H(qK_a)$ in place of $H(qK_a,m_a)$ adds exactly
$D_{\mathrm{KL}}(qK_a\Vert m_a)$. Thus the one-step expected free energy
is $G_a(q)=\mathbb E_q[t_a]+D_{\mathrm{KL}}(qK_a\Vert m_a)$.
The ambiguity term averages likelihood entropies at the next state,
even when the transition is random.

For the gap $G_b-G_a$, the divergence of $b$ helps the lower bound.
The divergence of $a$ can reduce it. Put $d=t_b-t_a$, let
$\ell=\min_s d(s)$ and let $w_y$ bound the range of the $y$th column
of $K_a$. If $\mathrm{TV}(p,q)\le r$, the outcome shift is at most
$w_y r$ in that column. Bounding the divergence by the sum of squared
shifts divided by baseline probabilities gives, for every $c\ge\ell$,

$$
G_b(q)-G_a(q)\ge
\mathbb E_p[\min(d,c)]-(c-\ell)r-
r^2\sum_y\frac{w_y^2}{m_a(y)}.
$$ {#eq:robust-efe-gap-bound}

A positive right side certifies a strict preference for $a$. A
nonpositive bound leaves the ranking undecided. For example, observe a
binary next state perfectly, with uniform preferences and a uniform
starting law. Policy $a$ copies the initial state. Policy $b$ resets it
to $(3/4,1/4)$ independently of that state. The tangent gap is constant,
about $0.1308$ nats, but the first tie occurs at $r=1/4$. Beyond it,
more concentrated beliefs favor the reset. Freezing the information
gain at its initial value would miss that reversal.

## What does relaxation measure? {#sec:relaxation_limits_discussion}

When a chain starts at its invariant law, KL to that law stays zero.
The ordered sequence of states can still provide information about the
direction of time. On a stationary biased three-cycle, comparing the
forward law to a reverse experiment using the same transition matrix
costs $n\log(2)/4$ in KL over $n$ transitions. Using the stationary
adjoint instead gives zero [@sec:sampled_currents]. For a one-way cycle
in continuous time, every positive sampling interval gives a finite
comparison, but dividing by the interval and sending it to zero gives
an infinite rate. Thus the choice of reverse experiment and the
sampling interval both matter even when all one-time marginals agree.

## Maturity assessment of the Mathlib ecosystem {#sec:maturity_assessment_of_the_mathlib_ecosystem}

The distinction between built-in results and mathematical work in the
project is clearest in these examples. Mathlib provides measure KL,
conditional probability, matrix exponentials and differentiation. The
proofs in FEP_Formal specify the experiment, show which events have
positive mass and identify equality cases. The semantic review classifies
{{semantic_dispositions.formalized}} of {{total_topics}} topics as directly
formalized at their stated scopes. The `mathlib_status` field separately
records the intended compilation status of each canonical body.

### Coverage by area {#sec:coverage_by_area}

The generated coverage report lists the distribution of topics,
definitions and declarations by area. Some mathematical developments
span several areas. For instance, posterior reconstruction appears in
both an information inequality and a decision problem. Sharing that
construction warrants comparing the statements. Establishing an
implication between them requires a proof.

### Module-level maturity and compilation outcomes {#sec:module_level_maturity}

The module table in `docs/formalism-coverage.md` records actual Lean
imports. It cannot establish that one scientific conclusion follows
from another. The rendered topic compilation rate is
`{{compile_rate.total}}` from evidence kind `{{verify.evidence_kind}}`.

### Where the proof needs more than a library lemma {#sec:mathlib_frontier_20_percent}

For arbitrary probability measures, the variational representation in
[@sec:bounded_kl_tests] expresses KL as a supremum over bounded
measurable tests. A finite value alone does not provide a maximizing
test. A point mass relative to a fair bit has divergence $\log 2$,
yet no bounded test attains it. A bounded maximizer of the real
objective requires a density ratio bounded above and bounded away
from zero almost everywhere under the reference law. The proof of the
supremum and the proof of attainment therefore have different domains.

### Remaining mathematical obligations {#sec:identified_mathlib_gaps}

For a time-homogeneous finite rate generator $Q$, the matrix $e^{tQ}$
gives transition probabilities for $t\geq 0$. To realize this semigroup
as a jump process, one needs a probability law on right-continuous
paths with left limits. Its finite-dimensional distributions must agree
with the initial law and transition kernels. A diffusion would need a
different construction.
The selected Gaussian transition families [@sec:h2_semigroups] supply
additional examples at the kernel level. These are questions about the
scope of the constructions in this paper. A missing proof here supplies
no evidence that a lemma is absent from Mathlib.

### A test for extending a result {#sec:maturity_roadmap}

An extension should identify which feature of the existing argument
survives a change of model. For example, a finite partition can refine
an observation while leaving the underlying state unchanged. Before
using a sequence of such partitions to approximate a continuous
observation, one needs a convergence theorem for the quantity being
studied. The sampled path example shows why convergence of each
probability separately can be insufficient for an expression involving
logarithms.

### Comparison to other Mathlib formalization projects {#sec:comparison_other_formalisation_projects}

The projects in [@pfr2023lean; @scholze2022liquid] illustrate the use
of reusable, kernel-checked mathematical libraries. Here the question
for a reviewer is often whether a theorem can be applied across two
model descriptions. Equality conditions and explicit failure cases give
a way to assess that transfer alongside the proof itself.
