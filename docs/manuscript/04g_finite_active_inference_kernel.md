## A Checked Finite FEP and Active-Inference Kernel {#sec:finite_active_inference_kernel}

The catalog's {{total_topics}} topic bodies are deliberately heterogeneous. To test whether their central ideas can inhabit coherent formal substrates, the package maintains an explicit resource manifest containing reusable foundations, leaf cross-topic compositions, and an import-only aggregate. The foundations contribute {{formalism.metrics.foundation_theorems}} checked declarations, while all maintained formal resources contribute {{formalism.metrics.formal_resource_theorems}} declarations. These declarations are counted separately from the {{formalism.metrics.topic_theorems}} topic theorems, so the reported total of {{formalism.metrics.theorems}} cannot hide duplication between generated examples and the reusable kernel.

The kernel follows the finite-state presentation common in discrete active inference [@dacosta2023bayesian], but it does not treat finiteness as evidence for an unrestricted FEP. Every probability carrier records nonnegativity and normalization; every logarithmic identity states its support hypotheses; every posterior states positive evidence; every asymptotic result states its integrability and independence assumptions. This is also a response to critiques that blanket, stationarity, and inference claims can become stronger than their premises [@biehl2021critique].

![One deterministic numerical witness for each expanded formal family. The panels exercise reconstruction, normalization, update, rank, contraction, and concentration boundaries, but they are explanatory projections rather than proof receipts.](../../output/figures/formal-kernel-dashboard.png){#fig:formal_kernel_dashboard height=80%}

[Open the offline interactive validation dashboard.]({{publication.repository_url}}/blob/{{source.published_ref}}/docs/formal-kernel-dashboard.html) Its filters expose all {{expansion_families}} family diagnostics, while accessible tables retain the exact parameters, theorem mirrors, typed per-check relations and tolerances, and boundary observations without requiring a network connection.

### Probability and information carriers {#sec:finite_kernel_probability_information}

`FEP.FiniteLaw α` stores a real mass function with proofs of

$$
p(x)\ge 0,\qquad \sum_{x\in\alpha}p(x)=1.
$$ {#eq:kernel_carrier_axioms}

Point masses, uniform laws, independent products, marginals, and deterministic pushforwards preserve this carrier. `FEP.FiniteKernel α β` similarly stores normalized rows. Its identity kernel and sequential composition satisfy left identity, right identity, and associativity, while predictive propagation satisfies the matching identity and composition laws. Consequently, multi-step prediction is not a fresh normalization argument at each horizon; it is inherited from a checked kernel algebra.

The information layer uses Mathlib's zero-safe `Real.negMulLog` and `InformationTheory.klFun`. It proves entropy nonnegativity, KL nonnegativity, support-free separation for normalized finite laws, conditional KL separation under positive input-law support but without reference-row support, cross-entropy identities, exact prior--kernel KL chain rules, marginal KL domination, independent-product KL additivity, entropy chain and product laws, and support-free mutual-information separation. The logarithmic identities and chain laws retain the positive-reference assumptions used by their derivations. This matters because the real-valued definition is totalized: for disjoint Boolean point masses its cross-entropy is zero and its KL value is one, not positive infinity. For a finite joint law $J$ with marginals $J_X$ and $J_Y$, the separation theorem states

$$
I(J)=0 \quad\Longleftrightarrow\quad J=J_X\otimes J_Y.
$$ {#eq:kernel_mi_separation}

Both directions in [@eq:kernel_mi_separation] hold when some marginal atoms have zero mass (`mutualInformation_eq_zero_iff`).

### When can an observation be reversed? {#sec:finite_channel_recovery}

Consider two input laws $p,q$ and one observation channel $K$. Assume
$p\ll q$, meaning $q(x)>0$ whenever $p(x)>0$. A statistician who knows
$q$ can construct the reverse channel
$R_q(x\mid y)=q(x)K(y\mid x)/(qK)(y)$ at each occupied output. An
arbitrary probability row completes it elsewhere. Applying $R_q$ to
$qK$ always returns $q$. How well does the same rule recover $p$?

Write $R_p$ for the reverse under $p$. Compute the KL divergence of the
two input--output joint laws in both orders. Conditioning on the input
cancels the common channel. Conditioning on the output gives

$$
\begin{aligned}
D(p\Vert q)-D(pK\Vert qK)
 &= \sum_{y:(pK)(y)>0}(pK)(y)\,
       D(R_p(\cdot\mid y)\Vert R_q(\cdot\mid y))\\
 &\ge D(p\Vert (pK)R_q).
\end{aligned}
$$ {#eq:finite_recovery_gap}

The inequality follows by forgetting $y$ in two joint laws that have the
same output marginal $pK$ and different reverse rows. Thus zero loss
forces recovery. Conversely, if any channel recovers both inputs, data
processing in each direction forces equality. These steps are
`finiteKL_gap_eq_posterior`, `finiteKL_recovery_le_gap` and
`finiteKL_eq_iff_common_reverse` in `FEP.DecisionRisk`.

For $q=(1/4,1/4,1/2)$, merge the first two atoms. The reverse splits
the merged mass equally. Both $(1/8,1/8,3/4)$ and $(1/4,0,3/4)$ give
that output mass $1/4$. Only the first is recovered. In the second
case the conditional loss is $\log 2$ on this output, hence
$(\log 2)/4$ overall. The support assumption in [@eq:finite_recovery_gap]
matters. Start instead from opposite point masses. Send the first to
a fixed report and the second to that report with probability $1/4$.
The totalized real KL increases from $1$ to $\log 4$
(`disjoint_contraction_fails`). Native KL decreases from infinity.

### Variational inference and the evidence bound {#sec:finite_kernel_vfe}

A single `GenerativeModel Policy State Outcome` owns the initial state law, policy-conditioned transition, likelihood, preferred-outcome law, and policy prior. From that carrier the library derives predicted states, predicted state--outcome joints, predicted outcomes, and exact posterior states. Bayes reconstruction is an equation, not a prose contract:

$$
Q(s\mid o,\pi)P(o\mid\pi)
=Q(s\mid\pi)P(o\mid s).
$$ {#eq:kernel_bayes_reconstruction}

For any recognition law $R$ and positive-evidence outcome, posterior-form variational free energy is

$$
F[R,o,\pi]
=D_{\mathrm{KL}}\!\left(R\,\middle\|\,P(s\mid o,\pi)\right)
-\log P(o\mid\pi).
$$ {#eq:kernel_vfe_posterior}

The checked theorems prove, from the definition in [@eq:kernel_vfe_posterior], $-\log P(o\mid\pi)\le F[R,o,\pi]$, equivalently $-F[R,o,\pi]\le\log P(o\mid\pi)$. The exact posterior attains the bound, and equality is equivalent to $R=P(s\mid o,\pi)$ even when the posterior has zero-mass states. Thus the package contains a genuine variational minimization result rather than only a definition named “free energy.”

### Expected free energy, policy selection, and planning {#sec:finite_kernel_efe}

Fix a policy $\pi$. Let $m$ be its predicted outcome law, $c$ the
preference law and $L$ the likelihood. The one-step decomposition needs
only $m\ll c$. Indeed, the information gain is $H(m)-H(O\mid S)$
even when some states or outcomes are impossible. Subtracting this gain
from the expected negative log preference gives

$$
G(\pi)=\text{pragmaticCost}(\pi)-\text{epistemicValue}(\pi)
=\text{risk}(\pi)+\text{ambiguity}(\pi),
$$ {#eq:kernel_efe_decomposition}

where risk is $D(m\Vert c)$ and ambiguity is the predicted-state
average of the row entropies of $L$. Both are nonnegative. Their sum
vanishes exactly when $m=c$ and each occupied state has a point-mass
likelihood. This is `expectedFreeEnergy_eq_zero_iff_of_relativeSupport`
in `FEP.EFEPolicy`. This is one choice of objective and sign convention
[@millidge2021whence; @champion2026reframing].

Take $m=c=(1/2,1/2,0)$. Revealing the state gives score zero. Replacing
each occupied row by the same fair draw leaves the prediction unchanged
and raises the score to $\log 2$. Now keep the revealing channel but
forbid the second outcome by setting $c=(1,0,0)$. The totalized real
logarithm assigns zero to $\log 0$, so the pragmatic cost is zero and
the real score is $-\log 2$. The native extended score is infinite
(`sparseEFE_forbidden`). Applying `ENNReal.ofReal` to that negative
real score would instead give zero.

A separate choice concerns how to weight policies. The prior-weighted
Boltzmann law is

$$
Q(\pi)\propto P(\pi)\exp[-\gamma G(\pi)]
$$ {#eq:kernel_boltzmann_policy}

For finite real scores, every exponential factor in
[@eq:kernel_boltzmann_policy] is strictly positive. A policy has positive
posterior mass exactly when its prior mass is positive. This property
concerns the policy prior. The predictive support condition in
[@eq:kernel_efe_decomposition] concerns outcome preferences.
Equal-prior policies are ordered antitonically by EFE for nonnegative precision, a finite MAP policy exists, and an EFE minimizer exists. An action interface requires each emitted action to recover its policy's transition. The resulting infer--select--act joint is normalized, factors into posterior policy mass and action-state kernel mass, and has exactly the advertised policy and action marginals. A symmetric two-policy, two-state, two-observation model has uniform predictions, zero preference risk, and EFE equal to uniform Boolean entropy. Because both policies have equal EFE, changing the prior changes the posterior mass of `true` from $3/4$ to $1/4$ at every precision, pinning the prior term numerically.

For temporal depth, a list of policies composes the transition kernels chronologically. Empty plans preserve the initial law; concatenated plans obey prefix--suffix prediction; and a positive-mass terminal observation yields an exact planned posterior reconstruction. A second recursion updates the predicted state law after every stage and accumulates stage-dependent EFE. Its value decomposes exactly at every plan concatenation and is nonnegative under a recursive stagewise support contract. This carrier is finite-horizon and open-loop. The controlled-Markov foundation first adds an exact two-stage observation-dependent feedback witness. The later `FEP.PolicyTrees` foundation defines arbitrary finite-depth observation-contingent trees on finite carriers, proves recursive Bellman optimality and optimizer existence, embeds open-loop plans, proves closed-loop weak dominance, and lifts the EFE decomposition treewise. It does not supply an infinite-horizon partially observed stochastic game or learn a posterior over trees.

<!-- decision-excerpt:begin -->

### What an observation is worth under a fixed loss {#sec:finite_decision_value}

Suppose an agent sees a signal and then takes one action. Keep the true
classes, available actions, and cost of each mistake fixed. How much loss can
the agent avoid by seeing the exact observation instead of a group label?
For a finite table, the answer follows by minimizing the loss at each level
of information.

Let $n_{oc}$ count cases with observation $o$ and true class $c$, with total
$N=\sum_{o,c}n_{oc}>0$. For each action $a$ in a finite, nonempty set, let $L(c,a)$ be its
nonnegative integer loss in class $c$. Then $d_o(a)=\sum_c n_{oc}L(c,a)$ is
the total loss from applying $a$ to row $o$. For a deterministic grouping $g$, the smallest empirical risks are

$$
\begin{aligned}
R_{\mathrm{fixed}} &= N^{-1}\min_a \sum_o d_o(a),\\
R_{\mathrm{group}} &= N^{-1}\sum_b \min_a \sum_{o:\,g(o)=b}d_o(a),\\
R_{\mathrm{fine}}  &= N^{-1}\sum_o \min_a d_o(a).
\end{aligned}
$$ {#eq:finite_decision_risks}

Every fixed rule is available to a decision maker who sees the group, and
every group rule is available to one who sees the row. Thus
$R_{\mathrm{fine}}\le R_{\mathrm{group}}\le R_{\mathrm{fixed}}$.
For an action chosen in a given group,
each row contributes a nonnegative excess over its own minimum. Their sum
vanishes exactly when that action minimizes every row in the group. Hence
grouping preserves the fine risk exactly when each group admits a common
minimizing action. Ties are allowed. Erasing the group label preserves the grouped risk
exactly when one action minimizes every group's aggregate loss. A zero-mass
row contributes zero for every action.

For a worked example, the actions are report A, report B, and defer. Their
losses are $(0,4,1)$ for true class A and $(6,0,1)$ for true class B.
Multiplying each observation's counts by these costs gives the action losses
in the last three columns of [@tbl:finite_grouped_losses].

| Observation | Group | Class A count | Class B count | Report A | Report B | Defer |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| First | 0 | 5 | 0 | 0 | 20 | 5 |
| Second | 0 | 0 | 3 | 18 | 0 | 3 |
| Third | 1 | 1 | 5 | 30 | 4 | 6 |

: Observation counts and action losses for the grouped decision. {#tbl:finite_grouped_losses}

With no observation, the optimal action is to defer in all 14 cases.
In group 0, reporting A costs 18, reporting B costs 20, and deferring costs
8. In group 1, reporting B costs 4. With the fine observation, the first
two rows each admit a zero-loss decision and the third still costs 4.

The gain from observing the group is $(14-12)/14=1/7$ loss units per case.
It comes entirely from the third row, where reporting B costs 4 instead of
the fixed action's 6. To locate the further gain from seeing the fine row,
subtract each row's minimum from the loss of the group action. The first
row contributes $5-0=5$, the second $3-0=3$, and the third $4-4=0$.
The sum accounts for all $(5+3+0)/14=4/7$ units per case saved by refinement.
Pooling the second and third rows instead leaves the fine loss at 4 because
reporting B minimizes loss in both ([@fig:grouped_decision_risk]). These
risks use the supplied counts and loss matrix. Predicting performance on
new cases requires a sampling model or separate observations.

#### Loss from grouping and noise {#sec:finite_grouping_noise}

![Minimum loss on the same 14 cases when the decision maker sees no row label, a group label, or the exact row. Deferring costs one unit per case. Group labels reduce total loss from 14 to 12, and fine labels reduce it to 4.](../../output/figures/grouped-decision.png){#fig:grouped_decision_risk width=100%}

A noisy signal allows a row to contribute to several outputs. Let
$K(s\mid o)$ be its distribution given row $o$, independent of the hidden
class conditional on that row. For each output $s$, choose an action $a_s$
minimizing $\sum_o K(s\mid o)d_o(a)$ over $a$. Write $m_o=\min_a d_o(a)$.
The identity $\sum_s K(s\mid o)=1$ lets us subtract the fine optimum row by
row. The resulting excess risk is

$$
R_{K}-R_{\mathrm{fine}}
 = \frac{1}{N}\sum_s\sum_o K(s\mid o)\bigl[d_o(a_s)-m_o\bigr].
$$ {#eq:finite_channel_excess_risk}

Each term is nonnegative. The penalty for using an output's action on a
particular row is weighted by the probability that the row produces that
output. Deterministic grouping sets $K(g(o)\mid o)=1$ and recovers the
three contributions above. For a noisy signal, equality holds precisely
when the rows reaching each output with positive probability share a
minimizing action. An impossible output contributes zero. Ties can change
which rows contribute how much under a chosen minimizing action, while
leaving the total excess unchanged. A signal that also reads the hidden
class can access extra information and falls outside this comparison.

What if the signal must preserve the optimum for *every* decision about the
input row? For finite nonnegative integer costs depending on the input and
action, the theorem `preserves_all_iff_separates` gives an exact test.
Every reachable output must identify a single input label. A decoder can
then recover the input and use its best action. Conversely, ask the decision
maker to guess the input itself, with unit loss for a wrong guess. Seeing the
input allows zero loss, and any output shared by two distinct inputs forces
an error on at least one of them. A fair coin illustrates the difference in
scope. Suppose the two inputs are equally likely, one action costs 1 and 2
on the respective inputs, and another costs 4 on both. The shared best action
retains its mean loss of $3/2$ after a fair coin replaces the input label.
Guessing the input from that coin, however, incurs error $1/2$.

The finite rational-channel result `optimalLossGap_eq_totalRegret` uses
nonnegative integer loss totals and channel weights with a common positive
row sum $D$. The decomposition also holds for any admissible output rule
when its incurred loss replaces the output optimum. On the count scale the fine
optimum is multiplied by $D$. Dividing the output excess by $ND$ gives
[@eq:finite_channel_excess_risk] in expected loss units per case.

#### The empirical joint as a prior {#sec:empirical_joint_prior}

What experiment realizes the count calculation as an expected loss? Take
the parameter to be the pair $\theta=(o,c)$ of observation slot and hidden
class. Put probability $n_{oc}/N$ on each pair. These masses sum to one and
define a finite prior $\pi$ on the pairs. The experiment $P$ reveals only
the first projection $o$. It returns that row with probability one even
though the loss depends on the hidden class $c$. A deterministic rule $h$
maps each reported row to an action. Its decision kernel $D_h$ puts all
its mass on that action. Composing the two kernels and averaging over the
prior yields

$$
\operatorname{avgRisk}(L,P,D_h,\pi)
 = \sum_{o,c}\frac{n_{oc}}{N}L(c,h(o))
 = \frac{1}{N}\sum_o d_o(h(o)).
$$ {#eq:empirical_native_expected_risk}

For example, suppose the action is to report A or B, with unit loss when
the report differs from the true class. [@tbl:finite_empirical_row_losses]
gives the counts and the loss of each action on each row.

| Observed row | Class A | Class B | Class C | Report A | Report B |
| --- | ---: | ---: | ---: | ---: | ---: |
| First | 3 | 1 | 0 | 1 | 3 |
| Second | 1 | 3 | 0 | 3 | 1 |
| Third | 1 | 1 | 0 | 1 | 1 |
| Fourth | 0 | 0 | 0 | 0 | 0 |

: Counts and action losses for the empirical decision, including a tied row and an empty row. {#tbl:finite_empirical_row_losses}

![Errors under two rules on the same ten cases. Switching from always reporting A to reporting B on the second row corrects three class B errors and introduces one class A error. The net reduction is two errors. The positive tie in the third row and the empty fourth row leave the total unchanged.](../../output/figures/empirical-risk.png){#fig:empirical_native_risk width=100%}

In [@eq:empirical_native_expected_risk], $N=10$. A constant report has
expected loss $5/10$ whichever action it takes. Reporting A on the first
row and B on the second lowers the loss to $(1+1+1+0)/10=3/10$
([@fig:empirical_native_risk]). Either
report on the third row gives the same loss on a positive-probability
event. The fourth row and class C have probability zero. Changing the rule
on the fourth row has no effect on its expected loss. Constructing the
joint prior requires only $N>0$, so these null events require no choice of
a conditional distribution.

The theorem `FEP.EmpiricalDecision.avgRisk_eq_expectedRisk` identifies
Mathlib's nonnegative extended-real average risk with the embedded
rational expectation in [@eq:empirical_native_expected_risk].
Its action space has measurable singletons and its losses are nonnegative
integers. The row-minimizing rule is chosen from a supplied nonempty finite
action list. Its comparison with other deterministic rules assumes they
take values in the same list. The worked specialization is
`FourByThree.worked_avgRisks`.

#### Drawing the class before the observation {#sec:empirical_class_conditional}

The same experiment can be described with the hidden class as its
parameter. First draw the class, then draw an observation from its
class-conditional law. Write $n_{\cdot c}=\sum_o n_{oc}$ for the number
of cases in class $c$. Its prior probability is
$\pi_c=n_{\cdot c}/N$. For a class with positive count, set
$K(o\mid c)=n_{oc}/n_{\cdot c}$. If its count is zero, choose any
probability distribution on the observation rows for that column. In both
cases the joint mass is

$$
\pi_c K(o\mid c)=\frac{n_{oc}}{N}.
$$ {#eq:empirical_class_conditional}

In the ten-case example the class priors are $(1/2,1/2,0)$. Given class A,
the four row probabilities are $(3,1,1,0)/5$. Given B they are
$(1,3,1,0)/5$. For class C, one kernel can always return the first row
and another can always return the fourth. These are different conditional
laws. Multiplication by C's zero prior makes both columns of joint masses
zero ([@eq:empirical_class_conditional], [@fig:empirical_class_conditional]).

![Conditional probabilities for the four observations and their corresponding joint masses. The two rightmost columns of the conditional panel are alternate choices for class C. Both give the single zero C column in the joint panel because the class prior assigns it mass zero.](../../output/figures/class-conditional.png){#fig:empirical_class_conditional width=100%}

For the rule that reports A, B, A, A across the four rows, an error given
A occurs only on the second row and has probability $1/5$. An error
given B occurs on the first or third row, with probability $2/5$.
Averaging the two class risks gives $(1/2)(1/5)+(1/2)(2/5)=3/10$.
More generally, a rule that randomizes its action after observing the row
has the same expected loss under both descriptions. The theorem
`classConditional_compProd` identifies the joint measure with the original
empirical prior after swapping the class and observation coordinates.
`classConditional_avgRisk` then equates the risks of every Markov decision
kernel for nonnegative extended-real loss measurable in the action for
each class. Taking infima gives `classConditional_bayesRisk`. The worked
theorem `FourByThree.worked_classConditional` gives Bayes risk $3/10$
under any choice of observation law for the absent class.

#### Optimal risk with randomized decisions {#sec:empirical_randomized_rules}

Mathlib's `bayesRisk` takes the infimum over randomized Markov decision
kernels. Suppose now that the action space is finite and the list contains
every action. At a given row, any randomized rule averages the listed
actions' losses, so it cannot improve on their minimum. Applying this
bound row by row gives $3/10$ for the example, even with randomization.
If the experiment always reports the same single output, averaging whole-table
losses gives the fixed optimum $1/2$. The theorems `bayesRisk_eq_countRisk`
and `bayesRisk_erased_eq_countRisk` identify the two Bayes risks with the
corresponding minimum loss counts divided by $N$. Their specialization
`FourByThree.worked_bayesRisks` gives both values for this table. For a
general Markov garbling of the row, the inequality in [@sec:h2_composed]
also applies to this empirical prior.

<!-- decision-excerpt:continue -->

#### Does a second reading reduce uncertainty? {#sec:repeated_erasure_observations}

A sensor reads a fair hidden bit. It reports the correct bit with
probability $1/2$ and the erasure symbol $e$ otherwise, with the same
erasure probability for either truth. Under unit cost for a wrong guess,
a reported bit incurs zero error. Given $e$, both truths still have
posterior probability $1/2$. The minimum error from one reading is
therefore $(1/2)(1/2)=1/4$.

Draw two reports independently **conditional on the same truth**. Their
conditional law is $K_2(y,z\mid t)=K(y\mid t)K(z\mid t)$. Summing
over $z$ recovers $K(y\mid t)$, so the observer with both readings can
always use a rule that only looks at the first. Any rule that reads a
visible bit is correct whenever at least one report reveals it. The
double erasure has probability $1/4$ and leaves the prior unchanged.
Thus the pair has minimum error $1/8$.

Another recording device simply copies the first reading into a second
field. Both fields have the same individual law as before. Their joint
law is concentrated on the diagonal, so they erase together with
probability $1/2$. The minimum error stays at $1/4$. The two experiments
put their uncertain cases in the same cell of [@fig:paired_erasure_risk]
but assign that cell different mass.

![Joint probabilities of the paired reports after averaging over the fair bit. Rows are first readings and columns are second readings. In the outlined cell both readings erase, and any guess has conditional error one half.](../../output/figures/repeated-erasure.png){#fig:paired_erasure_risk width=100%}

More generally, let each reading erase with probability $u$ and assume
the erasure pattern has the same distribution under either truth. If
$r$ is the probability of a double erasure, minimum error is $r/2$.
The two marginal erasure probabilities allow
$\max(0,2u-1)\le r\le u$. Independent erasures give $r=u^2$, while
copying the report gives $r=u$. For $u=1/2$ one can even arrange for
exactly one reading to erase on every trial. Then the two marginals are
unchanged and minimum error is zero.

The native examples `HalfErasure.one_risk` and `HalfErasure.two_risk`
give $1/4$ and $1/8$ even with a third, impossible truth whose observation
law is arbitrary. For any sensor, `bayesRisk_copy_eq` identifies the risk
of seeing the diagonal pair with the risk of seeing the original report.

#### How many independent readings help? {#sec:erasure_horizon}

Start with a single fair hidden bit and record $n$ readings of that same
bit. At each reading, independently conditional on the truth, the device
erases with probability $e$ and otherwise reveals the bit without error.
The observable record includes the erasures. As soon as any reading
reveals a bit, all compatible truths agree with it. If every reading
erases, both truths have likelihood $e^n$ for that record. Under zero–one
loss the minimum guessing error is therefore
$$
R_n^{\mathrm{ind}}=\tfrac12 e^n.
$$ {#eq:independent_erasure_horizon}

At horizon zero the record is empty under both truths, and its
probability is one. The optimal error is $1/2$ even for a sensor with
$e=0$, in agreement with the empty-product convention $e^0=1$.
For $n\ge1$, copying the outcome of one reading $n$ times gives
$R_n^{\mathrm{copy}}=e/2$. When $e=1$ every report erases and both
experiments retain error $1/2$. When $e=0$, the first reading suffices
in either experiment.

At $e=1/2$ and $n=3$, three independent readings have zero, one, two or
three visible bits with respective probabilities $(1,3,3,1)/8$.
Only the first event contributes errors, giving $1/16$. Three copies
have zero or three visible bits with probabilities $1/2$ each and
retain error $1/4$. Thus at horizon three the two designs have
the same expected number of visible bits, $3/2$, yet different
probabilities of learning the truth ([@fig:erasure_horizon]).

![Minimum fair-bit error from zero through five half-erasure readings, together with the distribution of the number of visible reports at horizon three. Both designs average 1.5 visible reports at that horizon. Their probabilities of having no visible bit are one eighth and one half.](../../output/figures/erasure-horizon.png){#fig:erasure_horizon width=100%}

If erasure probabilities differ between truths, a blank can itself be
evidence. For example, take $e_0=1/4$ and $e_1=3/4$ under the same fair
prior. Two independent blanks have probability $(1+9)/32=5/16$ and
give posterior probability $9/10$ to bit one. Reporting one then errs
only on the bit-zero, double-blank event, whose mass is $1/32$.
In general the all-blank row contributes
$\min(e_0^n,e_1^n)/2$. Every other reachable row reveals the truth.
The native theorem `fresh_risk` proves this expression for every
horizon and allows an arbitrary observation law at a third, impossible
truth. Its common-rate specialization `fresh_common_rate` gives
[@eq:independent_erasure_horizon]. The positive-horizon counterpart
for copies is `copied_common_rate`.

#### When should the observer pay for another reading? {#sec:paid_erasure_stop}

A reading now costs $c>0$ whether it reveals the hidden bit or erases.
The observer can stop and guess before buying the next reading. Assume
a fair prior and unit cost for a wrong guess. Readings are conditionally
independent given the bit, with erasure rates $e_0,e_1$. At a history of
blanks let $w_0,w_1$ be the unnormalized joint masses of that history
with each truth. Stopping costs
$\min(w_0,w_1)$. Buying a reading incurs the fee at the entire history
mass. A reveal resolves the truth and a blank changes the weights to
$(w_0 e_0,w_1 e_1)$. With $h$ readings available, the optimal remaining
loss on this mass scale obeys

$$
V_0(w_0,w_1)=\min(w_0,w_1),\qquad
V_{h+1}(w_0,w_1)=\min\!\left\{V_0(w_0,w_1),\;
c(w_0+w_1)+V_h(w_0e_0,w_1e_1)\right\}.
$$ {#eq:paid_erasure_bellman}

At the root the weights are $(1/2,1/2)$, so [@eq:paid_erasure_bellman]
gives expected total loss directly. Let $e_0=e_1=1/2$, $c=1/8$ and
the horizon be three. The observer buys the first reading for sure, the
second with probability $1/2$, and the third with probability $1/4$.
The expected fee is $(1+1/2+1/4)/8=7/32$. The remaining guessing error
is $1/16$, so the optimum is $9/32$. Buying all three even after a reveal
incurs the same error and raises total loss to $7/16$. When the price
is $1/4$, stopping at a blank and buying one more reading tie. At a
higher price immediate stopping is optimal.

The optimal policy can also stop before the horizon while the bit is
still unknown. Take $e_0=1/4$, $e_1=3/4$, $c=1/16$ and a horizon of
four. After $k$ blanks, reporting one has conditional error $1/(1+3^k)$.
Observing one more reading and then guessing saves $3/[4(1+3^k)]$ in
conditional expected error. The savings decrease with $k$. The first
three exceed the fee, while the fourth saves only $3/112$.
The optimal rule stops at the first reveal or after three blanks. It
pays for $1+1/2+5/16=29/16$ readings on average, leaving expected
fees $29/256$ and error $1/128$ for a total of $31/256$
([@fig:paid_erasure_stopping]).

The value of one more reading can itself depend on later opportunities.
Keep the same erasure rates, give bit zero prior probability $4/5$, and
charge $1/12$. Stopping now costs $1/5$, while buying one reading and
then guessing costs $7/30$. With two opportunities, buying the first
and buying the second only after a blank costs $13/80$, less than $1/5$.
In `PaidReading.lean`, `value_le_score` and `optimal_attains` prove
optimality over finite policy trees. The Std results `fair_eighth`,
`interior_stop` and `lookahead_reversal` check the three numerical examples.

![Expected guessing error and reading fees under three policies with equal erasure rates, followed by the conditional value of another reading when bit-zero and bit-one erasure probabilities are one quarter and three quarters. After three blanks the expected error saved falls below the fee.](../../output/figures/paid-observation-stopping.png){#fig:paid_erasure_stopping width=100%}

<!-- decision-excerpt:end -->

#### Choosing an instrument after a reading {#sec:finite_adaptive_prices}

In [@eq:paid_erasure_bellman] the next instrument is fixed. Suppose
instead that history $h$ determines a finite menu $S(h)$. A purchase
$s$ costs $c_s\geq 0$ and returns a fresh signal from $K_s$ conditional
on the fixed truth $\theta$. Define the branch weights
$w^y_\theta=w_\theta K_s(y\mid\theta)$. With a finite nonempty set of
reports and nonnegative terminal loss $\ell$, the stopping cost is
$V_0(h,w)=\min_a\sum_\theta w_\theta\ell(\theta,a)$. The alternatives
with $n+1$ readings left are

$$
\begin{aligned}
B_s(h,w)&=c_s\sum_\theta w_\theta+
             \sum_y V_n(h\cdot(s,y),w^y),\\
V_{n+1}(h,w)&=\min\bigl(\{V_0(h,w)\}\cup
                  \{B_s(h,w):s\in S(h)\}\bigr).
\end{aligned}
$$ {#eq:finite_adaptive_menu}

In [@eq:finite_adaptive_menu], an empty menu leaves only stopping.
A zero-mass branch contributes zero without any division by its mass.
For a fixed legal tree, the cost at each truth is a coefficient
independent of $w$. The score is their weighted sum, so minimizing
over the finite set of trees gives a concave, positively homogeneous
function of $w$. A deterministic tree attains it. In the finite decision
study, `Menu.bellman` and `Menu.linear_envelope` establish these facts
in `FEP.ReadingHorizon`. For the prescribed erasure schedule,
`TicketMenu.optimal_scaled` recovers the same mass units by dividing
the integer optimum by the product of the ticket denominators.

Let group and target be independent fair bits. A free signal reveals
the group. The observer may then guess the target or buy one reading.
Sensor A reveals the target in group zero for $1/8$. Sensor B does so
in group one for $1/4$. Each returns a blank outside its own group.
Under unit error loss, guessing costs $1/2$ conditionally in either
group. The following tree lists the conditional costs of all three
decisions once the free signal arrives.

```mermaid
---
config:
  theme: base
  themeVariables:
    primaryColor: "#ffffff"
    primaryBorderColor: "#000000"
    primaryTextColor: "#000000"
    lineColor: "#000000"
    edgeLabelBackground: "#ffffff"
    secondaryColor: "#ffffff"
    tertiaryColor: "#ffffff"
---
flowchart LR
    G{"Free group signal"} -->|"Probability 1/2"| Z["Group 0"]
    G -->|"Probability 1/2"| O["Group 1"]
    Z --> A(["Buy A = 1/8"])
    Z --> B["Buy B = 3/4"]
    Z --> S["Stop = 1/2"]
    O --> S
    O --> C["Buy A = 5/8"]
    O --> D(["Buy B = 1/4"])
    classDef best fill:#fff,stroke:#b00000,color:#b00000
    class A,D best
```

*Conditional cost after a free group signal. Rounded boxes mark the cheapest decision, A in group zero and B in group one. A mismatched sensor incurs its fee plus the guessing loss.*

Choosing the matching sensor costs $(1/8+1/4)/2=3/16$ in expectation.
Committing to A in advance and stopping in group one costs
$(1/8+1/2)/2=5/16$. Committing to B costs $3/8$. The option to select
the instrument after the first signal saves $1/8$ against the best
commitment. Raising B's price to $1/2$ makes buying and stopping equally
good in group one (`GroupTarget.adaptivity_gap` and `GroupTarget.price_tie`).

### Blanket factorization and dynamics {#sec:finite_kernel_blankets}

The static blanket carrier constructs

$$
P(b,i,e)=P(b)P(i\mid b)P(e\mid b).
$$ {#eq:kernel_blanket_factorization}

At positive blanket mass, division by $P(b)$ yields the exact conditional product. Independently, the blanket-indexed conditional law has zero internal--external mutual information. This gives a concrete finite conditional-independence witness and strengthens the catalog-level bridge between blanket partitions and conditional independence. The later `FEP.NativeBlanket` foundation embeds this carrier into native measures and kernels, transfers singleton masses, expectations, and prediction, and proves Mathlib's `CondIndepFun` for the embedded static joint plus measurable endpoint coarsening and rowwise factorized transitions. It still does not prove that arbitrary dynamics admit or preserve a blanket under arbitrary mixtures.

The dynamic carrier makes the permitted dependency graph part of the transition type: internal and active updates see the current internal--sensory pair, while sensory and external updates see the current external--active pair. Their product is a normalized four-component transition with an exact factorization theorem. Every transition row is equal to a static joint derived from the current state; under positive next-blanket mass it therefore inherits conditional factorization and zero conditional mutual information. A Boolean witness changes state with probability one, ruling out a vacuous identity-only realization. These are row-wise results and do not assert stationarity or preservation after an arbitrary prior mixture.

### Geometry and asymptotics {#sec:finite_kernel_geometry_asymptotics}

A $d$-dimensional centered score field induces a symmetric Fisher matrix and a Gram metric. Positive semidefiniteness is unconditional; positive definiteness requires full support and score identifiability; pullback positivity additionally requires an injective Jacobian; and composite Jacobians obey a functorial pullback law. Matrix lowering is proved equal to the original expected-score metric. When the Fisher matrix is invertible, the library constructs the inverse-Fisher natural gradient and proves its matrix duality, metric duality, Fisher-energy identity, and uniqueness. An interior Bernoulli model realizes the one-dimensional case with Fisher entry $1/[p(1-p)]$ and natural-gradient scaling $p(1-p)$; at $p=1/2$ its scores are $\pm2$ and its Fisher entry is four. A duplicated-score two-parameter model supplies the opposite witness: an all-four Fisher matrix, a nonzero null tangent, zero Fisher norm, and failed identifiability. The nondegeneracy premises are therefore mathematically active.

For data, the topic-independent foundation instantiates Mathlib's almost-sure strong law for Boolean indicators and finite-atom indicators. Integrability, pairwise independence, and identical distribution remain theorem premises. It proves raw empirical-rate convergence, simultaneous convergence of every atom outside one null set, convergence of the whole finite empirical law in $L^1$, and convergence of empirical expectations and their absolute errors for every real observable on the finite carrier. The Laplace-smoothing transfer is separately proved in a composition leaf because it consumes fep-036. These are asymptotic consistency results. The learning family adds scoped finite-sample concentration and regret statements; the later empirical-risk family connects the exact Laplace estimator to finite-law squared/Brier-risk transfer and concentration-event containment. Neither surface proves posterior contraction, minimax optimality, empirical calibration, or empirical adequacy for an observed data set.

### What the kernel proves—and what it does not {#sec:finite_kernel_boundary}

The kernel makes several high-value seams executable in one carrier: Bayes reconstruction, the variational evidence bound, both EFE decompositions, policy normalization and action pushforward, horizon composition, blanket conditional information, Fisher raising/lowering, and strong-law consistency. The numerical dashboard above complements this deductive surface with one diagnostic for each later expansion family; it is not a sample-based proof of every seam in this chapter. The formalism atlas shows the generated module-dependency graph separately from authored scientific relations: purple import arrows describe code reuse, while teal edges require named theorem witnesses.

The policy trees here have finite depth. Relative preference support
suffices for the one-step score and for the adaptive information budget
in [@sec:adaptive_transcript]. The original catalog theorem for treewise
risk plus ambiguity retains its full-support hypothesis. Similarly, the
Boolean continuous-time example has a separate extension to finite
generators in [@sec:sampled_currents]. Neither result supplies a
continuous-state control law or identifies a physical energy.
