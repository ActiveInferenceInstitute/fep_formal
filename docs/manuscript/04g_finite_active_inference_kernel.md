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

### When does a controller pay for evidence? {#sec:feedback_price}

An observation can improve a prediction yet arrive too late to change
an action. A second distinction matters even when the report is timely.
Changing an action distribution can itself be costly. We first derive
the cost of using information over a finite horizon. We then calculate
what a sensor is worth before its report arrives.

#### Regret along reachable histories {#sec:feedback_regret}

Let $b$ denote finite memory. A choice $a$ produces a report $o$ with
law $K(o\mid b,a)$ and the next memory is $T(b,a,o)$. Memory may
encode a history, a forecast, or a posterior on a finite grid. The
recursion makes no claim that $T$ performs Bayesian filtering.
At a decision with $i$ further stages, let $r_i$ be a reference action
law and let $\pi_i\ll r_i$ at each memory. Fix precision $\gamma>0$.
For a real stage cost $g_i$, put $V_0=0$ and define

$$
\begin{aligned}
Q_i(b,a)&=g_i(b,a)+\mathbb E_{o\mid b,a}V_i(T(b,a,o)),\\
Z_i(b)&=\sum_a r_i(a\mid b)\exp(-\gamma Q_i(b,a)),\\
V_{i+1}(b)&=-\gamma^{-1}\log Z_i(b),\\
\pi_i^*(a\mid b)&=r_i(a\mid b)\exp(-\gamma Q_i(b,a))/Z_i(b).
\end{aligned}
$$ {#eq:feedback_backup}

Write $\mathcal O_n^\pi f$ for the expected sum of $f_i(b)$ on a run
starting from a given memory, with $i$ counting down from $n-1$ to
zero. Define $J_n(\pi)$ by accumulating the expected stage cost plus
$\gamma^{-1}D(\pi_i\Vert r_i)$ at each node, where $D$ denotes KL
divergence. Applying the single-decision Gibbs gap to
[@eq:feedback_backup] and cancelling adjacent continuation values gives

$$
J_n(\pi)-V_n=\gamma^{-1}\mathcal O_n^\pi
  D(\pi_i\Vert\pi_i^*).
$$ {#eq:feedback_regret}

The weighting in [@eq:feedback_regret] is the law induced by the
candidate. To see why, change only its last decision after a rare
report. The cost difference must scale with the probability that the
candidate actually receives that report. A change after an impossible
report contributes zero. Nonnegativity and separation at each visited
node give the converse as well. Equality holds exactly when the two
rules agree at every reachable node. The recursion and both directions
are formalized by `regret` and `minimizes_iff` in
`FEP.AdaptiveValue.Dynamic`.

#### Accounting for recognition error {#sec:feedback_recognition}

Now take $g_i$ to be one-step expected free energy. Positive predicted
state, outcome and preference masses permit replacement of the entire
model by its risk-plus-ambiguity representation (`efe_model_eq`).
For a recognition law $q_i(s\mid b,a,o)$, define $e_i(b,a)$ as the
predicted mean of posterior-form variational free energy less outcome
surprisal. By construction this is mean divergence from the exact
state posterior. Use posterior-supported recognition for the ordinary
log-density interpretation. The formal separation result also holds
for the package's totalized finite divergence on sparse laws.

Let $R_n(\pi,q)=\mathcal O_n^\pi\mathbb E_{a\sim\pi_i}e_i(b,a)$.
We introduce a weight $\eta>0$ to price excess recognition loss in
the same units as control. Holding the generative law and memory update
fixed, the joint score $L_n=J_n+\eta R_n$ satisfies

$$
L_n(\pi,q)-V_n=\gamma^{-1}\mathcal O_n^\pi D(\pi_i\Vert\pi_i^*)
                     +\eta R_n(\pi,q).
$$ {#eq:feedback_recognition}

Both terms vanish precisely at optimal reachable decisions and exact
posterior recognition on the actions taken there (`joint_exact_iff`).
The second term is a modeling choice. It charges for the *gap* to
the evidence bound, so an intrinsically surprising observation does
not by itself attract a penalty.

For fixed imperfect $q$, the minimizing controller $\pi^q$ uses the
modified cost $g_i+\eta e_i$. Comparing its joint score with the score
of $\pi^*$ bounds the cost of adapting (`adaptation_budget`)

$$
\gamma^{-1}\mathcal O_n^{\pi^q}D(\pi_i^q\Vert\pi_i^*)
 \leq \eta\{R_n(\pi^*,q)-R_n(\pi^q,q)\}.
$$ {#eq:feedback_adaptation}

A lower observed recognition loss may therefore come from avoiding
hard observations. This comparison keeps the recognizer unchanged.
One must also examine which observations the policy makes likely.

A numerical check makes the selection effect concrete. Consider three
decisions with memory equal to the last report. The two possible bits
and a miss induce next priors of $0.15$, $0.85$ and $0.5$ on state one,
respectively, starting at $0.5$. With probability $0.8$ the actuator
targets the chosen bit with accuracy $0.9$. Otherwise the state
persists with probability $0.85$. A report arrives with probability
$0.75$ and is correct with probability $0.9$ conditional on arrival.
Preferences on zero, one and miss are $(0.19,0.64,0.17)$.
After action zero the recognizer is exact. After action one it gives
weight $0.65$ to the old prior and $0.35$ to the posterior.

At $\gamma=4$, raising $\eta$ from zero to two lowers the initial
probability of action one from $0.8701$ to $0.4189$. Summing over all
$6^3$ action-report histories, recognition excess falls from $0.9052$
to $0.2808$ nats. The saving at the new price is $1.2489$, against
$0.6875$ of additional regularized control cost. The joint score
improves by $0.5613$ using unrounded values. These figures come from
finite enumeration. The general inequality in [@eq:feedback_adaptation]
holds independently of this example.

#### How much regret survives an incomplete record? {#sec:feedback_records}

Equation [@eq:feedback_regret] admits a second interpretation. Write
$P$ and $P^*$ for the laws of complete action-report histories under
$\pi$ and $\pi^*$, respectively, from the same initial memory and in
the same model. The history includes reports that carry the explicit
symbol for a missed sensor deadline. The chain rule first conditions
on each realized action, then on its report. Conditional on the same
prefix and action, the two laws assign the same report probabilities.
Only the action divergence remains. Thus

$$
D(P\Vert P^*)=\gamma[J_n(\pi)-V_n].
$$ {#eq:feedback_paths}

The sparse-support proof in the independent Lean consumer
`FEP.FeedbackPaths` uses `run_support`, `run_kl` and `path_regret`.
The reference may forbid actions and the sensor may have null reports.
Equation [@eq:feedback_paths] does require both controllers to face
the same dynamics. Applying it to trajectories drawn from different
world models would miss the corresponding report likelihood ratios.

Let $Y$ be what a recorder retains, using the same stochastic channel
for either trajectory law. Applying the finite recovery result in
[@sec:finite_channel_recovery] gives

$$
\gamma[J_n(\pi)-V_n]-D(P_Y\Vert P^*_Y)
 =\mathbb E_{y\sim P_Y}D(P(\cdot\mid y)\Vert P^*(\cdot\mid y)).
$$ {#eq:feedback_hidden}

Consequently the observable divergence is a lower bound on scaled
regret. Equality holds exactly when one reverse channel recovers both
history laws (`hidden_regret` and `sufficient_iff`). This is a statement
about a given pair of distributions. It need not reconstruct the
individual history that generated each record.

For a more specific bound, keep an entire history $h$ with probability
$k(h)$, otherwise emitting one missing symbol. If $a\leq k(h)\leq1$
for every history, then

$$
aD(P\Vert P^*)\leq D(P_Y\Vert P^*_Y)\leq D(P\Vert P^*).
$$ {#eq:feedback_retention}

The retained terms contribute at least the left side by the
nonnegative KL integrand. The missing symbol contributes its own
nonnegative term. For constant retention $k(h)=a$, the lower bound
is attained. Any strictly positive floor makes zero visible
divergence equivalent to optimality on reachable histories
(`regret_interval`, `random_logging` and `identifies`).

Take the adapted policy in [@sec:feedback_recognition] as the
candidate and the original EFE controller as the comparator.
Their history divergence is $2.7501$ nats. Keeping just the final
sensor report leaves $0.1434$ nats. Alternatively retain $90\%$ of
histories beginning with action one and $20\%$ of the others.
The adapted policy's mean retention is $49.32\%$. The recorder
exposes $1.2863$ nats and hides $1.4637$ nats. Dividing by mean
retention would give about $2.61$ nats, below the actual divergence.
The correction for independent retention fails here. These calculations
compare known laws and provide no sampling confidence guarantee.

```mermaid
---
config:
  theme: base
  themeVariables:
    primaryColor: "#ffffff"
    primaryBorderColor: "#183941"
    primaryTextColor: "#183941"
    lineColor: "#183941"
    edgeLabelBackground: "#ffffff"
    secondaryColor: "#ffffff"
    tertiaryColor: "#ffffff"
---
flowchart LR
    H["Complete histories<br/>2.7501 nats"] -->|"Keep half at random"| A["1.3750 visible<br/>1.3750 hidden"]
    H -->|"Keep by first action"| B["1.2863 visible<br/>1.4637 hidden"]
    H -->|"Keep last report"| C["0.1434 visible<br/>2.6067 hidden"]
    classDef start fill:#eaf4f0,stroke:#00695e,color:#15433e
    class H start
```

*Three ways to observe the same histories. Each branch gives the divergence between the recorded laws and the mean posterior divergence still hidden, in nats. The two terms sum to the complete-history divergence before rounding.*

#### Missing times and missing actions {#sec:feedback_dropout}

Consider a logger that can lose individual time points after the
episode. Each slot holds its action and report, or a missing symbol.
Conditionally on the history, the slot flags are independent. The
probability of keeping a pair can depend on its time and contents.
Suppose it is at least $a$ everywhere, under the same rule for both
controllers. Write $D_H$ for complete-history KL and $D_Y$ for KL of
the resulting records. Then

$$
 a^n D_H \le D_Y \le D_H .
$$ {#eq:feedback_dropout}

Indeed, collapsing every incomplete record to a single missing symbol
gives whole-record retention with probability at least $a^n$. Apply
[@eq:feedback_retention] and data processing at each step along
the recording chain (theorem `patch_bound` in the history consumer).
At $a=1/2$, independent uniform retention at each of three times
preserves $1.1790$ nats in the example. Keeping complete cases and a
single failure flag preserves only $0.3438$ nats. A packet that failed
to reach the controller in time changes the history law itself. These
bounds describe subsequent recording loss.

The exponent can be necessary. On two bits compare masses
$(0.4,0.1,0.1,0.4)$ in lexicographic order with the uniform law.
Each one-bit marginal agrees. Independent retention at rate $a$
reveals exactly $a^2D_H$. Choosing exactly one slot uniformly gives
the same marginal retention as $a=1/2$ and reveals zero. Marginal
retention alone cannot justify [@eq:feedback_dropout].

Keeping all reports but omitting actions preserves $0.4166$ nats
in the three-step example. In general, if neither report law nor
memory update depends on action, the external divergence vanishes
by induction. At the other extreme, if each action can be read from
current memory and its report on every possible branch, successive
decoding recovers the full divergence (`passive_invisible` and
`decoded_exact`). Perfect decoding is sufficient for recovery.

#### When is a small effect detectable? {#sec:feedback_impact}

Let $s$ be a passive law and $p,q$ two active laws on a common finite
alphabet with $p$ supported by $q$. With probability $w$ transmit the
active sample. Otherwise substitute an independent passive sample.
The receiver does not see the branch. This models one external
effect or one transformation of a complete history. It does not
repeat the intervention inside a feedback loop. Define

$$
 \Phi(w)=D((1-w)s+wp\,\Vert\,(1-w)s+wq).
$$ {#eq:feedback_impact}

Revealing the branch gives $wD(p\Vert q)$. Forgetting it can only
decrease this quantity. Two successive replacements with the same
background multiply their transmission probabilities. Thus $\Phi$
is nondecreasing from zero to $D(p\Vert q)$, with continuity at
total transmission even for sparse laws.

Write $f(t)=t\log t-t+1$ with $f(0)=1$. The right slope $L$ and
second derivative $C$ at zero separate disjoint sets of outcomes,

$$
 L=\sum_{s_x=0,\,q_x>0}q_x f(p_x/q_x),\qquad
 C=\sum_{s_x>0}\frac{(p_x-q_x)^2}{s_x}.
$$ {#eq:feedback_support}

On passive zeros each divergence summand in this representation
is exactly linear. On positive passive mass differentiate at unit
likelihood ratio. The inequality $f(t)\le(t-1)^2$ then gives a bound
for every $0\le w<1$,

$$
 wL\le\Phi(w)\le
 \min\left\{wD(p\Vert q),\,wL+\frac{w^2}{1-w}C\right\}.
$$ {#eq:feedback_mixed}

Both derivatives vanish together exactly when $p=q$. For complete
history laws in [@eq:feedback_paths], this is equivalent to agreement
with the optimizer on candidate-reachable histories. A zero slope
alone does not imply agreement. These results are proved in the
independent Lean consumer FeedbackImpact (theorems `weak_response`,
`mixed_bound`, `total_effect` and `path_flat_iff`).

For $p=(0.8,0.2,0)$ and $q=(0.5,0.5,0)$ the total divergence is
$0.1927$ nats. Set $w=0.2$. With $s=q$ the slope is zero, curvature
is $0.36$ and the visible divergence is $0.0072$ nats. With
$s=(1,0,0)$ the slope is $0.1167$, curvature is $0.09$ and the
divergence is $0.0253$ nats. With $s=(0,0,1)$ the branch can be
inferred perfectly. The divergence is exactly linear and equals
$0.0385$ nats at this setting. These are population contrasts under
known laws. The support distinction alone gives no sample size
guarantee for detecting a small effect.

#### What changes when the intervention repeats? {#sec:feedback_repeated}

Suppose the memory update is $b'=T(b,o)$, so the initial memory and
reports suffice to follow it. At memory $b$ a command reaches a
channel $A_b$ with probability $w_b$. Otherwise a sample from $s_b$
is reported. The active kernel can have a nonlinear response to
the command. Let $p_{ib},q_{ib}$ be the predictions through $A_b$
under the candidate $\pi$ and comparator $\rho$ action laws at that node.
Assume the latter supports the former at the action level. If $D_O$
denotes KL between complete report sequences, then

$$
 D_O=\mathcal O_n^\pi \Phi_{s_b,p_{ib},q_{ib}}(w_b)
 \le\mathcal O_n^\pi\big[w_bD(\pi_i(\cdot\mid b)\Vert\rho_i(\cdot\mid b))\big]
 \le cD_H,\qquad w_b\le c.
$$ {#eq:feedback_exposure}

Marginalize commands before applying the chain rule. Given a shared
report prefix, both laws use the same memory. The occupation measure
is determined by the candidate in the actual process. For the
three-step example $c=0.8$ gives an upper bound of $2.2000$ nats.
If every $w_b$ is positive and each active kernel is injective on
action distributions, $D_O=0$ against the optimizer certifies
reachable optimality. A report need not identify a single command.

If all passive masses are at least $\delta>0$ and $c<1$, then
$D_O\le 2nc^2/((1-c)\delta)$. Indeed, the sum of squared differences
of two probability vectors is at most two. This estimate remains
valid when policies adapt to authority. The public memory hypothesis
matters. A private update that copies an action into memory can reveal
it on the next report even if each instantaneous sensor reads only
memory. The current command then has a delayed path to the sensor.

A two-step example shows why the monotonicity in [@eq:feedback_impact]
need not survive feedback. Each command is acknowledged with its
exact value with probability $w$, otherwise a miss is reported. Both
rules draw from $q$ unless the first acknowledgment is missing. On
that retry the candidate draws from $p$ and the comparator from $q$.
The complete and external contrasts are

$$
 D_H=(1-w)D(p\Vert q), \qquad D_O=w(1-w)D(p\Vert q).
$$ {#eq:feedback_retry}

Thus the linear upper bound in [@eq:feedback_exposure] can be sharp.
For distinct supported laws, visibility peaks uniquely at $w=1/2$.
With $p=(0.8,0.2)$ and $q=(0.5,0.5)$ the peak is $0.0482$ nats.
At zero reliability the observer sees no commands. At perfect
reliability the informative retry is never reached. The independent
Lean consumer FeedbackLoop proves these claims in `decomposition`,
`regret_cap`, `certifies`, `weak_cap`, `link_exact` and `retry_peak`.

#### How many episodes distinguish two policies? {#sec:feedback_testing}

Reset the model independently $k$ times and observe the report
sequences. Allow any randomized binary test, including randomization
at a likelihood-ratio tie. The observer declares the candidate with
probability at least $r/(1+r)$ under that candidate and at most
$1/(1+r)$ under the comparator, where $r\ge1$. A necessary condition is

$$
 (r-1)\log r\le(1+r)kD_O .
$$ {#eq:feedback_testing}

Independent episode KL adds. A binary decision can only reduce it.
Tangents to $f$ in [@eq:feedback_support] at $r$ and $1/r$ bound the
two decision terms from below. Combining this result with the uniform
weak-effect bound gives a necessary sample size growing at least as
$c^{-2}$ for fixed $r>1$, horizon and positive passive floor. A
single dependent trajectory cannot simply be counted as independent
episodes.

For the retry example at $w=1/2$, require at least $90\%$ power and at
most $10\%$ false positives. Equation [@eq:feedback_testing] requires
at least 37 episodes. An exact threshold calculation sharpens this.
Combine all records except a visible retry into one outcome. Within
this class all likelihood ratios equal one. The three probabilities
under the candidate and comparator are respectively $(30,8,2)/40$
and $(30,5,5)/40$. Sort the multinomial counts by likelihood ratio,
accept high ratios first and randomize at the cutoff to exhaust the
false-positive budget. The maximum power is $0.896561$ at 63 episodes
and $0.900358$ at 64, rounded after evaluation. Hence the minimum
is 64 for this specified pair of known simple hypotheses.

To check that compression does not give the proposed test an
unfair comparison, let $k$ count visible retries among $n$ episodes
and $j$ count retries of command zero. Every full record in that class
has the same likelihood ratio $8^j2^{k-j}/5^k$. Summing the candidate
law over the class gives
$$
P_n(k,j)=\binom{n}{k}\binom{k}{j}
 \frac{30^{n-k}8^j2^{k-j}}{40^n}.
$$ {#eq:feedback_counts}
Replace $8^j2^{k-j}$ by $5^k$ for the comparator. At both sample sizes
the cutoff is $2^{35}/5^{15}$. If the comparator gives mass $A$
strictly above it and $B>0$ on the tie, accept a tie with probability
$(1/10-A)/B$. This attains the budget exactly.

The independent Lean consumer FeedbackTesting proves the general
information bound and optimality of a threshold among randomized
tests. RetryDecision derives the likelihood on full histories and
the count recurrence from the report process. RetryCounts checks
the integer inequalities in the kernel. Together `exact_minimum`,
`power_63` and `power_64` certify the minimum and the rounding
intervals above. Two Python calculations check the count masses
independently. This is a fixed-sample result for independent resets.
It gives no guarantee for a fitted pair of hypotheses.

**What if only the marginals are known?** Keep the law of each
episode fixed under each hypothesis, but allow arbitrary dependence
between episodes. Require one decision to meet both error targets
for every admissible pair of joint laws. For any positive record
length, exactly the single-episode guarantees remain possible.
Reading the first entry attains them. Conversely, replaying one
draw in every position preserves each marginal. On this admissible
record, any decision reduces to a single-episode decision.

For the retry example the largest likelihood ratio is $8/5$.
At a false-positive budget of $1/10$, power guaranteed uniformly over
dependence is therefore at most $4/25$. Accepting with probability
$4/5$ on a visible retry of command zero and zero otherwise attains
the bound. The independent consumer FeedbackDependence proves the
general equivalence and this sharp $16\%$ guarantee (`robust_iff`
and `robust_retry`). This is a worst-case result. Specifying a
dependence model can admit stronger guarantees.

#### Planning with the wrong report process {#sec:feedback_transfer}

Suppose a surrogate model has its own cost, report law and update,
but shares the memory and action spaces, horizon, reference and
precision. Denote its backups, values and policy by tildes. Define
$\delta_i$ as the true cost plus the true expected continuation
$\widetilde V_i$, less $\widetilde Q_i$. Both backups use the same
surrogate continuation, so even different report alphabets can be
compared. Telescoping under the true dynamics gives

$$
J_n(\pi)-\widetilde V_n=\mathcal O_n^\pi
\left[\mathbb E_{\pi_i}\delta_i+\gamma^{-1}D(\pi_i\Vert\widetilde\pi_i^*)\right].
$$ {#eq:feedback_transfer}

If $\ell\leq\delta_i(b,a)\leq u$ uniformly, applying
[@eq:feedback_transfer] at the two optima yields
$0\leq J_n(\widetilde\pi^*)-V_n\leq n(u-\ell)$
(`transfer_bound`). A constant error shifts the score and leaves
the optimal behavior unchanged. A delay that selectively removes
valuable reports can have a very different effect.

#### A deadline and a weak actuator {#sec:feedback_deadline}

For a decision-loss example, let a fair hidden bit specify a target.
Requesting a sensor costs $c$. With probability $p$ its exact report
arrives before the final action. Otherwise the bit remains unknown.
Without a request there is no report. A mismatch incurs unit loss
with probability $w$ and otherwise costs zero. Both decisions use
a uniform reference. By symmetry the terminal memory need record
only whether the target is known, with the informed actions labeled
follow and oppose. The blind continuation costs $w/2$. The informed
one costs $-\gamma^{-1}\log((1+\exp(-\gamma w))/2)$.

Let $\Delta$ be their difference. With $s$ the optimal probability of
requesting the report, the two backups give

$$
\Delta=\gamma^{-1}\log\cosh(\gamma w/2),\qquad
\log\frac{s}{1-s}=\gamma(p\Delta-c).
$$ {#eq:feedback_deadline}

In `FEP.AgencyWitness.Deadline`, `threshold` and `reversal` show
that a positive fee below $p\Delta$ reverses the myopic preference.
Equal odds at the boundary allow both choices. At fixed precision,
$\Delta'(0)=0$ and $\Delta''(0)=\gamma/4$ (`origin_response`).
The bounds from `premium_envelope` give

$$
w/2-\gamma^{-1}\log 2\leq\Delta\leq\gamma w^2/8 .
$$ {#eq:feedback_envelope}

For $w>0$ the premium also lies strictly between zero and $w/2$.
Thus removing the regularization at fixed effect recovers the hard
decision value, whereas a weak actuator at fixed precision yields
only a quadratic benefit. For example, with $p=0.75$, $\gamma=4$
and $c=0.12$, increasing $w$ from $0.6$ to $0.8$ raises the critical
fee from $0.1113$ to $0.1775$. The request probability crosses
one half, moving from $0.4913$ to $0.5573$.

This argument requires the action to matter only through the actuator.
A filled position can change an account even without moving the quote.
In the separate unit-position example, the late packet changes the
upward probability from $2/3$ to $6/7$. Its contribution to the
log odds of holding versus staying flat is $16\gamma/21$ at any fixed
impact level (`late_trade_odds`). The impact term cancels in this
difference. It still affects the absolute odds. These are synthetic
loss comparisons under specified dynamics.

#### How many fresh blocks are enough? {#sec:feedback_regeneration}

Suppose a recorder groups observations into $k$ labelled blocks of
$m$ entries each. Under either hypothesis, every **fixed** choice of
one entry per block must have the corresponding independent $k$-draw
law. Independent blocks with arbitrary internal correlations and the
right marginals suffice. This assumption concerns the joint law of
the selected entries. It cannot be read off a file length or inferred
from a data-dependent choice of the best looking entry.

The sharp uniform power at each false-positive budget equals the
optimal power for $k$ fresh episodes. Taking the first entry from
each block attains it. Conversely, duplicating each fresh draw $m$
times is an admissible joint law. Composing any test with this
duplication gives a test on $k$ draws with exactly its performance on
that law. Thus 192 stored entries can certify the retry target if
they consist of 64 such blocks of three. With 48 blocks of four,
the same record length cannot guarantee the target. These claims
follow from `Regeneration.reliable_iff` and `exact_blocks`.

Now let $P,Q$ be candidate and comparator episode laws. A statistic
$S$ suffices for the entire power curve if $P(x)=s(S(x))Q(x)$ for a
nonnegative score $s$. Among the finitely many scores, take the
largest whose inclusive upper tail under $Q$ covers the budget.
Accept strictly larger scores and fill the remaining budget by
randomization on the tie. The strict tail cannot exceed the budget,
since the next larger score would then qualify. The construction
also covers zero-mass ties at an attained budget.
`RobustThreshold.compression` compares this rule to every randomized
test on raw outcomes.

How sensitive is the result to uncertain calibration? Write
$d(P,P')=\tfrac12\sum_x|P(x)-P'(x)|$. For a test with nominal size
at most $\alpha$ and power at least $\beta$, under perturbed laws
the block design admits guarantees
$$
\alpha'=\alpha+k d(Q',Q),\qquad \beta'=\beta-k d(P,P').
$$ {#eq:feedback_robust}
One may clip the bounds to $[0,1]$. Change one draw at a time.
Averaging the rule over the other draws leaves a function in $[0,1]$,
so the change at that draw is bounded by its total variation.
`approximate_blocks` charges errors for $k$ fresh blocks. For
the 64-block threshold, a candidate error of $10^{-5}$ per block
already exceeds the nominal power margin after accumulation.
The bound then loses the guarantee. It does not prove failure.

#### What is lost when the recorder hides a refresh? {#sec:feedback_flags}

A sequence of repeated reports may be a series of independent draws
or copies. Even if the probability of a fresh draw is known, the
actual refresh flags can be valuable. Consider an optimal threshold
rule $u$ on marked histories with cutoff $c\ge0$. For any rule $v$
of no larger size, its power deficit is
$$
E_P u-E_P v=c(E_Q u-E_Q v)
   +\sum_x (P(x)-cQ(x))(u(x)-v(x)).
$$ {#eq:feedback_mask}
Every term is nonnegative. The deficit vanishes precisely when $v$
respects every strict threshold comparison and either spends the
same size or $c=0$. Suppose the recorder merges histories $x,y$ with
$P(x)>cQ(x)$ and $P(y)<cQ(y)$. The two decisions must then agree.
Their contributions together cost at least the smaller of
$P(x)-cQ(x)$ and $cQ(y)-P(y)$, even with randomization.
`MaskLoss.lossless` and `crossing` prove both statements.

For example, draw one retry report, then at each of three more
ticks independently draw a fresh report with probability $1/2$,
otherwise copy the preceding report. With a size budget of $1/10$,
enumerating the marked histories gives a cutoff of $8/5$ and power
$482359/2560000$. Summing over hidden flags before testing gives
$89621/480000$. The word zero, zero, zero, one can arise with all
three refreshes or with only the last refresh. The smaller margin
for this pair is $3/2560000$ (`retry_pair`). This local certificate
explains part of the loss. The two optimal powers and the marked
cutoff in this example come from finite enumeration, separately
from the general proof.

#### Private queues and the evidence of control {#sec:feedback_private}

Suppose the report $o$ is public and the command $a$ is private.
Write $\mu(x)$ for the joint mass of the observed prefix and current
memory $x$. The memory can include packets waiting to be delivered.
With $i$ further choices after this step, the update is
$$
\mu_o(y)=\sum_x \mu(x)\sum_a \pi_i(a\mid x) P(o\mid x,a)
                       \mathbf{1}\{T(x,a,o)=y\}.
$$ {#eq:feedback_filter}
Summing over $y$ gives the mass of the extended prefix. Summing
also over $o$ gives the original mass. Normalize only for a
positive-mass prefix. Starting at the known initial memory and
iterating gives exactly the projection of the complete history law,
even for zero-mass strings (`PrivateObserver.filter_exact`).

For a delay of one step, let the sensor report the old memory and
let the update store the current command. The first reading is
constant. The second has the command law. A one-step observer
therefore misses an identifiable distinction (`identified_after_delay`).
More generally, if the initial memory and successive reports permit
decoding every supported command, any nonzero regularized optimality
gap admits a binary decision with strictly different acceptance
rates (`witness`). This is a comparison with a specified optimizer
in a shared model. It does not identify an unknown objective.

#### From derivative error to control cost {#sec:feedback_jet_bound}

For packet $j$, let $a_j$ be the expansion time, $s_j$ the acquisition
time and $r_j$ its arrival. Approximate a smooth coordinate by its
degree-$d_j$ Taylor polynomial. Suppose its next derivative is bounded
by $M_j$ on the intervening segment and the likelihood in $[0,1]$
is $K_j$-Lipschitz. The available error budget is
$$
E(t)=\sum_{j:r_j\le t} K_j M_j
       \frac{|s_j-a_j|^{d_j+1}}{(d_j+1)!}.
$$ {#eq:feedback_jet}
The acquisition time determines the remainder. Arrival controls when
it enters. For a product of packet likelihoods, telescoping the
product bounds its error by $E(t)$ since all other factors are at
most one. Use a joint likelihood for dependent measurements.
Exclude jumps from a smooth segment.

Suppose uniformly at every backup the exact evidence is at least
$\delta$ and $E(t)\le\varepsilon<\delta$. The approximate evidence
is positive, and the posterior $L^1$ error is at most
$2\varepsilon/\delta$. If both backups at the surrogate continuation
integrate the same cost bounded in magnitude by $C$, their difference
lies in an interval of width $4C\varepsilon/\delta$. Applying the
transfer theorem at positive precision gives
$$
J_n(\widetilde\pi)-V_n \le 4n C\varepsilon/\delta .
$$ {#eq:feedback_jet_regret}
The independent Lean consumer JetEvidence proves `product_error`,
`safe`, `posterior` and `control`. A small normalizer or an unmodelled
change in the cost can invalidate this use of the bound.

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
