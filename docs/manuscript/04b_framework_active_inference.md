## Intermediate Dynamics: Active Inference ({{areas.ActiveInference.count}} topics) {#sec:intermediate_dynamics_active_inference}

Transitioning into temporally extended behavior, Active Inference [@friston2017active; @friston2016active] introduces action policies and predicted consequences, including motor-control accounts in which prediction errors drive action [@adams2013predictions]. A common discrete formulation has an inner inference problem for variational free energy and an outer policy problem for expected free energy [@dacosta2023bayesian]. The {{areas.ActiveInference.count}} catalog rows map finite-sum, update, policy-selection, controlled-kernel, finite-belief, policy-tree, collective, and consensus substrates for that formulation. The maintained kernel composes the central objects in one `GenerativeModel`: policy-conditioned prediction, evidence and posterior, posterior-form VFE, one-stage and cumulative EFE, prior-weighted policy selection, action pushforward, and open-loop rollout. Separate foundations add normalized controlled kernels, positive-evidence belief updates, reachable finite-belief reduction, soft Bellman and desirability recursions, a prior-weighted control posterior, arbitrary finite-depth observation-contingent policy trees with optimality and open-loop dominance, a strict feedback witness, and product-agent and consensus laws. The H1 terminal composition now connects a deliberately selected finite synthetic model from posterior learning through one posterior-dependent decision to one emitted action and its exact transition. That certificate is not a refinement proof for executable code, an infinite-horizon or continuous-belief theorem, a posterior over policy trees, or a theorem for arbitrary agents or multiagent networks.

### Generative Model, Variational Inference, and Policy Evaluation {#sec:ai_generative_model}

Active Inference begins with the same generative model that underwrites the static FEP, but partitioned into observation and latent components with an explicit decomposition into likelihood and prior:

$$
p(o, s) \;=\; p(o \mid s)\,p(s),
$$ {#eq:ai_generative_model}

and extended to sequences $(o_{1:T}, s_{1:T})$ under a (possibly time-varying) transition kernel $p(s_{t+1} \mid s_t, a_t)$ with action $a_t$. Writing out the full sequential generative model,

$$
p(o_{1:T}, s_{1:T} \mid a_{0:T-1}) \;=\; p(s_1)\,\prod_{t=1}^{T} p(o_t \mid s_t)\,\prod_{t=1}^{T-1} p(s_{t+1} \mid s_t, a_t),
$$ {#eq:ai_sequential_gm}

makes the *factor graph* structure of the problem explicit. Inference is often performed by local message passing. fep-007 proves positivity and exact normalization of one finite local sum-product message; fep-047 packages a full finite forward pass as `Matrix.mulVec` and proves exact two-pass composition; fep-017 supplies Mathlib's posterior kernel and joint-reconstruction law; and fep-034 composes transition and observation kernels into a normalized filter. These results still do not define graph topology or a loopy update schedule, so tree exactness and iterative convergence are not inferred.

The agent's variational posterior $q(s)$ approximates the true posterior $p(s \mid o)$ by minimizing the standard variational free energy ([@eq:eq_VFE_functional]); under mean-field or structured factorizations this motivates message-passing updates. The catalog distinguishes three exact layers: finite normalized local messages (fep-007), algebraically compositional finite propagation (fep-047), and measure-valued Bayesian posterior/filter kernels (fep-017/fep-034). `FEPComposed.fep034_filter_is_fep017_posterior` proves that the filter is precisely the native posterior at the transition-predicted prior. The finite kernel adds a policy-conditioned normalized state--outcome joint and exact posterior reconstruction. What remains absent is a typed factor-graph topology with loopy-message schedules and a theorem equating those schedules to the kernel posterior, not a shared finite generative model itself.

### Expected Free Energy and Policy Selection {#sec:ai_expected_free_energy}

Many discrete Active-Inference formulations evaluate candidate policies with an **expected free energy** $G(\pi)$ over predicted states and outcomes. Because several inequivalent conventions appear in the literature [@millidge2021whence; @champion2026reframing], we fix the convention used by the maintained finite kernel. Let $q_\pi(s)$ be the predicted state law, $\ell(o\mid s)$ a normalized likelihood, $q_\pi(s,o)=q_\pi(s)\ell(o\mid s)$ the predictive joint, $q_\pi(s\mid o)$ its positive-evidence posterior, and $p_C(o)$ a positive preferred-outcome law. Then

$$
G(\pi)
\;=\; \mathbb{E}_{q_\pi(s,o)}\!\left[
\log q_\pi(s)-\log q_\pi(s\mid o)-\log p_C(o)
\right].
$$ {#eq:ai_efe_log_ratio}

The first two logarithms have expectation $-I_{q_\pi}(S;O)$, while the last contributes preference cross-entropy. Thus [@eq:ai_efe_log_ratio] is exactly the pragmatic-minus-epistemic convention formalized by the finite carrier. For a horizon, a common stage-additive extension is

$$
G_{1:T}(\pi) \;=\; \sum_{\tau=1}^{T} G_\tau(\pi),
$$ {#eq:ai_efe_total}

where each $G_\tau$ is evaluated after replacing the model's initial law by the state prediction from the preceding stage. `cumulativeExpectedFreeEnergyFrom` implements this recursion. Lean proves exact decomposition at every prefix--suffix boundary and nonnegativity under a recursive stagewise full-support contract. That carrier remains open loop. fep-071 uses a separate finite belief/action/observation carrier to reoptimize after each observation-dependent update and proves a two-stage Boolean case where feedback strictly beats every fixed open-loop second action. The `fep-128`--`fep-134` family then defines observation-indexed policy trees at every finite depth, proves recursive Bellman minimization and optimal-tree existence, embeds open-loop plans, proves weak closed-loop dominance, transports the risk--ambiguity EFE identity under full support, and supplies a strict Boolean feedback witness [@friston2020sophisticated].

The terminal theorem `FEPComposed.FiniteReferenceAgent.finiteReferenceAgent_terminal` closes one narrower shared-carrier chain. In its selected Boolean sampling model, two `true` observations yield the exact learned posterior masses $1/10$ on `false` and $9/10$ on `true`; one further `true` observation performs one exact Bayes update, which is lifted to the sixteen-state Boolean internal--sensory--active--external carrier. With false-positive report loss four times false-negative loss, the posterior-dependent continuation selects the `true` report and strictly improves on either fixed second-stage report. The action interface then identifies that emitted `true` action with the generative transition and with the `true` slice of the action-indexed semigroup, namely the selected positive-time refresh kernel. This is an attained one-step posterior--decision--action certificate. The decision objective is posterior report risk, not EFE, and the policy-tree carrier has no transition field; the result therefore does not prove transition-aware planning, EFE-optimal control, reward--EFE equivalence, or optimization for future kernel consequences.

#### Risk--Ambiguity Decomposition {#sec:ai_risk_ambiguity}

Using $q_\pi(s,o)=q_\pi(s)\ell(o\mid s)$, the entropy identity $I(S;O)=H(O)-H(O\mid S)$, and the cross-entropy identity $\mathrm{CE}(q_\pi(o),p_C)=H(q_\pi(o))+D_{\mathrm{KL}}(q_\pi(o)\Vert p_C)$ yields the **risk--ambiguity** decomposition:

$$
G(\pi) \;=\;
\underbrace{D_{\mathrm{KL}}\!\left(q_\pi(o)\,\middle\|\,p_C(o)\right)}_{\text{preference risk}}
\;+\;
\underbrace{\mathbb{E}_{q_\pi(s)}\!\left[H\!\left(\ell(\cdot\mid s)\right)\right]}_{\text{ambiguity}},
$$ {#eq:ai_risk_ambiguity}

where $H[\ell(\cdot\mid s)]= -\sum_o \ell(o\mid s)\log\ell(o\mid s)$. Risk is a divergence between predicted and preferred outcomes, not merely expected preference surprise; the latter is the pragmatic cross-entropy and differs from risk by the predicted-outcome entropy. Ambiguity is the expected entropy of the observation channel: a high-ambiguity policy favors states whose likelihood is dispersed. In the finite kernel, both terms are nonnegative, so this decomposition also proves $G(\pi)\ge 0$ under the stated full-support contract.

#### Epistemic--Pragmatic Decomposition {#sec:ai_epistemic_pragmatic}

The defining rearrangement is the **epistemic--pragmatic** form:

$$
G(\pi) \;=\;
\underbrace{\operatorname{CE}\!\left(q_\pi(o),p_C(o)\right)}_{\text{pragmatic cost}}
\;-\;
\underbrace{I_{q_\pi}(S;O)}_{\text{epistemic value}}.
$$ {#eq:ai_epistemic_pragmatic}

Here mutual information measures anticipated information gain about the hidden state, and cross-entropy measures expected negative log preference. Expanding the two finite sums gives

$$
G(\pi)
= \sum_o q_\pi(o)\bigl[-\log p_C(o)\bigr]
- \sum_{s,o}q_\pi(s,o)
  \log\!\frac{q_\pi(s,o)}{q_\pi(s)q_\pi(o)}.
$$ {#eq:ai_efe_epi_prag}

The maintained finite information layer defines the second sum as KL divergence from the joint to the product of its marginals. Under full support, Lean proves that [@eq:ai_risk_ambiguity] and [@eq:ai_epistemic_pragmatic] agree exactly. Topic fep-021 remains a distinct `ENNReal` convention: pragmatic cost truncated-subtract epistemic value. It proves $G+\mathrm{IG}=C$ under the visible premise $\mathrm{IG}\le C$, monotonicity in cost, antitonicity in information value, and the zero boundary; `FEPComposed.fep021_informationGain_balance` instantiates its information input with fep-041's native measure KL. The finite real-to-`ENNReal` bridge uses `ENNReal.ofReal`, so negative real values would be truncated rather than silently identified.

#### Softmax Policy Selection with Precision {#sec:ai_softmax_policy}

Policies are then selected via a **Boltzmann/softmax posterior** over $G$:

$$
q(\pi) \;=\; \frac{p_0(\pi)\exp(-\gamma\, G(\pi))}{\sum_{\pi'} p_0(\pi')\exp(-\gamma\, G(\pi'))}, \qquad \gamma \ge 0,
$$ {#eq:ai_softmax_policy}

with prior policy law $p_0$ and precision $\gamma$ controlling the exploration--exploitation balance. At $\gamma=0$, the posterior equals $p_0$ rather than being uniformly distributed unless the prior is uniform. In a finite policy space, the large-precision limit concentrates on prior-supported EFE minimizers, with relative mass among tied minimizers inherited from $p_0$. The maintained kernel proves finite normalization for the one-stage EFE posterior, existence of MAP and EFE-minimizing policies, antitone ordering by EFE for equal priors and nonnegative precision, and exact pushforward of policy mass to an action law. fep-070 separately normalizes a prior-weighted exponential action score for finite control. The later policy-tree family proves deterministic finite-tree optimality but does not define a probability posterior over trees or infer precision.

Some Active-Inference models infer precision $\gamma$ rather than treating it as fixed. That hierarchical precision update is not present in fep-028. The row defines a support-aware finite softmax for any real $\gamma$, proves nonnegativity and a unit upper bound, proves exact zero outside the selected support, and proves that the complete finite policy vector sums to one. `FEPComposed.fep012_softmax_entropyRegularizedCost_le` then feeds this law into fep-012's Shannon-entropy-regularized objective. Neither theorem proves precision learning or the asymptotic temperature limits stated informally above.

#### Exploration Bonus and Information Gain {#sec:ai_exploration_bonus}

[@eq:ai_information_gain] motivates **fep-041**, which now defines information gain directly as Mathlib's measure-valued `InformationTheory.klDiv`:

$$
\mathrm{IG}(\pi) \;=\; \mathbb{E}_{q(o\mid\pi)}\!\bigl[\mathrm{KL}\bigl[q(s \mid o, \pi) \,\big\|\, q(s \mid \pi)\bigr]\bigr] \;=\; I(s; o \mid \pi) \;\ge\; 0.
$$ {#eq:ai_information_gain}

For a fixed policy, take the finite predictive joint and embed its marginals and Bayesian posterior rows as weighted Dirac measures on discrete spaces. `FEPComposed.FinitePolicyAction.fep041_expectedInformationGain_eq_epistemicValue` identifies fep-041's expected posterior-to-prior KL with the joint mutual information in [@eq:ai_information_gain]. A possible observation can put posterior mass only on a state of positive prior mass. An impossible observation has zero weight in the integral, even if its arbitrary fallback posterior has infinite divergence.

Recognition error uses a different pair of laws. At positive evidence, `FEPComposed.FinitePolicyAction.fep002_vfe_eq_ofReal_iff` identifies the finite variational free energy with fep-002's native value exactly when every state charged by the recognition law has positive posterior mass. Otherwise native KL is infinite. For example, a perfect reading of a fair bit gives $\log 2$ nats of information gain, while retaining the uniform recognition law after that reading gives infinite native variational free energy. Claims about epistemic foraging also require a behavioral or dynamical model beyond either information identity.

#### State Resolution and Conditional Generalized Free Energy {#sec:ai_state_resolution}

Consider two policies for a fair bit. One resets it to zero and the other preserves it. The sensor reports the bit exactly, and the preferred probabilities of zero and one are $2/3$ and $1/3$. Before grouping the states, preservation minimizes expected free energy by a margin of $\tfrac12\log 2$ nats. Pool the states into a single cell and use the conditional distribution of the state given the cell to reconstruct each policy's sensor. The outcome law of each policy stays fixed. Preservation loses $\log 2$ nats of epistemic value and now loses the comparison by $\tfrac12\log 2$ nats.

More generally, let $Z$ be a stochastic grouping of the predicted state $S$, and assume positive preferences on reachable outcomes. In `FEP.StateResolution.pooled_bounds` the increase in expected free energy lies between zero and $H(S\mid Z)$ for each policy. A perfect sensor attains the upper bound. A pooled winner remains optimal if its advantage over each competitor covers that competitor's remaining state entropy.

For the observed cost assume positive evidence and a recognition law $q$ supported by the posterior $p$, written $q\ll p$. Grouping both laws while holding the evidence fixed reduces VFE by exactly the KL discarded by the grouping. The observed and predictive corrections can therefore have opposite signs.

Now fix one policy and one future step. Write $V$ for the finite observed cost, $r$ for the prediction, $A$ for the sensor and $c$ for the preferred report law. Here we write laws as row vectors, so $xA$ denotes the same operation as $A b_\pi$ in [@eq:gfe_future]. Assume $rA\ll c$. For $x\ll r$, add $V$ to that future contribution.

$$
F(x)=V+D_{\mathrm{KL}}(x\Vert r)+D_{\mathrm{KL}}(xA\Vert c)+\sum_i x_i H(A_i).
$$ {#eq:ai_conditional_gfe}

Substitution of $x=r$ gives observed VFE plus predictive EFE. Minimization over $x$ can give a different answer. With a fair prediction, perfect sensor and preferences $(1/5,4/5)$, the unique optimum is $(1/3,2/3)$, improving the forecast score by $\log(9/8)$. Direct substitution of the new report mixture into the state tilt cycles between the forecast and preferences.

The general optimizer exists and has exactly the support of $r$. Start at $x_0=r$ and, on this support, take half a step in log weights using

$$
x_{n+1,i}\ \propto\ x_{n,i}\exp\!\left[-\frac12\left(
\log\frac{x_{n,i}}{r_i}+\sum_{y:A_{iy}>0}A_{iy}\log\frac{(x_n A)_y}{A_{iy}c_y}
\right)\right].
$$ {#eq:ai_damped_step}

For the optimum $a$, `FEP.GeneralizedInference.damped_optimum_rate` gives $D_{\mathrm{KL}}(a\Vert x_n)\le 2^{-n}D_{\mathrm{KL}}(a\Vert r)$. This rate concerns the exact update in [@eq:ai_damped_step]. A separate test bounds the excess cost of rounded candidates using rational products.

#### Inferring Policies and Future States Together {#sec:ai_joint_gfe}

Use unit precision in [@eq:gfe_total]. For each policy $\pi$ with positive habit mass $e_\pi$, let $a_\pi$ minimize its own cost $F_\pi$ in [@eq:ai_conditional_gfe]. Allow the future laws to vary independently, with the same sensor and preferences across policies. Put $v_\pi\propto e_\pi\exp[-F_\pi(a_\pi)]$. Write $D$ for KL. For $w\ll e$ and $x_\pi\ll r_\pi$ whenever $w_\pi>0$, `FEP.GeneralizedInference.total_gap` gives

$$
\begin{aligned}
\mathcal F(w,x)-\mathcal F(v,a)
&=D(w\Vert v)\\
&\quad+\sum_{\pi:w_\pi>0}w_\pi
\left[D(x_\pi\Vert a_\pi)+D(x_\pi A\Vert a_\pi A)\right].
\end{aligned}
$$ {#eq:ai_joint_gap}

The unique optimal policy law is $v$. Equality in cost fixes the future state law on every policy with positive habit mass. On a policy with zero habit mass, the future law is undetermined.

Optimizing the future laws can change the most probable policy. Let one policy reset a bit to zero and the other preserve a fair bit. Use a perfect sensor, preferences $(1/5,4/5)$, equal past costs and habit odds of $17$ to $4$ in favor of reset. At the forecasts, preservation has posterior mass $16/33$. Reset admits only its point forecast. Changing the future law of preservation to $(1/3,2/3)$ lowers its cost by $\log(9/8)$, raising its posterior mass to $18/35$. This change crosses $1/2$ without any change to the sensor or habit.

Grouping can also change the most probable policy at a joint optimum. Consider two policies with identical future problems but different fixed recognition laws. Both have evidence $1/2$ and posterior $(1/4,1/4,1/2)$. The first recognition law concentrates on the first state, and the second equals the posterior. Give the first policy habit mass $3/4$. Its excess observed cost drops from $\log 4$ to $\log 2$ when the first two states merge. The common minimum future cost cancels from the odds at each resolution. The optimal mass of the first policy rises from $3/7$ to $3/5$. For habit mass $0<h<1$, the odds of the first policy are $h/[4(1-h)]$ before grouping and $h/[2(1-h)]$ after grouping. Crossing unit odds gives a strict reversal for $2/3<h<4/5$. The grouped comparison ties at $2/3$ and the fine comparison ties at $4/5$.

The [ontology exchange and replay guide]({{publication.repository_url}}/blob/{{source.published_ref}}/specs/ontology-bridge/README.md) gives the two trials, `partition-mismatch` and `partition-posterior`. It links each selected Active Inference Ontology v5 term to the Lean statements and their assumptions. The habit and the comparison of policies are additional modeling choices.

More generally, `FEP.GeneralizedInference.grouped_total_lower_bound` bounds any improvement over the fine optimum by the mean observed KL discarded under the trial policy law. With exact recognition this allowance is zero. The calculation covers one future step with fixed predictions and finite past costs. It leaves the problem of conditioning later predictions on earlier optimized beliefs open.

#### Markov Decision Processes as a Special Case {#sec:ai_mdp_limit}

A common comparison recovers reward-like policy objectives from log prior preferences. If the prior over preferred outcomes is written as

$$
p(o \mid C) \;=\; \begin{cases} \exp(r(o))/Z & o \in \mathcal{G}, \\ 0 & o \notin \mathcal{G}, \end{cases}
$$ {#eq:ai_mdp_indicator_prior}

or more generally $\log p(o \mid C) = r(o) - \log Z$, the pragmatic term resembles negative expected reward up to a constant. fep-033 now defines a deterministic transition-aware finite-horizon value in `ENNReal` and proves its exact Bellman recursion, monotonicity in stage/terminal costs, and zero-cost and zero-discount boundaries. This is a genuine dynamic-programming contract, but without a shared reward/preference transformation and stochastic policy model it still does **not** prove that Active Inference contains finite-horizon MDPs.

### Perception vs Action in the Catalog {#sec:ai_perception_action_topics}

The rows used in this section can be grouped heuristically along a perception/action interface; fep-017 and fep-034 are Bayesian-Mechanics rows included here as cross-area dependencies:

- **Perception-side topics**: fep-007 and fep-047 provide normalized local messages and compositional finite propagation; fep-017 and fep-034 provide native posterior and transition--observation filter kernels.
- **Action-side topics**: fep-003 (discounted pragmatic cost), fep-008 (finite minimizer), fep-012/fep-028 (entropy-regularized and softmax policies), fep-021 (explicit EFE convention), fep-023 (policy-indexed reachable laws), fep-033 (Bellman recursion), fep-041 (native KL information gain), fep-065--071 (controlled kernels, belief updates, soft control, and sophisticated EFE), and fep-128--134 (finite policy-tree recursion, optimality, open-loop embedding, treewise EFE, and strict feedback).
- **Collective topics**: fep-107--113 cover independent product-agent laws, additive VFE/EFE, unit-weight product-of-experts pooling, consensus mass conservation and contraction, and coupled-potential descent under their explicit independence, overlap, and fixed-mixing premises.
- **Optimization bridge**: fep-032 and fep-043 prove exact quadratic gradient dynamics and criticality; fep-048 supplies a general contraction contract and convergence witness.

#### Belief Propagation on Factor Graphs (fep-007) {#sec:ai_belief_propagation}

The sequential generative model of [@sec:ai_generative_model] admits a canonical factor-graph representation: variable nodes for each $s_t$ and $o_t$, factor nodes for the prior $p(s_1)$, each transition $p(s_{t+1} \mid s_t, a_t)$, and each emission $p(o_t \mid s_t)$. The *sum--product* (belief propagation) algorithm computes the marginal $q(s_t) \approx p(s_t \mid o_{1:T})$ by local message passing on this graph: forward messages $\alpha_t(s_t) = \sum_{s_{t-1}} p(s_t \mid s_{t-1}, a_{t-1})\,\alpha_{t-1}(s_{t-1})\,p(o_{t-1} \mid s_{t-1})$ and backward messages $\beta_t(s_t)$ combine into the posterior $q(s_t) \propto \alpha_t(s_t)\,\beta_t(s_t)$. In the linear-Gaussian case this reduces exactly to the Kalman filter/smoother.

**fep-007** retains the local product/order lemmas and adds a support-aware normalized message. Strictly positive factors and incoming values over a nonempty support give a positive normalizer, pointwise nonnegative output, and support mass exactly one. Exactness on a tree and convergence on a loopy graph still require a formal graph and update schedule rather than follow from local normalization.

#### Categorical Belief Updates (fep-034) {#sec:ai_categorical_update}

For discrete state and observation spaces, the single-step Bayesian update has the canonical form

$$
q(s \mid o) \;\propto\; p(o \mid s)\,q(s), \qquad q(s \mid o) \;=\; \frac{p(o \mid s)\,q(s)}{\sum_{s'} p(o \mid s')\,q(s')},
$$ {#eq:ai_categorical_bayes}

where the denominator is the evidence. **fep-034** now defines the transition-predicted prior as kernel--measure composition and applies Mathlib's posterior construction to the observation kernel. It proves predictive and posterior mass one, reconstruction of the transition-prediction/observation joint law, and recovery of the predicted prior. The composition theorem identifies it definitionally with fep-017's posterior at that predicted prior.

The normalization assumptions are carried by Mathlib's finite/Markov-kernel typeclasses rather than by a manually divided finite vector. This supplies an exact one-step Bayesian filter, not a numerical filtering algorithm or approximation theorem. The maintained finite kernel separately composes policy transitions into an open-loop rollout, accumulates EFE against each successive predicted state law, and reconstructs a terminal posterior at positive evidence. The general `PolicyTree` carrier remains separate and does not identify every intermediate tree belief with this native posterior kernel. H1 closes exactly one exception: a finite belief index interprets its root as the selected two-observation posterior and proves that its single reachable successor commutes with one further `posteriorUpdate`; later updates are deliberately outside that carrier.

### Policies, Optimality, and Affordances {#sec:ai_policies_affordances}

#### Affordances and Reachability (fep-023) {#sec:ai_affordances}

The term *affordance*, borrowed from ecological psychology [@gibson1979ecological], has a precise formal meaning within Active Inference: the set of outcomes that an agent can render accessible through some choice of policy. Given a family of admissible policies $\Pi$ and a predictive distribution $q(\cdot \mid \pi)$ over outcomes for each $\pi \in \Pi$, the *affordance set* is

$$
\mathcal{A}(\Pi, q) \;=\; \{\, o : \exists \pi \in \Pi,\; q(o \mid \pi) > 0 \,\} \;=\; \bigcup_{\pi \in \Pi} \operatorname{supp}\!\bigl(q(\cdot \mid \pi)\bigr).
$$ {#eq:ai_affordance_set}

**fep-023** encodes reachability as the set of probability laws generated by an allowed finite policy set. It proves membership for an allowed policy, monotonicity under policy-set inclusion, and transfer of probability normalization to every reachable law. It does not define outcome support, optimize over the reachable-law set, or connect that set to fep-041's policy-conditioned information gain, so curiosity and niche-construction interpretations remain outside the row.

#### Optimal Policy Existence (fep-008) {#sec:ai_optimal_policy_existence}

Policy selection reduces to minimization of $G$ over the finite policy set. **fep-008** certifies that such a minimizer exists and that all minimizers share a common EFE value. Its `fep008_exists_minG` invokes Mathlib's `Finset.exists_min_image` to obtain an explicit minimizer $\pi^\star$ with $G(\pi^\star) \le G(\pi)$ for every $\pi \in \Pi$; the row's own second theorem, `fep008_min_agrees_on_value`, then shows that any two minimizers $\pi^\star_1, \pi^\star_2$ satisfy $G(\pi^\star_1) = G(\pi^\star_2)$, discharging that goal with Mathlib's `le_antisymm` applied to the two minimality hypotheses. The discrete, finite setting matches real Active-Inference implementations that enumerate a finite policy horizon; fep-008 is thus the small but essential existence theorem that downstream results (commitment to a specific action, deterministic policy extraction, value iteration on the EFE lattice) rely upon.

#### Mathlib Footprint and Verification Status {#sec:ai_mathlib_table}

| Topic | Actual Lean content | Semantic disposition | Modules imported (`Mathlib.` prefix omitted) | `sorry` count |
|-------|---------|----------|--------------------------|--------|
| fep-003 | Discounted `ENNReal` pragmatic cost with exact horizon increment | `{{topics.fep-003.semantic_disposition}}` | {{topics.fep-003.imported_modules}} | 0 |
| fep-007 | Positive, support-normalized finite sum-product message | `{{topics.fep-007.semantic_disposition}}` | {{topics.fep-007.imported_modules}} | 0 |
| fep-008 | Finite nonempty-set minimizer existence and value agreement | `{{topics.fep-008.semantic_disposition}}` | {{topics.fep-008.imported_modules}} | 0 |
| fep-020 | Normalized two-state transition, stationarity, exact iterates, convergence | `{{topics.fep-020.semantic_disposition}}` | {{topics.fep-020.imported_modules}} | 0 |
| fep-021 | Explicit `ENNReal` EFE convention with balance and order laws | `{{topics.fep-021.semantic_disposition}}` | {{topics.fep-021.imported_modules}} | 0 |
| fep-023 | Policy-indexed reachable probability laws and normalization transfer | `{{topics.fep-023.semantic_disposition}}` | {{topics.fep-023.imported_modules}} | 0 |
| fep-028 | Support-aware full finite softmax probability law | `{{topics.fep-028.semantic_disposition}}` | {{topics.fep-028.imported_modules}} | 0 |
| fep-033 | Deterministic transition-aware Bellman recursion | `{{topics.fep-033.semantic_disposition}}` | {{topics.fep-033.imported_modules}} | 0 |
| fep-034 | Native normalized transition--observation posterior filter | `{{topics.fep-034.semantic_disposition}}` | {{topics.fep-034.imported_modules}} | 0 |
| fep-041 | Native measure-KL information gain and zero-expectation law | `{{topics.fep-041.semantic_disposition}}` | {{topics.fep-041.imported_modules}} | 0 |
| fep-047 | `Matrix.mulVec` sum-product propagation with exact composition | `{{topics.fep-047.semantic_disposition}}` | {{topics.fep-047.imported_modules}} | 0 |
: Active Inference topics: the Lean content each row actually states, its semantic disposition, the modules its Lean body imports (generated from the body, `Mathlib.` omitted), and its `sorry` count.

**Representative formalization** — *Expected Free Energy (fep-003, [@eq:eq_4])*: On the maintained finite policy-conditioned carrier, EFE decomposes into pragmatic cost minus epistemic value:

$$
\EFE(\pi)
=
\underbrace{\operatorname{CE}\!\bigl(q_\pi(o),p_C(o)\bigr)}_{\text{pragmatic cost}}
-
\underbrace{I_{q_\pi}(S;O)}_{\text{epistemic value}} .
$$ {#eq:ai_efe_pragmatic_epistemic}

The production fep-003 sketch defines finite-horizon discounted pragmatic cost directly in `ENNReal`, proves its exact successor-horizon increment, and establishes monotonicity in both stage costs and horizon. fep-021 then combines that cost with an epistemic value under the package's explicit sign convention, and the composed theorem checks the balance. Those topic rows do not derive the probabilistic expression [@eq:ai_efe_pragmatic_epistemic]; the maintained finite carrier does so separately for a real-valued one-step policy-conditioned joint under full support. See [@sec:finite_kernel_efe], [@sec:catalogue-fep-003] in Appendix B, and [@sec:eqs-fep-003] in [@sec:appendix_c_latex_equations].

**Representative formalization** — *Optimal Policy Existence (fep-008)*: On a nonempty finite policy set, EFE achieves its minimum. The sketch invokes `Finset.exists_min_image` (producing a certified minimizer) and then proves that any two minimizers agree on $G$ via `le_antisymm`. This turns the *soft* statement "some policy is best under $G$" into a compiler-verifiable existence theorem — a small but important piece of machinery for downstream results where the agent commits to a specific action. Note the discrete setting matches real active-inference implementations that enumerate a finite policy horizon. Typeset statements: [@sec:eqs-fep-008] in [@sec:appendix_c_latex_equations]; Lean: [@sec:catalogue-fep-008] in Appendix B.

**Representative formalization** — *Affordances as Reachable Laws (fep-023)*: The sketch maps policies to probability measures and defines the reachable set as the image of an allowed finite policy set. It proves set monotonicity and that every reachable law inherits probability normalization. Inclusion is weak: added policies may induce an already-reachable law, so strict growth is not claimed. See [@sec:eqs-fep-023] in [@sec:appendix_c_latex_equations] and [@sec:catalogue-fep-023] in Appendix B.

**Depth landmarks.** fep-028 is a complete finite softmax law; fep-008 is a finite-set minimizer theorem; fep-021 fixes an explicit `ENNReal` EFE convention; fep-034 is a normalized posterior filter; and fep-041 uses native measure KL. The finite kernel supplies their missing shared model at a distinct real-valued finite layer and adds stage-updated cumulative EFE. fep-071 adds exact observation-dependent reoptimization; fep-128--134 add arbitrary finite-depth policy trees, optimality, open-loop dominance, treewise EFE, and a strict feedback witness; and fep-107--113 add independent-product and fixed two-agent collective laws. H1 then connects one exact learned posterior, one further update, one asymmetric optimal report, and the emitted action's exact transition on a selected finite model. Remaining limitations include the explicit real/`ENNReal` bridge, broader measure-level EFE equivalence, probabilistic selection or learning over policy trees, transition-aware planning on the H1 carrier, infinite or continuous carriers, arbitrary network topologies, and refinement to executable agents. Syntactic `mathlib_status`, semantic disposition, and current native evidence are reported separately in generated coverage and receipts.

**Mathlib4 module footprint (Active Inference).** Finite aggregation routes through `Algebra.BigOperators.Group.Finset`, while finite policy indices and images use `Data.Fin` and `Data.Finset`. The generated coverage report owns the exact topic-to-import incidence table. Conceptually, these modules supply the finite sums, support sets, minimizer existence, and image constructions on which the discrete policy layer depends; they do not by themselves establish a probabilistic EFE interpretation.

### What the Active Inference Theorems Collectively Establish {#sec:ai_synthesis}

The {{areas.ActiveInference.count}} rows can be grouped by intended role. At topic level they remain local facts; the maintained finite kernel composes their central probabilistic counterparts into one bounded agent model:

1. **EFE inputs and convention** — fep-003 provides discounted pragmatic cost, fep-041 provides native KL information gain, and fep-021 composes them under one explicit `ENNReal` sign convention.
2. **Inference operators** — fep-007 provides normalized local messages, fep-047 exact finite operator composition, and fep-017/fep-034 native posterior/filter kernels.
3. **Policy selection** — fep-008 and fep-028 cover deterministic finite argmin existence and stochastic softmax normalization; fep-012 adds the finite Shannon entropy regularizer.
4. **Multi-step planning** — fep-033 proves an exact deterministic Bellman recursion and boundary laws in `ENNReal`; the finite kernel composes policy-conditioned transitions, updates the predicted state law stage by stage, accumulates real-valued EFE, and proves prefix--suffix decomposition and support-qualified nonnegativity.
5. **Information value** — for a finite discrete model, fep-041 evaluated with its Bayesian reverse equals policy-conditioned mutual information in the extended nonnegative reals. A report of probability zero contributes zero for every fallback posterior, even one with infinite divergence from the prior.
6. **Optimization dynamics** — fep-032/fep-043 provide exact stable quadratic gradient dynamics, while fep-048 packages a global contraction interface.
7. **Stochastic dynamics** — fep-020 gives a normalized two-state Markov evolution with stationarity, exact iterates, and convergence.
8. **Distributional reachability** — fep-023 makes policies reach probability laws and transfers normalization, without yet supplying embodiment or an optimization theorem over that set.
9. **Controlled decisions and sophisticated planning substrates** — fep-065--071 add controlled-kernel normalization, positive-evidence belief updates, reachable finite-belief value preservation, soft Bellman/desirability recursion, a control posterior, and a strict two-stage feedback advantage; fep-128--134 extend this to arbitrary finite-depth observation-contingent trees, prove optimal-tree existence and open-loop dominance, and preserve an explicit strict-feedback boundary. H1 uses those substrates for one attained posterior-report decision and transition-consistent action, without upgrading that decision to EFE-optimal or transition-aware planning.
10. **Collective inference** — fep-107--113 prove independent-agent VFE/EFE additivity, positive-normalizer unit-weight product-of-experts pooling, mass conservation, fixed-matrix consensus contraction, and coupled-potential descent without inferring emergent agency.

No single theorem in this list proves Active Inference as a universal theory. The H1 terminal theorem does certify one particular synthetic discrete one-step chain: exact posterior learning, a posterior-dependent asymmetric report decision, and the emitted action's matching transition. It is not a certificate for an MDP implementation or a general active-inference agent. The broader package provides normalized updates, native posterior kernels, a shared finite policy-conditioned generative model, posterior VFE, both central EFE decompositions, prior-weighted policy/action selection, state-updating cumulative open-loop EFE, native information gain, controlled finite-belief recursion, arbitrary finite-depth observation-contingent policy trees with deterministic optimality, a strict feedback witness, and scoped collective laws. The remaining high-level obligations are distributions and learning over policy trees, transition-aware and EFE-optimal control on the shared H1 carrier, infinite-horizon or continuous-carrier planning, comparison across alternative EFE conventions, a finite-to-measure conditional-information bridge, arbitrary multiagent interaction structures, and a refinement relation to executable code.

All {{areas.ActiveInference.count}} rows carry **`mathlib_status: real`**, a source classification that is distinct from semantic maturity. The current native area rate, when backed by a claim-ready native receipt, is **`{{compile_rate.by_area.ActiveInference}}`**. Reproduce it with `uv run fep-formal verify --fail-on-warnings --receipt output/native-verification.json`; full Hermes/OpenGauss evidence remains a separate contract.
