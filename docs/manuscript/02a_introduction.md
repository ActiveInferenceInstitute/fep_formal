# Introduction {#sec:introduction}

## Which assumptions make an inference valid? {#sec:the_verification_gap_in_mathematical_physics}

Consider a sensor that reveals a fair hidden bit without error. Its first
reading removes all uncertainty about the bit. A second exact reading
removes none. Yet both readings, considered separately under the original
prior, have the same positive information value. Both calculations are
correct. They condition on different information.

The distinction matters for the Free Energy Principle (FEP), which proposes
connections among perception, action and learning [@friston2010free].
Active inference assigns a value to information acquired through action
[@parr2022active]. Information geometry describes changes in statistical
models [@amari2016information]. Bayesian mechanics studies how such models
relate to dynamics [@dacosta2024bayesian]. To use a result from one setting
in another, a reader needs to know which distribution changes, which
quantities remain fixed and what the agent has already observed.

We ask three questions throughout the paper.

1. **What survives observation?** When can a channel preserve statistical
   information, and when can a second channel reconstruct what the first
   one obscured?
2. **What changes with the decision rule?** How do posterior updates,
   sensor prices and constraints on the initial or final distribution
   affect an optimum?
3. **What does a decrease in relative entropy measure?** Under what
   conditions does a chain relax toward stationarity, and what can
   comparisons of forward and reversed paths detect at stationarity?

These are mathematical questions about specified models. Critiques of
blanket decompositions, steady-state assumptions and changes of notation
[@biehl2021critique; @aguilera2022particular; @andrews2021math] motivate
a separate question about interpretation. Which properties of the chosen
model would still need evidence in an application?

## A bound and its assumptions {#sec:why_formal_verification_matters}

Take a fixed model $m$, an observation $s$ with positive evidence and a
hidden variable $\psi$. The recognition law $q(\psi\mid m)$ approximates
the posterior $p(\psi\mid s,m)$. Write $\KL$ for Kullback--Leibler
divergence. The posterior form of the variational bound is

$$
F[q, p] = \KL[q(\psi \mid m) \,\|\, p(\psi \mid s, m)] - \log p(s \mid m) \geq -\log p(s \mid m).
$$ {#eq:intro_vfe_bound}

The inequality follows from nonnegativity of KL. More work goes into
identifying the terms. For example, in a finite model, $p(s\mid m)$
is the sum of the joint masses over $\psi$. The posterior divides
those masses by this same number. To obtain a finite real KL, every
state with positive $q$ mass must have positive posterior mass. For
general probability measures, absolute continuity alone can still
leave infinite KL. A finite real identity requires integrability of
the log density ratio under $q$.

This example distinguishes three tasks. One can prove the inequality
for a supplied remainder, construct that remainder from a normalized
model, or show that a particular update reduces it. Each task needs its
own hypotheses. Even an exact minimizer says little about what an agent
does unless its update rule has been related to that minimizer.

## What Lean checks {#sec:interactive_theorem_provers_as_resolution_mechanism}

Lean 4 [@moura2021lean] checks a proof term against a precise statement.
Its community library Mathlib [@mathlib2020] supplies the probability,
analysis and algebra used here. The polynomial Freiman--Ruzsa proof
[@pfr2023lean] and Liquid Tensor Experiment [@scholze2022liquid] illustrate
how mathematical arguments can be organized into reusable declarations.
For this project the important feature is that reusing a declaration
requires satisfying its hypotheses. For instance, to use a formula for
a posterior at a particular observation, a proof may first have to show
that the observation has positive probability.

| Mathematical task | Object used in the proof | Question for review |
|---|---|---|
| State an inference problem | Probability measure and Markov kernel | Which variable is observed? |
| Compute a divergence | `InformationTheory.klDiv` or a finite real sum | Is infinity possible? |
| Choose an action | A policy indexed by remaining depth | Which past observations are available? |
| Compare paths | Forward and reversed laws on the same ordered coordinates | Which law starts the reverse experiment? |
: Choices that affect the meaning of a formal statement.

A failed proof attempt may expose a missing assumption, a poor choice of
representation or an incomplete argument. An explicit counterexample
can distinguish a false generalization from an unfinished proof.

## Variational inference and physical interpretation {#sec:context_fep_lean_mathlib}

Early accounts of the FEP [@friston2005theory; @friston2006free; @friston2010free]
and later work on perception and action [@friston2017active] motivate a
common variational objective. Using $o$ for the observation and $s$ for
the latent state in this convention, it is

$$
F = \mathbb{E}_{q}[\log q(s) - \log p(o, s)].
$$ {#eq:intro_vfe_expected}

Under the support and integrability conditions in
[@sec:formal_definition_variational_free_energy], Bayes' rule yields
[@eq:intro_vfe_bound] after relabeling the variables. The objective is the
negative evidence lower bound. A further interpretation in terms of
physical free energy requires a choice of energy, units and normalization
([@sec:thermo_helmholtz_bridge_derivation]). Work on Bayesian mechanics
and path integrals [@dacosta2024bayesian; @friston2024path] motivates
the path comparisons studied below. Our sampling limits concern finite
sequences of states.

## Proof search and statement selection {#sec:llm_itp_integration_beyond_problem_solving}

LeanDojo and ReProver [@yang2024leandojo], LEGO-Prover [@xin2024lego],
DeepSeek-Prover [@deepseek2024prover; @deepseek2025proverv2], AlphaProof
[@alphaproof2024] and Lean Copilot [@song2025copilot] address aspects of
proof search or proof assistance. A scientific formalization also requires
decisions about the object to model [@namjoshi2026fundamentals]. For
example, choosing between a fixed prior and a posterior updated at each
reading changes the statement before any proof search begins. In
FEP_Formal, the authors specify the canonical statements. A language model
can propose revisions or explanations for review.

## Reading the evidence {#sec:the_fep_lean_pipeline}

The catalog lists the mathematical claims and their reviewed scopes.
A native run compiles the canonical topic bodies in the pinned Lean
workspace. A separate audit resolves named declarations and inspects
their axioms. A full run also invokes Hermes and OpenGauss. Each run
report identifies the sources it used. The renderer checks the reports
before including execution claims in [@sec:quantitative_execution_metrics].

## Research contributions {#sec:contributions}

- **C1. A catalog of statements.** The `fep_formal` package links
  {{total_topics}} stable topics to Lean declarations, assumptions, examples
  and semantic reviews. The same data supply the per-topic appendix.
- **C2. Criteria for preserving information.** A finite-channel identity
  expresses the loss of KL as an average posterior discrepancy. A separate
  score identity identifies the loss of Fisher information. Counterexamples
  distinguish local preservation from recovery of an entire model.
- **C3. Decisions with partial information.** A history-dependent policy
  tree accounts for each conditional information gain once. Separate
  results characterize optimal sensor purchases and the decision cost of
  approximating one finite experiment by another.
- **C4. Constrained laws and dynamics.** A finite projection theorem gives
  the unique closest law in KL under feasible moment constraints and a
  positive reference. Applied to endpoint marginals it yields a finite
  path problem. A separate comparison of reverse experiments distinguishes
  relaxation from irreversible stationary currents.
- **C5. Evidence for reuse.** The coverage graph records
  {{formalism.metrics.theorem_witnessed_relations}} relations with Lean
  witnesses, including {{formalism.metrics.formal_relation_witnesses}}
  derivations or identifications and {{formalism.metrics.formal_pairing_witnesses}}
  pairings that place two statements side by side. Source checks,
  declaration audits and execution receipts let readers inspect each
  type of evidence separately.

The mathematical results include proofs in shared modules and separate
finite decision experiments. These extend the uses of the catalog
without changing the number or the scientific scope of its topics.

## Guide to the paper {#sec:paper_organization}

[@sec:background_and_related_work] fixes the notation and sign conventions.
[@sec:methodology_and_system_architecture] describes how we compare claims
and test their assumptions. Readers new to Lean can start at
[@sec:lean_4_a_primer_for_active_inference_researchers].

[@sec:formalisms_and_results] introduces the catalog across {{total_areas}}
areas. [@sec:finite_active_inference_kernel], [@sec:expanded_formalism_program]
and [@sec:formalism_catalogue_155] develop finite examples.
[@sec:horizon2_smooth_stochastic] covers selected Gaussian and stochastic
models. Readers can also start from a research question.

- For observation and recovery, compare [@sec:finite_channel_recovery],
  [@sec:fisher_after_observation] and [@sec:experiment_risk_order].
- For decisions, follow the repeated bit in [@sec:adaptive_transcript],
  the purchase problem in [@sec:finite_adaptive_prices] and the initial-law
  constraint in [@sec:path_control_initial].
- For dynamics, compare prescribed endpoints in [@sec:finite_bridge_scaling]
  with reversal of sampled paths in [@sec:sampled_currents].

[@sec:discussion] returns to the assumptions behind these comparisons.
[@sec:conclusion_and_future_work] summarizes their reach and gives
reproduction instructions. [@sec:appendix_comprehensive_formalisms_overview]
explains how to find the complete Lean body and typeset statements for
each topic in [@sec:appendix_b_full_topic_lean_catalogue].

## Notation {#sec:notation}

The table gives the main conventions. Local sections identify the observation and latent variables explicitly when changing notation.

| Symbol | Definition | Reference |
|--------|-----------|-----------|
| $\FE[q,p]$ | Variational free energy functional | [@sec:formal_definition_variational_free_energy], [@eq:eq_1] |
| $\EFE(\pi)$ | Expected free energy under policy $\pi$ | [@sec:the_theoretical_landscape], [@eq:eq_4] |
| $\KL[q \| p]$ | Kullback-Leibler divergence of $q$ relative to $p$ | [@sec:formal_definition_variational_free_energy], [@eq:eq_1] |
| $\Ent[q]$ | Shannon entropy of distribution $q$ | [@sec:the_theoretical_landscape] |
| $\E_q[\cdot]$ | Expectation under distribution $q$ | [@sec:formal_definition_variational_free_energy], [@eq:eq_1] |
| $\Omega, \mathcal{F}, P$ | Sample space, sigma-algebra, and probability measure | [@sec:lean_4_a_primer_for_active_inference_researchers] |
| $q \ll p$ | Absolute continuity of $q$ with respect to $p$ | [@sec:lean_4_a_primer_for_active_inference_researchers] |
| $\frac{dq}{dp}$ | Radon-Nikodym derivative | [@sec:mathlib4_and_measure_theoretic_probability] |
| `sorry` | Lean 4 tactic admitting a goal without proof | [@sec:the_sorry_mechanism_and_formalization_maturity] |
| $\nabla$ | Gradient operator (on statistical manifold or $\R^n$) | [@sec:the_theoretical_landscape] |
| $\Gamma$ | State in a Boltzmann--Gibbs weight | [@sec:the_theoretical_landscape] |
| $Q = -Q^\top$ | Skew-symmetric matrix in a drift decomposition | [@sec:the_theoretical_landscape], [@eq:eq_25] |
| $F, U, T, S$ | Helmholtz free energy, internal energy, temperature, entropy | [@sec:thermodynamics_results] |
: Notation used throughout the paper, with references to the relevant definitions.

## Mathematical location and transfer {#sec:intro_mathematical_location}

The mathematical supplement [@sec:math_positioning_supplement] organizes
results by the spaces, maps and hypotheses used in their proofs, drawing
on the presentation of result families in [@openaiMath2026]. The portable
methods and visual explorer associate each example with its mathematical
sources. For example, [@sec:finite_directed_deficiency] asks how closely
one channel can simulate another. [@sec:partial_deficiency_certificate]
shows what remains known if the search stops before finding the optimum.
The numerical interval and the general existence theorem answer different
questions.
