## Implications for the FEP Debate {#sec:implications_for_the_fep_debate}

Formalization can locate a disagreement more sharply, but it cannot decide which formal object best represents a biological system. The catalog therefore treats the critical literature as a source of proof obligations, not as a set of objections already answered by compilation. Its semantic audit asks, for every row, what is actually invariant, which assumptions do the work, whether the statement has a non-vacuous witness, and what stronger theorem would have to compile before the advertised interpretation was justified.

### Blanket Conditions (Biehl et al.) → fep-005 Response {#sec:blanket_conditions_biehl_et_al}

Biehl, Pollock, and Kanai [@biehl2021critique] challenge the generic use of Markov blankets in stochastic dynamics. At least three claims must be distinguished:

1. a finite set can be assigned to disjoint named blocks;
2. the random variables associated with those blocks satisfy a conditional-independence relation; and
3. a target dynamical system admits and preserves the relevant partition.

fep-005 proves the first claim exactly. Given `assign : Fin 20 → Fin 4`, it defines each block by filtering the finite universe, proves blocks with unequal labels are disjoint, characterizes membership, and proves that every state belongs to one and only one block. The assignment remains an input. No probability measure, conditional distribution, transition kernel, or dynamical invariance appears in the theorem type.

The finite blanket model introduces a joint law of the form
$P(b)P(i\mid b)P(e\mid b)$. For each occupied blanket state $b$ the
conditional law factorizes, giving zero conditional mutual information.
The discrete measure embedding also gives a `CondIndepFun` statement
for the selected construction. None of these probabilistic results can
follow from the labels alone.

A further test concerns time. The finite reference model (H1) has a
uniform invariant law on sixteen Boolean $(I,S,A,E)$ states. It factors
as $P(S,A)P(I\mid S,A)P(E\mid S,A)$, and the transition selected by
the model preserves it. The Gaussian example [@sec:h2_precision_conditioning]
locates the corresponding conditional-independence question in a
particular precision matrix. Moving from either example to a new
dynamical system requires checking the factorization for that system's law.

### Particular Partitions (Aguilera et al.) → fep-025 Response {#sec:particular_partitions_aguilera_et_al}

Aguilera et al. [@aguilera2022particular] question whether the “particular partition” and NESS constructions used in Bayesian mechanics apply generically. A typical informal decomposition invokes a stationary density, a drift decomposition, positive diffusion, an antisymmetric solenoidal operator, and regularity/divergence conditions. Proving an elementary fact about one of those ingredients does not prove the conjunction.

For a finite chain, fep-025 defines the current across an edge as
forward mass minus reverse mass. Stationarity sets the sum of outgoing
currents at each state to zero. The directed cycle gives a nonzero
current along every edge despite this cancellation. On a finite rate
generator, stationarity and detailed balance each transfer to the
entire semigroup. The directed cycle again separates them
[@sec:sampled_currents]. A continuous-space claim such as
[@eq:eq_helmholtz_current] also requires a stationary density, a
specified diffusion, regularity and boundary conditions.

### Math and Territorialism (Andrews) → Type System Response {#sec:math_and_territorialism_andrews}

Andrews [@andrews2021math] criticizes mathematical notation that shifts meaning or hides assumptions. Lean addresses part of this problem mechanically: a `Measure α`, a density, an `ℝ`-valued objective, and an `ℝ≥0∞` divergence cannot be silently identified. Hypotheses are explicit inputs, and theorem names resolve to concrete declarations at a pinned library revision.

One example is the meaning of subtraction in expected free energy.
Topic fep-021 uses truncated subtraction in the extended nonnegative
reals, so recovering the original cost by adding back the information
term requires a bound on that term. The finite model uses ordinary
real subtraction. Its risk-plus-ambiguity formula requires support of
the predicted outcomes by the preference law. If a fair bit is revealed
and the preference law forbids one of the two outcomes, the totalized
real score is $-\log 2$. The extended risk plus ambiguity is infinite.
The two conventions answer different questions precisely where a policy
places mass on a forbidden event.

Another example is normalization. Topic fep-031 proves positivity of
finite exponential weights and normalization on a nonempty support.
This leaves open which law solves a constrained problem. The finite
projection theorem in [@sec:affine_information_projection] determines
the support before deriving a logarithmic form for the minimizer.

### Colombo & Seriès and the Empirical-Adequacy Critique {#sec:colombo_series}

Empirical-adequacy critiques ask whether an FEP model rules out observations or predicts specific neural/behavioral phenomena. Lean has no access to those observations. It can help by fixing the mathematical content of a model, exposing auxiliary assumptions, and making alternative formal readings comparable. The empirical step still requires an observation model, data provenance, parameter-identification procedure, and a falsifiable statistical test outside the proof kernel.

### Falsifiability and Precision {#sec:falsifiability_precision}

Formalization improves three forms of auditability:

1. **Syntactic precision:** every symbol has a type and every cited theorem has a resolvable identifier.
2. **Deductive auditability:** the kernel checks that the conclusion follows from the stated hypotheses.
3. **Assumption localization:** competing readings can be compared by diffing their types and hypotheses.

It does not automatically improve empirical falsifiability. A theorem can be perfectly proved yet vacuous, conditional on the desired conclusion, or disconnected from measurable data. That is why the semantic disposition and non-vacuity fields are co-equal with the native compile result.

### Which conclusions share the same model? {#sec:theorems_addressing_contested_claims}

The H1 theorem
`FEPComposed.FiniteReferenceAgent.finiteReferenceAgent_terminal`
is a useful example of composition. Two true observations produce
the posterior $(1/10,9/10)$. The model updates once more and embeds
the resulting law into the sixteen-state system. Under an asymmetric
report loss, the decision rule responds to the observation and selects
the true report on this branch. The emitted action chooses a refresh
kernel. For this same updated law, applying the kernel strictly reduces
both finite and native KL to the same invariant distribution.

This chain uses a common set of intermediate values. Its report loss,
transition and update rule are supplied by the example. The theorem
therefore cannot establish that an arbitrary agent selects its action
by minimizing expected free energy. To test that claim one would have
to compare the two objectives on the same available actions and show
what happens at ties.

### What feasibility adds to a variational argument {#sec:moment_constraints_discussion}

Consider a finite state space with positive reference law $r$ and a
feasible list of moment constraints. The minimizer $p^*$ of
$D(p\|r)$ is unique. Its support consists of exactly the atoms given
positive mass by at least one feasible law. Every feasible $q$
satisfies

$$
D(q\|r) = D(q\|p^*)+D(p^*\|r).
$$ {#eq:feasible-kl-pythagoras}

For a uniform reference, minimizing the left side is equivalent to
maximizing entropy. Uniqueness of the law does not imply uniqueness of
its multipliers. Duplicating a constraint can make the multipliers
nonunique. Also, if one bit has required mean zero, every feasible law
excludes all outcomes where that bit equals one. Exponentiating a finite
potential against a strictly positive reference on the entire alphabet
cannot produce those zeros. The logarithmic formula applies on the
feasible support.

### Synthesis across models {#sec:synthesis_what_formalization_reveals}

The projection proof provides a second example of composition. A
probability table with prescribed row and column sums is a moment
problem with indicator statistics. For positive target marginals their
product is a strictly positive feasible table. A positive reference
then gives a scaled coupling. Lifting that table to a path law leaves
the conditional trajectories given the endpoints unchanged
[@sec:finite_bridge_scaling]. A diagonal reference can
only support equal endpoint marginals. Alternating rescalings can cycle
when those marginals differ. Positive denominators during an algorithm
therefore cannot take the place of a feasibility proof.

### Concrete Formalization Vignettes {#sec:concrete_vignettes}

**Native KL (fep-014).** The central zero characterization is:

```lean
theorem fep014_kl_eq_zero_iff (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    InformationTheory.klDiv μ ν = 0 ↔ μ = ν :=
  InformationTheory.klDiv_eq_zero_iff
```

The finite-measure instances are hypotheses of the zero characterization.
In particular, the codomain alone guarantees nonnegativity but cannot
identify the equality case.

**Variational remainder (fep-002).** Adding native KL to a supplied
surprisal gives the bound directly. The finite construction in
[@sec:finite_kernel_vfe] also derives the posterior from a joint law.
Each result can be checked at the point where its hypotheses enter.

**Global contraction (fep-048).** The hypothesis `ContractingWith c f`
controls pairs of inputs across the domain. The map $x\mapsto x/2$
has zero as its unique fixed point and converges there from every real
start. An inequality tested only at the fixed point would give no such
control on the iterates.

**Cross-topic results.** The coverage graph counts
{{formalism.metrics.theorem_witnessed_relations}} relations with named
witnesses. Of these, {{formalism.metrics.formal_relation_witnesses}}
give derivations or identifications. The other
{{formalism.metrics.formal_pairing_witnesses}} exhibit two results
together and leave implication open. Proofs within a shared module
have their own declarations and need not correspond to a graph edge.

### Limits of a formal argument {#sec:what_formalisation_does_not_do}

A factorization describes statistical dependence under a law. It
does not identify a causal mechanism. A decrease in KL describes a
comparison of distributions. Interpreting it as heat would require
a physical model with specified units and dynamics. These distinctions
apply even when the quantities can be computed exactly.

### Reviewing a machine-checkable claim {#sec:future_journal_verification}

For a proposed application, report the theorem, the model to which
it is applied and the evidence that each hypothesis holds in that
model. A reader should be able to trace one quantity from its definition
to the conclusion. In the path experiment, for instance, that means
being able to identify the reverse initial law and the order in which
the recorded states are read. Changing either can change the quantity
reported as entropy production.
