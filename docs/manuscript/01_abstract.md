# Abstract: Auditing Free Energy Principle Formalisms in Lean 4 {#sec:abstract}

When an agent reads the same hidden bit twice, how much information has it
gained? A calculation that reuses the prior credits two bits. Conditioning
on the first exact reading of a fair bit credits one bit in total. This
difference affects expected free energy even when the sensor and preferences
stay fixed. We distinguish the variational objective for an
observed datum, the expected cost of a proposed policy and the
generalized objective with beliefs over missing outcomes. In a binary
example, changing a candidate state law doubles the future contribution
to generalized free energy while leaving its predicted outcomes unchanged.

We use Lean 4 to study which assumptions justify inference, control and
irreversibility claims associated with the Free Energy Principle (FEP).
For a fixed finite latent state and a finite adaptive policy tree, the sum
of conditional information gains equals the mutual information of the
complete observation sequence. It reaches the prior entropy exactly when
every leaf of positive probability identifies the state. In a separate
decision problem, choosing a sensor after a free observation reduces
optimal expected cost from $5/16$ to $3/16$. For finite Markov chains, a
stationary distribution can coexist with nonzero currents. The relative
entropy between forward and reversed samples per unit time can even diverge
as the sampling interval shrinks.

FEP_Formal records the statement, hypotheses and scope of each of
**{{total_topics}} topics** across {{total_areas}} areas.
Review classifies **{{semantic_dispositions.formalized}}** as directly
formalized at their stated scopes. The accompanying proofs and
counterexamples address specified models. Applying them to a biological
system still requires an observation model and evidence for its assumptions.

The pinned workspace uses Lean `{{lean_version}}` (`{{lean_toolchain}}`)
and Mathlib `{{mathlib_tag}}`. The native compilation rate is
**`{{compile_rate.total}}`** from evidence kind `{{verify.evidence_kind}}`.
Only a validated receipt for the complete roster with zero warnings and
zero `sorry` supports that rate. Optional Hermes/OpenGauss execution has
a separate claim-readiness check (`{{full.claim_ready}}`). Catalog generation
alone establishes neither result.

**Keywords:** Free Energy Principle, active inference, Lean 4, Mathlib, variational inference, Bayesian mechanics, information geometry, experiment comparison, entropy production.
