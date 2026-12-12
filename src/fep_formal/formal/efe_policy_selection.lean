module
public import FepSketches.controlled_markov
public import FepSketches.policy_tree
public import FepSketches.variational_duality

@[expose] public section

/-!
# Planning as inference: the EFE policy-selection bridge

Finite-carrier results connect expected-free-energy (EFE) policy
selection to the risk-plus-ambiguity decomposition and to
control-as-inference:

1. With fixed precision `γ > 0`, the Boltzmann control posterior
   `Q*(π) ∝ prior(π) · exp(-γ · G(π))` is the unique minimizer of the
   KL-regularized expected-cost objective `E_Q[G] + γ⁻¹ · KL(Q ‖ prior)`;
   the minimized value is `-γ⁻¹ · log Z` (Gibbs / Donsker-Varadhan algebra
   on the finite carrier). The candidate must be supported by the prior;
   the prior may contain zero-mass policies. Released full-support results
   remain special cases, including the constructive `GibbsCertificate`.
2. Under full support, minimizing expected free energy and minimizing risk
   plus ambiguity select the same policies; the finite argmin exists and is
   selected by the existing `finiteArgmin` owner.
3. On depth-indexed policy trees, the backward-inducted EFE-argmin tree
   attains exactly the optimal risk-plus-ambiguity value, and dually.
4. With hard preference zeros, the masked posterior uniquely minimizes
   the native extended objective at positive precision whenever an
   allowed policy has positive prior. Otherwise every law costs infinity.

The scaled Gibbs gap holds for every real precision. The divided objective
has a unique maximum at negative precision, while zero precision removes its
KL penalty. Explicit countermodels show why candidate support and the sign of
precision matter under finite totalized real KL. All proofs reuse the shared
`FiniteLaw`/`FiniteKernel` substrate; the one-step risk-plus-ambiguity identity
needs preference support only at predicted outcomes.
-/

namespace FEP.EFEPolicy

open FEP ActiveInference ControlledMarkov FiniteInformation PolicyTrees
  VariationalDuality Finset
open scoped BigOperators

variable {Action State Outcome Policy Belief Observation : Type*}
  [Fintype Action] [Fintype State] [Fintype Outcome] [Fintype Policy]
  [Fintype Belief] [Fintype Observation]

/-! ## Control as inference: the EFE Gibbs certificate -/

/-- Partition function of the EFE-induced exponential tilt:
`Z = ∑ π, prior π · exp(-γ · G π)`. -/
noncomputable def efeControlPartition (prior : FiniteLaw Action) (γ : ℝ)
    (cost : Action → ℝ) : ℝ :=
  boltzmannPartition prior (fun policy => γ * cost policy)

/-- KL-regularized expected-cost objective over candidate policy laws:
`E_Q[G] + γ⁻¹ · KL(Q ‖ prior)`. -/
noncomputable def efeControlObjective (prior : FiniteLaw Action) (γ : ℝ)
    (cost : Action → ℝ) (Q : FiniteLaw Action) : ℝ :=
  expectation Q cost + γ⁻¹ * finiteKL Q prior

/-- Gibbs certificate for the EFE tilt: reference `prior`, optimizer the
Boltzmann control posterior `Q*(π) ∝ prior(π) · exp(-γ · G π)`, potential
`-γ · G`, and log partition `log Z`. -/
noncomputable def efeGibbsCertificate (prior : FiniteLaw Action)
    (prior_pos : ∀ policy, 0 < prior policy) (γ : ℝ) (cost : Action → ℝ) :
    GibbsCertificate Action where
  reference := prior
  optimizer := controlPosterior prior γ cost
  potential := fun policy => -γ * cost policy
  logPartition := Real.log (efeControlPartition prior γ cost)
  reference_pos := prior_pos
  optimizer_pos := fun policy => by
    exact (boltzmannPosterior_pos_iff prior _ policy).mpr (prior_pos policy)
  log_optimizer := by
    intro policy
    have hlog := log_boltzmannPosterior prior (fun policy => γ * cost policy)
      policy (prior_pos policy)
    change Real.log (controlPosterior prior γ cost policy) =
      Real.log (prior policy) - γ * cost policy -
        Real.log (efeControlPartition prior γ cost) at hlog
    rw [hlog]
    ring

/-! ### Relative support and the sign of precision -/

/-- The control posterior is supported by its prior even when that prior is
sparse. Its exponential tilt cannot charge a forbidden policy. -/
theorem controlPosterior_relativeSupport (prior : FiniteLaw Action)
    (γ : ℝ) (cost : Action → ℝ) :
    ∀ policy, controlPosterior prior γ cost policy ≠ 0 → 0 < prior policy := by
  intro policy hmass
  apply (boltzmannPosterior_pos_iff prior _ policy).mp
  exact lt_of_le_of_ne ((controlPosterior prior γ cost).nonneg policy) hmass.symm

/-- Exact finite Gibbs gap for an arbitrary real precision and a candidate
supported by the prior. Unlike the divided objective, this scaled identity
also holds at zero precision. Shared zero atoms vanish before taking logs. -/
theorem efeControl_scaled_objective_eq_kl_sub_logPartition
    (prior : FiniteLaw Action) (γ : ℝ) (cost : Action → ℝ)
    (Q : FiniteLaw Action)
    (hsupport : ∀ policy, Q policy ≠ 0 → 0 < prior policy) :
    γ * expectation Q cost + finiteKL Q prior =
      finiteKL Q (controlPosterior prior γ cost) -
        Real.log (efeControlPartition prior γ cost) := by
  have hposterior : ∀ policy, Q policy ≠ 0 →
      0 < controlPosterior prior γ cost policy := by
    intro policy hmass
    exact (boltzmannPosterior_pos_iff prior _ policy).mpr (hsupport policy hmass)
  have hcross : crossEntropy Q (controlPosterior prior γ cost) =
      crossEntropy Q prior + γ * expectation Q cost +
        Real.log (efeControlPartition prior γ cost) := by
    have hterm : ∀ policy,
        -Q policy * Real.log (controlPosterior prior γ cost policy) =
          -Q policy * Real.log (prior policy) +
            γ * (Q policy * cost policy) +
              Q policy * Real.log (efeControlPartition prior γ cost) := by
      intro policy
      by_cases hmass : Q policy = 0
      · simp [hmass]
      · have hlog := log_boltzmannPosterior prior
          (fun policy => γ * cost policy) policy (hsupport policy hmass)
        change Real.log (controlPosterior prior γ cost policy) =
          Real.log (prior policy) - γ * cost policy -
            Real.log (efeControlPartition prior γ cost) at hlog
        rw [hlog]
        ring
    simp only [crossEntropy, expectation]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Q.sum_one, one_mul]
  rw [finiteKL_eq_crossEntropy_sub_entropy_of_relativeSupport Q prior hsupport,
    finiteKL_eq_crossEntropy_sub_entropy_of_relativeSupport Q _ hposterior, hcross]
  ring

/-- Relative support suffices for the divided objective at every nonzero
precision. Positivity is required for minimization, not for this identity. -/
theorem efeControlObjective_eq_kl_sub_logPartition_of_relativeSupport
    (prior : FiniteLaw Action) (γ : ℝ) (hγ : γ ≠ 0) (cost : Action → ℝ)
    (Q : FiniteLaw Action)
    (hsupport : ∀ policy, Q policy ≠ 0 → 0 < prior policy) :
    efeControlObjective prior γ cost Q =
      γ⁻¹ * (finiteKL Q (controlPosterior prior γ cost) -
        Real.log (efeControlPartition prior γ cost)) := by
  rw [← efeControl_scaled_objective_eq_kl_sub_logPartition prior γ cost Q hsupport]
  unfold efeControlObjective
  field_simp

/-- The exact optimizer value needs nonzero precision but no full prior
support. For negative precision it is a maximum rather than a minimum. -/
theorem efeControlObjective_optimizer_value (prior : FiniteLaw Action)
    (γ : ℝ) (hγ : γ ≠ 0) (cost : Action → ℝ) :
    efeControlObjective prior γ cost (controlPosterior prior γ cost) =
      -(γ⁻¹ * Real.log (efeControlPartition prior γ cost)) := by
  rw [efeControlObjective_eq_kl_sub_logPartition_of_relativeSupport prior γ hγ cost
    (controlPosterior prior γ cost) (controlPosterior_relativeSupport prior γ cost),
    finiteKL_self, zero_sub]
  ring

/-- For a supported candidate and nonzero precision, the signed objective gap
is exactly inverse precision times KL to the constructed posterior. -/
theorem efeControlObjective_sub_eq_kl_of_relativeSupport
    (prior : FiniteLaw Action) (γ : ℝ) (hγ : γ ≠ 0) (cost : Action → ℝ)
    (Q : FiniteLaw Action)
    (hsupport : ∀ policy, Q policy ≠ 0 → 0 < prior policy) :
    efeControlObjective prior γ cost Q -
        efeControlObjective prior γ cost (controlPosterior prior γ cost) =
      γ⁻¹ * finiteKL Q (controlPosterior prior γ cost) := by
  rw [efeControlObjective_eq_kl_sub_logPartition_of_relativeSupport prior γ hγ cost
    Q hsupport, efeControlObjective_optimizer_value prior γ hγ cost]
  ring

/-- At every nonzero precision, equality of the supported candidate's value
with the posterior's value characterizes that posterior exactly. -/
theorem efeControlObjective_eq_optimizer_iff_of_relativeSupport
    (prior : FiniteLaw Action) (γ : ℝ) (hγ : γ ≠ 0) (cost : Action → ℝ)
    (Q : FiniteLaw Action)
    (hsupport : ∀ policy, Q policy ≠ 0 → 0 < prior policy) :
    (efeControlObjective prior γ cost Q =
        efeControlObjective prior γ cost (controlPosterior prior γ cost)) ↔
      Q = controlPosterior prior γ cost := by
  rw [← sub_eq_zero,
    efeControlObjective_sub_eq_kl_of_relativeSupport prior γ hγ cost Q hsupport,
    mul_eq_zero, or_iff_right (inv_ne_zero hγ), finiteKL_eq_zero_iff]

/-- Positive precision gives a unique minimum on all laws supported by the
prior, including sparse priors. -/
theorem boltzmann_control_posterior_minimizes_efe_of_relativeSupport
    (prior : FiniteLaw Action) (γ : ℝ) (hγ : 0 < γ) (cost : Action → ℝ)
    (Q : FiniteLaw Action)
    (hsupport : ∀ policy, Q policy ≠ 0 → 0 < prior policy) :
    efeControlObjective prior γ cost (controlPosterior prior γ cost) ≤
        efeControlObjective prior γ cost Q ∧
      (efeControlObjective prior γ cost Q =
          efeControlObjective prior γ cost (controlPosterior prior γ cost) ↔
        Q = controlPosterior prior γ cost) := by
  refine ⟨?_, efeControlObjective_eq_optimizer_iff_of_relativeSupport
    prior γ hγ.ne' cost Q hsupport⟩
  have hgap := efeControlObjective_sub_eq_kl_of_relativeSupport
    prior γ hγ.ne' cost Q hsupport
  have hnonneg := mul_nonneg (inv_nonneg.mpr hγ.le)
    (finiteKL_nonneg Q (controlPosterior prior γ cost))
  linarith

/-- Every supported nonoptimizer has a strictly larger divided objective at
positive precision. -/
theorem efeControlObjective_optimizer_lt_of_relativeSupport
    (prior : FiniteLaw Action) (γ : ℝ) (hγ : 0 < γ) (cost : Action → ℝ)
    (Q : FiniteLaw Action)
    (hsupport : ∀ policy, Q policy ≠ 0 → 0 < prior policy)
    (hne : Q ≠ controlPosterior prior γ cost) :
    efeControlObjective prior γ cost (controlPosterior prior γ cost) <
      efeControlObjective prior γ cost Q := by
  have hmin := boltzmann_control_posterior_minimizes_efe_of_relativeSupport
    prior γ hγ cost Q hsupport
  exact lt_of_le_of_ne hmin.1 (fun heq => hne (hmin.2.mp heq.symm))

/-- Negative precision reverses the optimization direction: the constructed
posterior uniquely maximizes the divided objective on supported laws. -/
theorem boltzmann_control_posterior_maximizes_efe_of_negative_precision
    (prior : FiniteLaw Action) (γ : ℝ) (hγ : γ < 0) (cost : Action → ℝ)
    (Q : FiniteLaw Action)
    (hsupport : ∀ policy, Q policy ≠ 0 → 0 < prior policy) :
    efeControlObjective prior γ cost Q ≤
        efeControlObjective prior γ cost (controlPosterior prior γ cost) ∧
      (efeControlObjective prior γ cost Q =
          efeControlObjective prior γ cost (controlPosterior prior γ cost) ↔
        Q = controlPosterior prior γ cost) := by
  refine ⟨?_, efeControlObjective_eq_optimizer_iff_of_relativeSupport
    prior γ hγ.ne cost Q hsupport⟩
  have hgap := efeControlObjective_sub_eq_kl_of_relativeSupport
    prior γ hγ.ne cost Q hsupport
  have hnonpos := mul_nonpos_of_nonpos_of_nonneg (inv_lt_zero.mpr hγ).le
    (finiteKL_nonneg Q (controlPosterior prior γ cost))
  linarith

/-- A supported nonoptimizer has a strictly smaller divided objective at
negative precision, so a positive-precision minimizer reading would fail. -/
theorem efeControlObjective_lt_optimizer_of_negative_precision
    (prior : FiniteLaw Action) (γ : ℝ) (hγ : γ < 0) (cost : Action → ℝ)
    (Q : FiniteLaw Action)
    (hsupport : ∀ policy, Q policy ≠ 0 → 0 < prior policy)
    (hne : Q ≠ controlPosterior prior γ cost) :
    efeControlObjective prior γ cost Q <
      efeControlObjective prior γ cost (controlPosterior prior γ cost) := by
  have hmax := boltzmann_control_posterior_maximizes_efe_of_negative_precision
    prior γ hγ cost Q hsupport
  exact lt_of_le_of_ne hmax.1 (fun heq => hne (hmax.2.mp heq))

/-- Gibbs free-energy bridge: the divided KL-regularized objective equals
`γ⁻¹` times the Gibbs free energy of the EFE certificate. -/
theorem efeControlObjective_eq_gibbsFreeEnergy (prior : FiniteLaw Action)
    (prior_pos : ∀ policy, 0 < prior policy) (γ : ℝ) (hγ : 0 < γ)
    (cost : Action → ℝ) (Q : FiniteLaw Action) :
    efeControlObjective prior γ cost Q =
      γ⁻¹ * gibbsFreeEnergy (efeGibbsCertificate prior prior_pos γ cost) Q := by
  have hexp : ∑ policy, Q policy * (-γ * cost policy) =
      -(γ * ∑ policy, Q policy * cost policy) := by
    have hterm : ∀ policy : Action,
        Q policy * (-γ * cost policy) = -(γ * (Q policy * cost policy)) :=
      fun policy => by ring
    rw [Finset.sum_congr rfl (fun policy _ => hterm policy),
      Finset.sum_neg_distrib, Finset.mul_sum]
  unfold efeControlObjective gibbsFreeEnergy
  simp only [efeGibbsCertificate, expectation]
  rw [hexp]
  field_simp
  ring

/-- Planning-as-inference core identity: the KL-regularized expected-cost
objective at any candidate `Q` decomposes as `γ⁻¹ · KL(Q ‖ Q*)` plus the
negative expected log-partition. -/
theorem efeControlObjective_eq_kl_sub_logPartition (prior : FiniteLaw Action)
    (prior_pos : ∀ policy, 0 < prior policy) (γ : ℝ) (hγ : 0 < γ)
    (cost : Action → ℝ) (Q : FiniteLaw Action) :
    efeControlObjective prior γ cost Q =
      γ⁻¹ * (finiteKL Q (controlPosterior prior γ cost) -
        Real.log (efeControlPartition prior γ cost)) := by
  exact efeControlObjective_eq_kl_sub_logPartition_of_relativeSupport
    prior γ hγ.ne' cost Q (fun policy _ => prior_pos policy)

/-- Objective gap: any candidate law exceeds the control posterior's value by
exactly `γ⁻¹ · KL(Q ‖ Q*)`. -/
theorem efeControlObjective_sub_eq_kl (prior : FiniteLaw Action)
    (prior_pos : ∀ policy, 0 < prior policy) (γ : ℝ) (hγ : 0 < γ)
    (cost : Action → ℝ) (Q : FiniteLaw Action) :
    efeControlObjective prior γ cost Q -
        efeControlObjective prior γ cost (controlPosterior prior γ cost) =
      γ⁻¹ * finiteKL Q (controlPosterior prior γ cost) := by
  exact efeControlObjective_sub_eq_kl_of_relativeSupport
    prior γ hγ.ne' cost Q (fun policy _ => prior_pos policy)

/-- **Planning as inference, Boltzmann form.**  For fixed precision `γ > 0`
the Boltzmann control posterior `Q*(π) ∝ prior(π) · exp(-γ · G π)` induced by
the expected free energy minimizes the KL-regularized expected-cost objective
`E_Q[G] + γ⁻¹ · KL(Q ‖ prior)` over all normalized policy laws, and it is the
unique minimizer: attaining the optimum happens exactly at `Q*`. -/
theorem boltzmann_control_posterior_minimizes_efe (prior : FiniteLaw Action)
    (prior_pos : ∀ policy, 0 < prior policy) (γ : ℝ) (hγ : 0 < γ)
    (cost : Action → ℝ) (Q : FiniteLaw Action) :
    efeControlObjective prior γ cost (controlPosterior prior γ cost) ≤
      efeControlObjective prior γ cost Q ∧
    (efeControlObjective prior γ cost Q =
        efeControlObjective prior γ cost (controlPosterior prior γ cost) ↔
      Q = controlPosterior prior γ cost) := by
  exact boltzmann_control_posterior_minimizes_efe_of_relativeSupport
    prior γ hγ cost Q (fun policy _ => prior_pos policy)

/-- The minimized value is the negative expected log-partition
`-γ⁻¹ · log Z` of the EFE tilt. -/
theorem boltzmann_control_posterior_minimal_value (prior : FiniteLaw Action)
    (prior_pos : ∀ policy, 0 < prior policy) (γ : ℝ) (hγ : 0 < γ)
    (cost : Action → ℝ) :
    efeControlObjective prior γ cost (controlPosterior prior γ cost) =
      -(γ⁻¹ * Real.log (efeControlPartition prior γ cost)) := by
  rw [efeControlObjective_eq_kl_sub_logPartition_of_relativeSupport prior γ hγ.ne'
    cost (controlPosterior prior γ cost) (fun policy _ => prior_pos policy),
    finiteKL_self, zero_sub]
  ring

/-! ### Sparse and precision-boundary witnesses -/

/-- A nontrivial sparse prior: two equiprobable admissible policies and one
forbidden policy, on the existing normalized finite-law carrier. -/
noncomputable def sparseGibbsPrior : FiniteLaw (Fin 3) where
  mass := ![1 / 2, 1 / 2, 0]
  nonneg policy := by fin_cases policy <;> norm_num
  sum_one := by norm_num [Fin.sum_univ_succ]

/-- The negative potential `[0, log 3, 7]`. A large potential on the forbidden
third policy still cannot create posterior support. -/
noncomputable def sparseGibbsCost : Fin 3 → ℝ := ![0, -Real.log 3, -7]

/-- The sparse witness has an exact positive normalizer, without any
contribution from its forbidden third policy. -/
theorem sparseGibbs_partition :
    efeControlPartition sparseGibbsPrior 1 sparseGibbsCost = 2 := by
  norm_num [efeControlPartition, boltzmannPartition, boltzmannWeight,
    sparseGibbsPrior, sparseGibbsCost, Fin.sum_univ_succ,
    Real.exp_log (by norm_num : (0 : ℝ) < 3)]

/-- The constructed sparse optimizer has masses `[1/4, 3/4, 0]`. -/
theorem sparseGibbs_posterior_mass (policy : Fin 3) :
    controlPosterior sparseGibbsPrior 1 sparseGibbsCost policy =
      ![1 / 4, 3 / 4, 0] policy := by
  change sparseGibbsPrior policy * Real.exp (-(1 * sparseGibbsCost policy)) /
    efeControlPartition sparseGibbsPrior 1 sparseGibbsCost = _
  rw [sparseGibbs_partition]
  fin_cases policy <;>
    norm_num [sparseGibbsPrior, sparseGibbsCost,
      Real.exp_log (by norm_num : (0 : ℝ) < 3)]

/-- The sparse reference is a supported strict nonoptimizer, and the large
potential on its zero atom leaves that atom exactly zero. -/
theorem sparseGibbs_supported_strict_gap :
    efeControlObjective sparseGibbsPrior 1 sparseGibbsCost
        (controlPosterior sparseGibbsPrior 1 sparseGibbsCost) <
      efeControlObjective sparseGibbsPrior 1 sparseGibbsCost sparseGibbsPrior ∧
        controlPosterior sparseGibbsPrior 1 sparseGibbsCost 2 = 0 := by
  have hsupport : ∀ policy, sparseGibbsPrior policy ≠ 0 →
      0 < sparseGibbsPrior policy := by
    intro policy hmass
    exact lt_of_le_of_ne (sparseGibbsPrior.nonneg policy) hmass.symm
  have hne : sparseGibbsPrior ≠
      controlPosterior sparseGibbsPrior 1 sparseGibbsCost := by
    intro heq
    have hmass := congrArg (fun law : FiniteLaw (Fin 3) => law 0) heq
    rw [sparseGibbs_posterior_mass] at hmass
    norm_num [sparseGibbsPrior] at hmass
  refine ⟨efeControlObjective_optimizer_lt_of_relativeSupport
    sparseGibbsPrior 1 (by norm_num) sparseGibbsCost sparseGibbsPrior hsupport hne, ?_⟩
  simpa using sparseGibbs_posterior_mass 2

/-- The same sparse model exhibits a strict maximum at every negative
precision: a supported point mass has strictly smaller divided objective. -/
theorem sparseGibbs_negative_precision_strict_gap (γ : ℝ) (hγ : γ < 0) :
    efeControlObjective sparseGibbsPrior γ sparseGibbsCost
        (FiniteLaw.pointMass 0) <
      efeControlObjective sparseGibbsPrior γ sparseGibbsCost
        (controlPosterior sparseGibbsPrior γ sparseGibbsCost) := by
  have hsupport : ∀ policy, (FiniteLaw.pointMass (0 : Fin 3)) policy ≠ 0 →
      0 < sparseGibbsPrior policy := by
    intro policy hmass
    fin_cases policy <;> norm_num [FiniteLaw.pointMass, sparseGibbsPrior] at *
  have hne : FiniteLaw.pointMass (0 : Fin 3) ≠
      controlPosterior sparseGibbsPrior γ sparseGibbsCost := by
    intro heq
    have hpositive : 0 < controlPosterior sparseGibbsPrior γ sparseGibbsCost 1 :=
      (boltzmannPosterior_pos_iff sparseGibbsPrior _ 1).mpr (by
        norm_num [sparseGibbsPrior])
    rw [← heq] at hpositive
    norm_num [FiniteLaw.pointMass] at hpositive
  exact efeControlObjective_lt_optimizer_of_negative_precision
    sparseGibbsPrior γ hγ sparseGibbsCost _ hsupport hne

/-- Countermodel to dropping relative support: with positive precision, a
law charging a forbidden policy beats the constructed posterior under the
finite totalized KL convention. This is not extended-real KL minimization. -/
theorem zeroReference_unsupported_candidate_beats_posterior :
    let prior : FiniteLaw Bool := FiniteLaw.pointMass false
    let candidate : FiniteLaw Bool := FiniteLaw.pointMass true
    let cost : Bool → ℝ := fun policy => if policy then -2 else 0
    (prior true = 0 ∧ candidate true = 1) ∧
      efeControlObjective prior 1 cost candidate <
        efeControlObjective prior 1 cost (controlPosterior prior 1 cost) := by
  dsimp only
  have hposterior : controlPosterior (FiniteLaw.pointMass false) 1
      (fun policy : Bool => if policy then -2 else 0) = FiniteLaw.pointMass false := by
    apply FiniteLaw.ext_mass
    funext policy
    cases policy <;>
      norm_num [controlPosterior, boltzmannPosterior, boltzmannWeight,
        boltzmannPartition, FiniteLaw.pointMass, Fintype.sum_bool]
  rw [hposterior]
  simp only [efeControlObjective, finiteKL_self,
    finiteKL_disjoint_pointMass_totalized]
  norm_num [expectation, FiniteLaw.pointMass, Fintype.sum_bool]

/-- Zero precision leaves the prior unchanged but removes the divided KL
penalty. With nonconstant costs, that posterior need not minimize the
remaining expected cost, even though the prior has full support. -/
theorem zeroPrecision_prior_not_minimizer :
    let prior : FiniteLaw Bool := FiniteLaw.uniform
    let cost : Bool → ℝ := fun policy => if policy then 1 else 0
    (∀ policy, 0 < prior policy) ∧ controlPosterior prior 0 cost = prior ∧
      efeControlObjective prior 0 cost (FiniteLaw.pointMass false) <
        efeControlObjective prior 0 cost (controlPosterior prior 0 cost) := by
  dsimp only
  have hposterior : controlPosterior (FiniteLaw.uniform : FiniteLaw Bool) 0
      (fun policy : Bool => if policy then 1 else 0) = FiniteLaw.uniform := by
    simpa [controlPosterior] using
      boltzmannPosterior_zero_energy (FiniteLaw.uniform : FiniteLaw Bool)
  rw [hposterior]
  norm_num [efeControlObjective, expectation, FiniteLaw.pointMass,
    FiniteLaw.uniform, Fintype.sum_bool]

/-! ## The finite EFE-argmin policy minimizes risk plus ambiguity -/

/-- On a full-support generative model the EFE-argmin selection rule and the
risk-plus-ambiguity selection rule select the same policies: a policy
minimizes expected free energy exactly when it minimizes risk plus
ambiguity. -/
theorem argminEFE_eq_risk_add_ambiguity
    (model : GenerativeModel Policy State Outcome) (support : FullSupport model)
    (policy : Policy) :
    (∀ alternative : Policy,
        expectedFreeEnergy model policy ≤ expectedFreeEnergy model alternative) ↔
    (∀ alternative : Policy,
        risk model policy + ambiguity model policy ≤
          risk model alternative + ambiguity model alternative) := by
  constructor
  · intro hmin alternative
    rw [← expectedFreeEnergy_eq_risk_add_ambiguity model policy support,
      ← expectedFreeEnergy_eq_risk_add_ambiguity model alternative support]
    exact hmin alternative
  · intro hmin alternative
    rw [expectedFreeEnergy_eq_risk_add_ambiguity model policy support,
      expectedFreeEnergy_eq_risk_add_ambiguity model alternative support]
    exact hmin alternative

/-- The finite EFE-argmin policy — the `finiteArgmin` selection whose
existence content is the `fep008` `exists_minG` owner — minimizes risk plus
ambiguity under full support. -/
theorem finiteArgminEFE_minimizes_risk_add_ambiguity
    (model : GenerativeModel Policy State Outcome) (support : FullSupport model)
    [Nonempty Policy] (alternative : Policy) :
    risk model (finiteArgmin (expectedFreeEnergy model)) +
        ambiguity model (finiteArgmin (expectedFreeEnergy model)) ≤
      risk model alternative + ambiguity model alternative := by
  rw [← expectedFreeEnergy_eq_risk_add_ambiguity model alternative support,
    ← expectedFreeEnergy_eq_risk_add_ambiguity model
      (finiteArgmin (expectedFreeEnergy model)) support]
  exact finiteArgmin_le _ alternative

/-- An EFE-minimizing policy exists on every nonempty finite policy carrier
(the `exists_minG` content of `fep008` on the generative-model carrier). -/
theorem exists_EFE_minimizing_policy
    (model : GenerativeModel Policy State Outcome) [Nonempty Policy] :
    ∃ policy : Policy, ∀ alternative : Policy,
      expectedFreeEnergy model policy ≤ expectedFreeEnergy model alternative :=
  exists_finite_minimizer _

/-! ## Tree-level agreement of the EFE and risk-plus-ambiguity optima -/

/-- The backward-inducted EFE-argmin tree, evaluated under the
risk-plus-ambiguity tree model, attains exactly the optimal
risk-plus-ambiguity value; and dually, the risk-plus-ambiguity-optimal tree
attains exactly the optimal EFE value. -/
theorem policyTree_value_agreement [Nonempty Action]
    (model : EFEPolicyTreeModel Belief State Action Observation)
    (depth : ℕ) (belief : Belief) :
    policyTreeValue (riskAmbiguityPolicyTreeModel model)
        (optimalPolicyTree (efePolicyTreeModel model) depth belief) belief =
      optimalTreeValue (riskAmbiguityPolicyTreeModel model) depth belief ∧
    policyTreeValue (efePolicyTreeModel model)
        (optimalPolicyTree (riskAmbiguityPolicyTreeModel model) depth belief)
          belief =
      optimalTreeValue (efePolicyTreeModel model) depth belief := by
  constructor
  · calc
      policyTreeValue (riskAmbiguityPolicyTreeModel model)
          (optimalPolicyTree (efePolicyTreeModel model) depth belief) belief
        = policyTreeValue (efePolicyTreeModel model)
            (optimalPolicyTree (efePolicyTreeModel model) depth belief) belief :=
            (policyTree_efe_eq_risk_add_ambiguity model
              (optimalPolicyTree (efePolicyTreeModel model) depth belief)
              belief).symm
      _ = optimalTreeValue (efePolicyTreeModel model) depth belief :=
          optimalPolicyTree_value (efePolicyTreeModel model) depth belief
      _ = optimalTreeValue (riskAmbiguityPolicyTreeModel model) depth belief :=
          optimalEFEValue_eq_riskAmbiguity model depth belief
  · calc
      policyTreeValue (efePolicyTreeModel model)
          (optimalPolicyTree (riskAmbiguityPolicyTreeModel model) depth belief)
          belief
        = policyTreeValue (riskAmbiguityPolicyTreeModel model)
            (optimalPolicyTree (riskAmbiguityPolicyTreeModel model) depth belief)
            belief :=
            policyTree_efe_eq_risk_add_ambiguity model
              (optimalPolicyTree (riskAmbiguityPolicyTreeModel model)
                depth belief) belief
      _ = optimalTreeValue (riskAmbiguityPolicyTreeModel model) depth belief :=
          optimalPolicyTree_value (riskAmbiguityPolicyTreeModel model)
            depth belief
      _ = optimalTreeValue (efePolicyTreeModel model) depth belief :=
          (optimalEFEValue_eq_riskAmbiguity model depth belief).symm

/-! ## Expected free energy under one policy's predictive support

The entropy identity survives sparse state and outcome laws. The logarithmic
preference identity needs positivity only on occupied outcomes. Native KL
keeps the singular case separate from the totalized real score.
-/

/-- A finite law has zero entropy precisely when it is concentrated on one atom. -/
theorem entropy_eq_zero_iff_pointMass [DecidableEq State] (p : FiniteLaw State) :
    entropy p = 0 ↔ ∃ x, p = FiniteLaw.pointMass x := by
  constructor
  · intro h
    have hpos : 0 < ∑ x, p x := by rw [p.sum_one]; norm_num
    obtain ⟨x, _, hx⟩ :=
      (Finset.sum_pos_iff_of_nonneg (fun y _ => p.nonneg y)).mp hpos
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun y _ => Real.negMulLog_nonneg (p.nonneg y) (p.mass_le_one y))).mp h x
        (Finset.mem_univ x)
    have hx1 : p x = 1 := by
      by_contra hne
      have hlog := Real.log_neg hx (lt_of_le_of_ne (p.mass_le_one x) hne)
      rw [Real.negMulLog_def] at hterm
      exact (mul_ne_zero (neg_ne_zero.mpr hx.ne') hlog.ne) hterm
    let q := FiniteLaw.pointMass x
    have hle (y : State) : q y ≤ p y := by
      by_cases hy : y = x
      · simp [q, FiniteLaw.pointMass, hy, hx1]
      · simpa [q, FiniteLaw.pointMass, hy] using p.nonneg y
    have hsum : ∑ y, (p y - q y) = 0 := by
      rw [Finset.sum_sub_distrib, p.sum_one, q.sum_one, sub_self]
    refine ⟨x, FiniteLaw.ext_mass ?_⟩
    funext y
    exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun z _ => sub_nonneg.mpr (hle z))).mp hsum y (Finset.mem_univ y))
  · rintro ⟨x, rfl⟩
    apply Finset.sum_eq_zero
    intro y _
    by_cases hy : y = x <;> simp [FiniteLaw.pointMass, hy]

/-- Zero conditional entropy constrains only the rows reached by the prior. -/
theorem conditionalEntropy_eq_zero_iff_pointMass [DecidableEq Outcome]
    (p : FiniteLaw State) (L : FiniteKernel State Outcome) :
    conditionalEntropy p L = 0 ↔
      ∀ x, 0 < p x → ∃ y, L.row x = FiniteLaw.pointMass y := by
  constructor
  · intro h x hx
    have ht := (Finset.sum_eq_zero_iff_of_nonneg
      (fun z _ => mul_nonneg (p.nonneg z) (entropy_nonneg (L.row z)))).mp h x
        (Finset.mem_univ x)
    exact (entropy_eq_zero_iff_pointMass _).mp ((mul_eq_zero.mp ht).resolve_left hx.ne')
  · intro h
    apply Finset.sum_eq_zero
    intro x _
    rcases (p.nonneg x).eq_or_lt with hx | hx
    · rw [← hx, zero_mul]
    · rw [(entropy_eq_zero_iff_pointMass _).mpr (h x hx), mul_zero]

/-- Unused states and outcomes require no positivity assumptions for mutual information. -/
theorem epistemicValue_eq_entropy_sub_ambiguity_sparse
    (model : GenerativeModel Policy State Outcome) (policy : Policy) :
    epistemicValue model policy =
      entropy (predictedOutcome model policy) - ambiguity model policy := by
  have hfst : (predictedJoint model policy).fstMarginal =
      predictedState model policy :=
    FiniteLaw.ext_mass (funext (predictedJoint_fstMarginal_mass model policy))
  rw [epistemicValue, mutualInformation_eq_entropy_marginals_without_support,
    hfst, predictedJoint_sndMarginal, predictedJoint,
    entropy_joint_eq_add_conditional, ambiguity]
  ring

/-- The candidate policy's predictive support suffices for the risk decomposition. -/
theorem expectedFreeEnergy_eq_risk_add_ambiguity_of_relativeSupport
    (model : GenerativeModel Policy State Outcome) (policy : Policy)
    (hs : ∀ y, 0 < predictedOutcome model policy y → 0 < model.preferences y) :
    expectedFreeEnergy model policy = risk model policy + ambiguity model policy := by
  rw [expectedFreeEnergy, epistemicValue_eq_entropy_sub_ambiguity_sparse,
    pragmaticCost, risk, finiteKL_eq_crossEntropy_sub_entropy_of_relativeSupport _ _
      (fun y hy => hs y (lt_of_le_of_ne ((predictedOutcome model policy).nonneg y) hy.symm))]
  ring

/-- Nonnegativity of the real score with relative preference support. -/
theorem expectedFreeEnergy_nonneg_of_relativeSupport
    (model : GenerativeModel Policy State Outcome) (policy : Policy)
    (hs : ∀ y, 0 < predictedOutcome model policy y → 0 < model.preferences y) :
    0 ≤ expectedFreeEnergy model policy := by
  rw [expectedFreeEnergy_eq_risk_add_ambiguity_of_relativeSupport model policy hs]
  exact add_nonneg (finiteKL_nonneg _ _) (conditionalEntropy_nonneg _ _)

/-- A zero score requires exact preference matching and deterministic occupied rows. -/
theorem expectedFreeEnergy_eq_zero_iff_of_relativeSupport [DecidableEq Outcome]
    (model : GenerativeModel Policy State Outcome) (policy : Policy)
    (hs : ∀ y, 0 < predictedOutcome model policy y → 0 < model.preferences y) :
    expectedFreeEnergy model policy = 0 ↔
      predictedOutcome model policy = model.preferences ∧
        ∀ x, 0 < predictedState model policy x →
          ∃ y, model.likelihood.row x = FiniteLaw.pointMass y := by
  rw [expectedFreeEnergy_eq_risk_add_ambiguity_of_relativeSupport model policy hs,
    risk, ambiguity, ← finiteKL_eq_zero_iff, ← conditionalEntropy_eq_zero_iff_pointMass]
  exact add_eq_zero_iff_of_nonneg (finiteKL_nonneg _ _) (conditionalEntropy_nonneg _ _)

section NativeEFE

open MeasureTheory
open scoped ENNReal MeasureTheory

/-- Extended risk plus ambiguity using Mathlib KL of the discrete outcome measures. -/
noncomputable def extendedExpectedFreeEnergy [MeasurableSpace Outcome]
    (model : GenerativeModel Policy State Outcome) (policy : Policy) : ℝ≥0∞ :=
  InformationTheory.klDiv (finiteWeightMeasure (predictedOutcome model policy))
      (finiteWeightMeasure model.preferences) + ENNReal.ofReal (ambiguity model policy)

/-- On supported predictions this native value embeds the unchanged real objective. -/
theorem extendedExpectedFreeEnergy_eq_of_relativeSupport
    [MeasurableSpace Outcome] [DiscreteMeasurableSpace Outcome]
    (model : GenerativeModel Policy State Outcome) (policy : Policy)
    (hs : ∀ y, 0 < predictedOutcome model policy y → 0 < model.preferences y) :
    extendedExpectedFreeEnergy model policy = ENNReal.ofReal (expectedFreeEnergy model policy) := by
  rw [extendedExpectedFreeEnergy, klDiv_finiteWeightMeasure _ _
      (predictedOutcome model policy).nonneg model.preferences.nonneg
      (fun y hy => hs y (lt_of_le_of_ne ((predictedOutcome model policy).nonneg y) hy.symm)),
    expectedFreeEnergy_eq_risk_add_ambiguity_of_relativeSupport model policy hs,
    risk, ambiguity, ENNReal.ofReal_add (finiteKL_nonneg _ _) (conditionalEntropy_nonneg _ _)]
  rfl

/-- An occupied, preference-forbidden atom is exactly the native infinity boundary. -/
theorem extendedExpectedFreeEnergy_eq_top_iff
    [MeasurableSpace Outcome] [DiscreteMeasurableSpace Outcome]
    (model : GenerativeModel Policy State Outcome) (policy : Policy) :
    extendedExpectedFreeEnergy model policy = ∞ ↔
      ∃ y, 0 < predictedOutcome model policy y ∧ model.preferences y = 0 := by
  constructor
  · intro h
    by_contra hbad
    have hs (y : Outcome) (hy : 0 < predictedOutcome model policy y) : 0 < model.preferences y :=
      lt_of_le_of_ne (model.preferences.nonneg y) (fun he => hbad ⟨y, hy, he.symm⟩)
    rw [extendedExpectedFreeEnergy_eq_of_relativeSupport model policy hs] at h
    exact ENNReal.ofReal_ne_top h
  · rintro ⟨y, hy, hzero⟩
    have hsingular : ¬ finiteWeightMeasure (predictedOutcome model policy) ≪
        finiteWeightMeasure model.preferences := by
      intro hac
      have hc : finiteWeightMeasure model.preferences {y} = 0 := by
        rw [finiteWeightMeasure_singleton, hzero, ENNReal.ofReal_zero]
      have h := hac hc
      rw [finiteWeightMeasure_singleton] at h
      exact (ENNReal.ofReal_pos.mpr hy).ne' h
    rw [extendedExpectedFreeEnergy, InformationTheory.klDiv_of_not_ac hsingular, top_add]

/-! ### A fair bit on a three-atom alphabet -/

/-- In revealing mode only the unused third row is noisy. In noise mode all
rows ignore the state. Both modes produce the same sparse predictive law. -/
noncomputable def sparseEFEModel (noise : Bool) (pref : FiniteLaw (Fin 3)) :
    GenerativeModel Unit (Fin 3) (Fin 3) where
  initialState := sparseGibbsPrior
  transition _ := FiniteKernel.identity
  likelihood :=
    let row (x : Fin 3) := if noise = true ∨ x = 2 then sparseGibbsPrior else FiniteLaw.pointMass x
    ⟨fun x => (row x).mass, fun x => (row x).nonneg, fun x => (row x).sum_one⟩
  preferences := pref
  policyPrior := FiniteLaw.pointMass ()

/-- Revealing and noisy channels give the same prediction for every preference. -/
theorem sparseEFE_prediction (noise : Bool) (pref : FiniteLaw (Fin 3)) :
    predictedOutcome (sparseEFEModel noise pref) () = sparseGibbsPrior := by
  apply FiniteLaw.ext_mass
  funext y
  rw [predictedOutcome, predictedState]
  cases noise <;> fin_cases y <;>
    norm_num [sparseEFEModel, FiniteKernel.predictive_identity,
      FiniteKernel.predictive_mass, sparseGibbsPrior, FiniteLaw.pointMass, Fin.sum_univ_succ]

/-- Noise in an unused row does not contribute to ambiguity. -/
theorem sparseEFE_ambiguity (noise : Bool) (pref : FiniteLaw (Fin 3)) :
    ambiguity (sparseEFEModel noise pref) () = if noise then Real.log 2 else 0 := by
  rw [ambiguity, predictedState]
  cases noise <;>
    norm_num [sparseEFEModel, FiniteKernel.predictive_identity, conditionalEntropy,
      FiniteKernel.row, entropy, sparseGibbsPrior, FiniteLaw.pointMass, Fin.sum_univ_succ,
      Real.negMulLog_eq_neg, show Real.log (1 / 2) = -Real.log 2 by rw [one_div, Real.log_inv]]
  ring

/-- The two supported scores distinguish perfect revelation from independent noise. -/
theorem sparseEFE_supported (noise : Bool) :
    expectedFreeEnergy (sparseEFEModel noise sparseGibbsPrior) () =
      if noise then Real.log 2 else 0 := by
  have hs (y : Fin 3) (hy : 0 < predictedOutcome (sparseEFEModel noise sparseGibbsPrior) () y) :
      0 < (sparseEFEModel noise sparseGibbsPrior).preferences y := by
    rw [sparseEFE_prediction] at hy
    exact hy
  rw [expectedFreeEnergy_eq_risk_add_ambiguity_of_relativeSupport _ _ hs,
    risk, sparseEFE_prediction, sparseEFE_ambiguity]
  rw [show (sparseEFEModel noise sparseGibbsPrior).preferences =
      sparseGibbsPrior from rfl, finiteKL_self, zero_add]

/-- The same revealing likelihood has negative totalized score and infinite
native score when preference forbids the second output. -/
theorem sparseEFE_forbidden :
    let model := sparseEFEModel false (FiniteLaw.pointMass 0)
    pragmaticCost model () = 0 ∧ expectedFreeEnergy model () = -Real.log 2 ∧
      expectedFreeEnergy model () < 0 ∧ extendedExpectedFreeEnergy model () = ∞ := by
  dsimp only
  have hc : pragmaticCost (sparseEFEModel false (FiniteLaw.pointMass 0)) () = 0 := by
    rw [pragmaticCost, sparseEFE_prediction]
    norm_num [crossEntropy, sparseEFEModel, sparseGibbsPrior, FiniteLaw.pointMass, Fin.sum_univ_succ]
  have he : entropy sparseGibbsPrior = Real.log 2 := by
    norm_num [entropy, sparseGibbsPrior, Fin.sum_univ_succ, Real.negMulLog_eq_neg,
      show Real.log (1 / 2) = -Real.log 2 by rw [one_div, Real.log_inv]]
    ring
  have hg : expectedFreeEnergy (sparseEFEModel false (FiniteLaw.pointMass 0)) () = -Real.log 2 := by
    rw [expectedFreeEnergy, hc, epistemicValue_eq_entropy_sub_ambiguity_sparse,
      sparseEFE_prediction, sparseEFE_ambiguity, he]
    simp
  refine ⟨hc, hg, hg.trans_lt (neg_neg_of_pos (Real.log_pos (by norm_num))),
    (extendedExpectedFreeEnergy_eq_top_iff _ _).mpr ⟨1, ?_, ?_⟩⟩
  · rw [sparseEFE_prediction]
    norm_num [sparseGibbsPrior]
  · norm_num [sparseEFEModel, FiniteLaw.pointMass]

end NativeEFE

/-! ## Information budget for observation-contingent sensing

All observations share one static latent state. Feedback chooses a fresh
channel conditional on the actual history. The posterior changes at every
occupied branch, even though the latent state remains fixed.
-/

section AdaptiveBudget
omit [Fintype Action]

variable {n : ℕ}

/-- Read the joint in the reverse order using any reconstructed posterior.
The weighted entropies at unused observations vanish. -/
theorem information_eq_entropy_sub_posterior_mean
    (p : FiniteLaw State) (L : FiniteKernel State Observation)
    (b : Observation → FiniteLaw State)
    (hb : ∀ y x, L.predictive p y * b y x = p x * L x y) :
    mutualInformation (L.joint p) =
      entropy p - ∑ y, L.predictive p y * entropy (b y) :=
  information_eq_entropy_sub_sensed_mean p L b hb

/-- Conditional one-step information, using the belief at the current history. -/
noncomputable def adaptiveInformation (_ : List Observation) (p : FiniteLaw State)
    (L : FiniteKernel State Observation) : ℝ :=
  mutualInformation (L.joint p)

/-- Telescoping removes the intermediate posterior entropies exactly. -/
theorem history_information_telescope (K : Action → FiniteKernel State Observation)
    (f : List Observation → FiniteLaw State)
    (t : PolicyTree Action Observation n) (h : List Observation) (p : FiniteLaw State) :
    historySum K f adaptiveInformation n t h p =
      entropy p - ∑ w, (transcriptKernel K n t).predictive p w *
        entropy (leafBelief K f n t h p w) := by
  induction n generalizing h p with
  | zero =>
    simp only [historySum, leafBelief, ← Finset.sum_mul, FiniteLaw.sum_one, one_mul, sub_self]
  | succ n ih =>
    rw [historySum, adaptiveInformation,
      information_eq_entropy_sub_posterior_mean p (K t.1)
        (fun y => sensedBelief p (K t.1) y (f (y :: h)))
        (fun y => sensedBelief_reconstruction _ _ y _),
      transcript_expectation_step K (fun y => f (y :: h))]
    simp only [leafBelief, Fin.cons_zero, Fin.tail_cons, ih, mul_sub, Finset.sum_sub_distrib]
    ring

/-- The entire information gained along the history equals transcript information. -/
theorem history_information_eq_transcript (K : Action → FiniteKernel State Observation)
    (f : List Observation → FiniteLaw State)
    (t : PolicyTree Action Observation n) (h : List Observation) (p : FiniteLaw State) :
    historySum K f adaptiveInformation n t h p =
      mutualInformation ((transcriptKernel K n t).joint p) := by
  rw [history_information_telescope]
  exact (information_eq_entropy_sub_posterior_mean _ _ _
    (leafBelief_reconstruction K f t h p)).symm

/-- A static hidden state supplies at most its initial entropy, even under feedback. -/
theorem history_information_le_entropy (K : Action → FiniteKernel State Observation)
    (f : List Observation → FiniteLaw State)
    (t : PolicyTree Action Observation n) (h : List Observation) (p : FiniteLaw State) :
    historySum K f adaptiveInformation n t h p ≤ entropy p := by
  rw [history_information_telescope]
  exact sub_le_self _ (Finset.sum_nonneg fun w _ =>
    mul_nonneg (((transcriptKernel K n t).predictive p).nonneg w) (entropy_nonneg _))

/-- Exactly the occupied leaves must identify the hidden state for budget equality. -/
theorem history_information_eq_entropy_iff [DecidableEq State]
    (K : Action → FiniteKernel State Observation) (f : List Observation → FiniteLaw State)
    (t : PolicyTree Action Observation n) (h : List Observation) (p : FiniteLaw State) :
    historySum K f adaptiveInformation n t h p = entropy p ↔
      ∀ w, 0 < (transcriptKernel K n t).predictive p w →
        ∃ x, leafBelief K f n t h p w = FiniteLaw.pointMass x := by
  let b := leafBelief K f n t h p
  let R : FiniteKernel (Fin n → Observation) State :=
    ⟨fun w => (b w).mass, fun w => (b w).nonneg, fun w => (b w).sum_one⟩
  rw [history_information_telescope, sub_eq_self]
  exact conditionalEntropy_eq_zero_iff_pointMass _ R

/-- A single stage on the original model, with a fixed hidden state and
the observation law selected by this history's action. -/
noncomputable def sensingModel [DecidableEq State] (p : FiniteLaw State)
    (L : FiniteKernel State Observation) (c : FiniteLaw Observation) :
    GenerativeModel Unit State Observation where
  initialState := p
  transition _ := FiniteKernel.identity
  likelihood := L
  preferences := c
  policyPrior := FiniteLaw.pointMass ()

/-- Conditional expected free energy at a history. -/
noncomputable def adaptiveEFE [DecidableEq State]
    (c : List Observation → FiniteLaw Observation)
    (h : List Observation) (p : FiniteLaw State) (L : FiniteKernel State Observation) : ℝ :=
  expectedFreeEnergy (sensingModel p L (c h)) ()

/-- Demand relative preference support only at histories reached with positive mass. -/
def historyPreferenceSupport (K : Action → FiniteKernel State Observation)
    (f : List Observation → FiniteLaw State) (c : List Observation → FiniteLaw Observation) :
    (n : ℕ) → PolicyTree Action Observation n → List Observation → FiniteLaw State → Prop
  | 0, _, _, _ => True
  | n+1, t, h, p =>
    ∀ y, 0 < (K t.1).predictive p y →
      0 < c h y ∧ historyPreferenceSupport K f c n (t.2 y) (y :: h)
        (sensedBelief p (K t.1) y (f (y :: h)))

/-- Choosing a different posterior on null histories leaves the support
condition itself unchanged. -/
theorem historyPreferenceSupport_fallback_independent
    (K : Action → FiniteKernel State Observation) (f g : List Observation → FiniteLaw State)
    (c : List Observation → FiniteLaw Observation)
    (t : PolicyTree Action Observation n) (h : List Observation) (p : FiniteLaw State) :
    historyPreferenceSupport K f c n t h p ↔ historyPreferenceSupport K g c n t h p := by
  induction n generalizing h p with
  | zero => rfl
  | succ n ih =>
    rw [historyPreferenceSupport, historyPreferenceSupport]
    apply forall_congr'
    intro y
    apply forall_congr'
    intro hy
    simp only [sensedBelief, dite_eq_left hy, ih]

/-- One stage is the predictive cross-entropy less the conditional information gain. -/
theorem adaptiveEFE_eq [DecidableEq State]
    (c : List Observation → FiniteLaw Observation)
    (h : List Observation) (p : FiniteLaw State) (L : FiniteKernel State Observation) :
    adaptiveEFE c h p L =
      crossEntropy (L.predictive p) (c h) - adaptiveInformation h p L := by
  simp only [adaptiveEFE, expectedFreeEnergy, pragmaticCost, epistemicValue, predictedJoint,
    predictedOutcome, predictedState, sensingModel, FiniteKernel.predictive_identity,
    adaptiveInformation]

/-- The sparse one-step inequality can be integrated without imposing
preferences on unreachable descendants. -/
theorem history_efe_nonneg [DecidableEq State] (K : Action → FiniteKernel State Observation)
    (f : List Observation → FiniteLaw State) (c : List Observation → FiniteLaw Observation)
    (t : PolicyTree Action Observation n) (h : List Observation) (p : FiniteLaw State)
    (hs : historyPreferenceSupport K f c n t h p) :
    0 ≤ historySum K f (adaptiveEFE c) n t h p := by
  induction n generalizing h p with
  | zero => exact le_rfl
  | succ n ih =>
    rw [historyPreferenceSupport] at hs
    rw [historySum]
    apply add_nonneg
    · apply expectedFreeEnergy_nonneg_of_relativeSupport
      simp only [predictedOutcome, predictedState, sensingModel, FiniteKernel.predictive_identity]
      exact fun y hy => (hs y hy).1
    · apply Finset.sum_nonneg
      intro y _
      rcases (((K t.1).predictive p).nonneg y).eq_or_lt with hy | hy
      · rw [← hy, zero_mul]
      · exact mul_nonneg hy.le (ih _ _ _ (hs y hy).2)

/-- Summing posterior-updated EFE along a policy tree debits the information
of the whole transcript once. Null histories never need logarithmic support. -/
theorem history_efe_budget [DecidableEq State] (K : Action → FiniteKernel State Observation)
    (f : List Observation → FiniteLaw State) (c : List Observation → FiniteLaw Observation)
    (t : PolicyTree Action Observation n) (h : List Observation) (p : FiniteLaw State)
    (hs : historyPreferenceSupport K f c n t h p) :
    0 ≤ historySum K f (adaptiveEFE c) n t h p ∧
      historySum K f (adaptiveEFE c) n t h p =
        (∑ w, (transcriptKernel K n t).predictive p w * transcriptSurprisal c n h w) -
          mutualInformation ((transcriptKernel K n t).joint p) := by
  refine ⟨history_efe_nonneg K f c t h p hs, ?_⟩
  rw [show adaptiveEFE c = (fun h (p : FiniteLaw State) L =>
        crossEntropy (L.predictive p) (c h) - adaptiveInformation h p L)
      from funext fun s => funext fun q => funext fun L => adaptiveEFE_eq c s q L,
    historySum_sub K f (fun s q L => crossEntropy (L.predictive q) (c s)) adaptiveInformation,
    history_information_eq_transcript, transcript_expected_surprisal K f]

/-- The information of a deterministic observation is the entropy of its
current predictive law. This also applies to a repeat of a known reading. -/
theorem adaptiveInformation_deterministic [DecidableEq Observation]
    (h : List Observation) (p : FiniteLaw State) (r : State → Observation) :
    adaptiveInformation h p (FiniteKernel.deterministic r) =
      entropy ((FiniteKernel.deterministic r).predictive p) := by
  let L := FiniteKernel.deterministic r
  have hz : conditionalEntropy p L = 0 :=
    (conditionalEntropy_eq_zero_iff_pointMass _ _).mpr fun x _ => ⟨r x, rfl⟩
  have hfirst : (L.joint p).fstMarginal = p :=
    FiniteLaw.ext_mass (funext (FiniteKernel.joint_fstMarginal_mass _ _))
  rw [adaptiveInformation, mutualInformation_eq_entropy_marginals_without_support, hfirst,
    entropy_joint_eq_add_conditional, hz, add_zero]
  exact add_sub_cancel_left _ _

/-! ### Exact histories -/

/-- Read the same bit twice. The second observation is predictable after either first bit. -/
def repeatBitTree : PolicyTree Unit Bool 2 :=
  ((), fun _ => ((), fun _ => PUnit.unit))

theorem repeatBit_first_information :
    adaptiveInformation [] fairBoolLaw FiniteKernel.identity = Real.log 2 := by
  rw [FiniteKernel.identity, adaptiveInformation_deterministic]
  change entropy (FiniteKernel.identity.predictive fairBoolLaw) = _
  rw [FiniteKernel.predictive_identity]
  norm_num [entropy, fairBoolLaw, Fintype.sum_bool, Real.negMulLog_eq_neg,
    show Real.log (1 / 2) = -Real.log 2 by rw [one_div, Real.log_inv]]
  ring

theorem repeatBit_second_information (y : Bool) :
    adaptiveInformation [y] (sensedBelief fairBoolLaw FiniteKernel.identity y fairBoolLaw)
      FiniteKernel.identity = 0 := by
  have h : sensedBelief fairBoolLaw FiniteKernel.identity y fairBoolLaw =
      FiniteLaw.pointMass y := by
    apply FiniteLaw.ext_mass
    funext x
    have hu := sensedBelief_reconstruction fairBoolLaw FiniteKernel.identity y fairBoolLaw x
    rw [FiniteKernel.predictive_identity] at hu
    cases y <;> cases x <;> norm_num [fairBoolLaw, FiniteKernel.identity,
      FiniteKernel.deterministic, FiniteLaw.pointMass] at hu ⊢ <;> linarith
  rw [h, FiniteKernel.identity, adaptiveInformation_deterministic]
  change entropy (FiniteKernel.identity.predictive (FiniteLaw.pointMass y)) = _
  rw [FiniteKernel.predictive_identity]
  exact (entropy_eq_zero_iff_pointMass _).mpr ⟨y, rfl⟩

/-- Marginal information double-counts one bit. Bayes-updated EFE charges
the second reading its full preference cost, unlike the static open-loop sum. -/
theorem repeatBit_information_and_efe :
    let K : Unit → FiniteKernel Bool Bool := fun _ => FiniteKernel.identity
    let fair : List Bool → FiniteLaw Bool := fun _ => fairBoolLaw
    let m := sensingModel fairBoolLaw FiniteKernel.identity fairBoolLaw
    historySum K fair adaptiveInformation 2 repeatBitTree [] fairBoolLaw = Real.log 2 ∧
    adaptiveInformation [] fairBoolLaw (K ()) + adaptiveInformation [] fairBoolLaw (K ()) =
      2 * Real.log 2 ∧
    historySum K fair (adaptiveEFE fair) 2 repeatBitTree [] fairBoolLaw = Real.log 2 ∧
    cumulativeExpectedFreeEnergy m [(), ()] = 0 := by
  dsimp only
  have hc (p : FiniteLaw Bool) : crossEntropy p fairBoolLaw = Real.log 2 := by
    simp only [crossEntropy, fairBoolLaw, neg_mul, Finset.sum_neg_distrib,
      ← Finset.sum_mul, p.sum_one, one_mul]
    rw [one_div, Real.log_inv, neg_neg]
  have hg : expectedFreeEnergy (sensingModel fairBoolLaw FiniteKernel.identity fairBoolLaw) () = 0 := by
    change adaptiveEFE (fun _ => fairBoolLaw) [] fairBoolLaw FiniteKernel.identity = 0
    rw [adaptiveEFE_eq, hc, repeatBit_first_information, sub_self]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [historySum, repeatBit_first_information, repeatBit_second_information]
  · rw [repeatBit_first_information, two_mul]
  · simp only [historySum, adaptiveEFE_eq, hc, repeatBit_first_information,
      repeatBit_second_information, mul_zero, Finset.sum_const_zero, add_zero, sub_zero,
      sub_self, zero_add, ← Finset.sum_mul, FiniteLaw.sum_one, one_mul]
  · rw [staticState_cumulativeEFE_decomposition _ _ (fun _ => rfl)]
    simp [hg]

/-- False chooses the first coordinate and true chooses the second. -/
def bitPairSensor (a : Bool) : FiniteKernel (Bool × Bool) Bool :=
  FiniteKernel.deterministic (if a then Prod.snd else Prod.fst)

/-- Observe the first bit. Exactly the true branch then switches coordinates. -/
def switchBitTree : PolicyTree Bool Bool 2 :=
  (false, fun y => (y, fun _ => PUnit.unit))

/-- Independent fair bits give a second bit of information on half the histories. -/
theorem switchBit_information :
    let prior := fairBoolLaw.product fairBoolLaw
    historySum bitPairSensor (fun _ => prior) adaptiveInformation 2 switchBitTree [] prior =
      3 * Real.log 2 / 2 := by
  dsimp only
  simp only [historySum, switchBitTree, bitPairSensor, adaptiveInformation_deterministic,
    Fintype.sum_bool, mul_zero, add_zero]
  norm_num [sensedBelief, FiniteKernel.posterior, FiniteKernel.predictive_mass,
    FiniteKernel.deterministic, FiniteLaw.product, fairBoolLaw, Fintype.sum_prod_type,
    Fintype.sum_bool, entropy, Real.negMulLog_eq_neg,
    show Real.log (1 / 2) = -Real.log 2 by rw [one_div, Real.log_inv]]
  ring

end AdaptiveBudget

/-! ## Policy selection with hard outcome preferences

A zero preference excludes every policy predicting that outcome with positive mass.
The KL term retains the original prior. Masking its weights changes the normalizer
and can make normalization impossible. -/

section HardPreferences

open MeasureTheory Filter Topology
open scoped Classical ENNReal MeasureTheory

/-- An allowed policy predicts only outcomes with positive preference. -/
def policyAllowed (M : GenerativeModel Policy State Outcome) (a : Policy) : Prop :=
  ∀ y, 0 < predictedOutcome M a y → 0 < M.preferences y

/-- At least one policy survives both the prior and the outcome constraints. -/
def policyFeasible (M : GenerativeModel Policy State Outcome) : Prop :=
  ∃ a, 0 < M.policyPrior a ∧ policyAllowed M a

/-- A law may charge only allowed policies of positive prior mass. -/
def supportedPolicyLaw (M : GenerativeModel Policy State Outcome) (Q : FiniteLaw Policy) : Prop :=
  ∀ a, Q a ≠ 0 → 0 < M.policyPrior a ∧ policyAllowed M a

/-- Mask the finite Gibbs weights before summing them. -/
noncomputable def hardPolicyWeight (M : GenerativeModel Policy State Outcome)
    (γ : ℝ) (a : Policy) : ℝ :=
  if policyAllowed M a then policyWeight γ M a else 0

/-- The sum uses the original prior, including the loss of mass from excluding policies. -/
noncomputable def hardPolicyPartition (M : GenerativeModel Policy State Outcome) (γ : ℝ) : ℝ :=
  ∑ a, hardPolicyWeight M γ a

theorem hardPolicyWeight_nonneg (M : GenerativeModel Policy State Outcome) (γ : ℝ) (a : Policy) :
    0 ≤ hardPolicyWeight M γ a := by
  unfold hardPolicyWeight
  split
  · exact mul_nonneg (M.policyPrior.nonneg a) (Real.exp_pos _).le
  · exact le_rfl

theorem hardPolicyWeight_pos_iff (M : GenerativeModel Policy State Outcome) (γ : ℝ) (a : Policy) :
    0 < hardPolicyWeight M γ a ↔ 0 < M.policyPrior a ∧ policyAllowed M a := by
  by_cases ha : policyAllowed M a
  · simp [hardPolicyWeight, ha, policyWeight, mul_pos_iff_of_pos_right (Real.exp_pos _)]
  · simp [hardPolicyWeight, ha]

theorem hardPolicyPartition_pos_iff (M : GenerativeModel Policy State Outcome) (γ : ℝ) :
    0 < hardPolicyPartition M γ ↔ policyFeasible M := by
  rw [hardPolicyPartition, Finset.sum_pos_iff_of_nonneg (fun a _ => hardPolicyWeight_nonneg M γ a)]
  simp [policyFeasible, hardPolicyWeight_pos_iff]

/-- Feasibility prevents constructing a normalized law on an empty support. -/
noncomputable def hardPolicyPosterior (M : GenerativeModel Policy State Outcome)
    (γ : ℝ) (h : policyFeasible M) : FiniteLaw Policy where
  mass a := hardPolicyWeight M γ a / hardPolicyPartition M γ
  nonneg a := div_nonneg (hardPolicyWeight_nonneg M γ a) ((hardPolicyPartition_pos_iff M γ).mpr h).le
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self ((hardPolicyPartition_pos_iff M γ).mpr h).ne'

theorem hardPolicyPosterior_pos_iff (M : GenerativeModel Policy State Outcome)
    (γ : ℝ) (h : policyFeasible M) (a : Policy) :
    0 < hardPolicyPosterior M γ h a ↔ 0 < M.policyPrior a ∧ policyAllowed M a := by
  change 0 < hardPolicyWeight M γ a / hardPolicyPartition M γ ↔ _
  rw [div_pos_iff_of_pos_right ((hardPolicyPartition_pos_iff M γ).mpr h),
    hardPolicyWeight_pos_iff]

theorem hardPolicyPosterior_supported (M : GenerativeModel Policy State Outcome)
    (γ : ℝ) (h : policyFeasible M) :
    supportedPolicyLaw M (hardPolicyPosterior M γ h) :=
  fun a ha => (hardPolicyPosterior_pos_iff M γ h a).mp
    (lt_of_le_of_ne ((hardPolicyPosterior M γ h).nonneg a) ha.symm)

/-- Conditioning the policy prior on predictive support uses the zero-precision
partition, the total prior mass of the allowed policies. -/
theorem hardPolicyPartition_zero (M : GenerativeModel Policy State Outcome) :
    hardPolicyPartition M 0 = ∑ a, if policyAllowed M a then M.policyPrior a else 0 := by
  simp [hardPolicyPartition, hardPolicyWeight, policyWeight]

/-- The zero-precision posterior is the normalized masked prior. Tilting that
law gives the same optimizer, but the original partition must retain its mass. -/
theorem hardPolicyPosterior_masked_prior (M : GenerativeModel Policy State Outcome)
    (γ : ℝ) (h : policyFeasible M) :
    let prior := hardPolicyPosterior M 0 h
    hardPolicyPartition M γ = hardPolicyPartition M 0 *
        efeControlPartition prior γ (expectedFreeEnergy M) ∧
      hardPolicyPosterior M γ h = controlPosterior prior γ (expectedFreeEnergy M) := by
  let prior := hardPolicyPosterior M 0 h
  have hz := ((hardPolicyPartition_pos_iff M 0).mpr h).ne'
  have hw (a : Policy) :
      boltzmannWeight prior (fun b => γ * expectedFreeEnergy M b) a =
        hardPolicyWeight M γ a / hardPolicyPartition M 0 := by
    change (hardPolicyWeight M 0 a / hardPolicyPartition M 0) * _ = _
    by_cases ha : policyAllowed M a <;>
      simp [hardPolicyWeight, ha, policyWeight, neg_mul, div_mul_eq_mul_div]
  have he : efeControlPartition prior γ (expectedFreeEnergy M) =
      hardPolicyPartition M γ / hardPolicyPartition M 0 := by
    simp only [efeControlPartition, boltzmannPartition, hw, ← Finset.sum_div, hardPolicyPartition]
  refine ⟨?_, FiniteLaw.ext_mass (funext fun a => ?_)⟩
  · rw [he, mul_div_cancel₀ _ hz]
  · change hardPolicyWeight M γ a / hardPolicyPartition M γ =
      boltzmannWeight prior (fun b => γ * expectedFreeEnergy M b) a /
        efeControlPartition prior γ (expectedFreeEnergy M)
    rw [hw, he, div_div_div_cancel_right₀ hz]

theorem policyAllowed_iff_ne_top [MeasurableSpace Outcome] [DiscreteMeasurableSpace Outcome]
    (M : GenerativeModel Policy State Outcome) (a : Policy) :
    policyAllowed M a ↔ extendedExpectedFreeEnergy M a ≠ ∞ := by
  constructor
  · intro ha
    rw [extendedExpectedFreeEnergy_eq_of_relativeSupport M a ha]
    exact ENNReal.ofReal_ne_top
  · intro hn y hy
    exact lt_of_le_of_ne (M.preferences.nonneg y) fun he =>
      hn ((extendedExpectedFreeEnergy_eq_top_iff M a).mpr ⟨y, hy, he.symm⟩)
private theorem nativeKL_forbidden [MeasurableSpace Policy] [DiscreteMeasurableSpace Policy]
    (Q P : FiniteLaw Policy) (a : Policy) (ha : Q a ≠ 0) (hp : ¬ 0 < P a) :
    InformationTheory.klDiv (finiteWeightMeasure Q) (finiteWeightMeasure P) = ∞ := by
  apply InformationTheory.klDiv_of_not_ac
  intro hac
  have hz : finiteWeightMeasure P {a} = 0 := by
    rw [finiteWeightMeasure_singleton, ENNReal.ofReal_eq_zero]
    exact not_lt.mp hp
  have h := hac hz
  rw [finiteWeightMeasure_singleton] at h
  exact (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (Q.nonneg a) ha.symm)).ne' h

/-- Assign finite cost t to each policy excluded by a preference zero. -/
noncomputable def penalizedEFE (M : GenerativeModel Policy State Outcome)
    (t : ℝ) (a : Policy) : ℝ :=
  if policyAllowed M a then expectedFreeEnergy M a else t

private theorem tendsto_penalizedWeight (M : GenerativeModel Policy State Outcome)
    (γ : ℝ) (hγ : 0 < γ) (a : Policy) :
    Tendsto (fun t => boltzmannWeight M.policyPrior (fun b => γ * penalizedEFE M t b) a)
      atTop (𝓝 (hardPolicyWeight M γ a)) := by
  by_cases ha : policyAllowed M a
  · simp only [boltzmannWeight, hardPolicyWeight, penalizedEFE, ha, ite_true, policyWeight, neg_mul]
    exact tendsto_const_nhds
  · have ht : Tendsto (fun t : ℝ => γ * t) atTop atTop := tendsto_id.const_mul_atTop hγ
    simpa [boltzmannWeight, hardPolicyWeight, penalizedEFE, ha, Function.comp_def] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul (M.policyPrior a)

/-- The penalized normalizer tends to the surviving partition, possibly zero. -/
theorem tendsto_penalizedPartition (M : GenerativeModel Policy State Outcome)
    (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t => efeControlPartition M.policyPrior γ (penalizedEFE M t))
      atTop (𝓝 (hardPolicyPartition M γ)) := by
  unfold efeControlPartition boltzmannPartition hardPolicyPartition
  exact tendsto_finsetSum Finset.univ (fun a _ => tendsto_penalizedWeight M γ hγ a)

/-- At fixed positive precision, sending the forbidden cost to infinity yields
the constrained policy law coordinatewise, provided the constraint is feasible. -/
theorem tendsto_hardPolicyPosterior (M : GenerativeModel Policy State Outcome)
    (γ : ℝ) (hγ : 0 < γ) (h : policyFeasible M) (a : Policy) :
    Tendsto (fun t => controlPosterior M.policyPrior γ (penalizedEFE M t) a)
      atTop (𝓝 (hardPolicyPosterior M γ h a)) :=
  (tendsto_penalizedWeight M γ hγ a).div (tendsto_penalizedPartition M γ hγ)
    ((hardPolicyPartition_pos_iff M γ).mpr h).ne'

/-- At positive precision, expected extended EFE plus inverse precision times native KL to the original prior.
A zero candidate mass makes even an infinite cost contribute zero. -/
noncomputable def extendedControlObjective [MeasurableSpace Policy] [MeasurableSpace Outcome]
    (M : GenerativeModel Policy State Outcome) (γ : ℝ) (Q : FiniteLaw Policy) : ℝ≥0∞ :=
  (∑ a, ENNReal.ofReal (Q a) * extendedExpectedFreeEnergy M a) +
    ENNReal.ofReal γ⁻¹ * InformationTheory.klDiv (finiteWeightMeasure Q)
      (finiteWeightMeasure M.policyPrior)

private theorem weightedCost_nonneg (M : GenerativeModel Policy State Outcome)
    (Q : FiniteLaw Policy) (hQ : supportedPolicyLaw M Q) (a : Policy) :
    0 ≤ Q a * expectedFreeEnergy M a := by
  by_cases ha : Q a = 0
  · simp [ha]
  · exact mul_nonneg (Q.nonneg a)
      (expectedFreeEnergy_nonneg_of_relativeSupport M a (hQ a ha).2)

private theorem supportedObjective_nonneg (M : GenerativeModel Policy State Outcome)
    (γ : ℝ) (hγ : 0 < γ) (Q : FiniteLaw Policy) (hQ : supportedPolicyLaw M Q) :
    0 ≤ efeControlObjective M.policyPrior γ (expectedFreeEnergy M) Q :=
  add_nonneg (Finset.sum_nonneg (fun a _ => weightedCost_nonneg M Q hQ a))
    (mul_nonneg (inv_nonneg.mpr hγ.le) (finiteKL_nonneg _ _))

/-- The real objective with the unconditioned prior has an exact logarithmic
normalizer correction. The KL term uses the masked posterior. -/
theorem hardPolicyObjective_eq (M : GenerativeModel Policy State Outcome)
    (γ : ℝ) (hγ : 0 < γ) (h : policyFeasible M)
    (Q : FiniteLaw Policy) (hQ : supportedPolicyLaw M Q) :
    efeControlObjective M.policyPrior γ (expectedFreeEnergy M) Q =
      -(γ⁻¹ * Real.log (hardPolicyPartition M γ)) +
        γ⁻¹ * finiteKL Q (hardPolicyPosterior M γ h) := by
  have hz := (hardPolicyPartition_pos_iff M γ).mpr h
  have hs (a : Policy) (ha : Q a ≠ 0) : 0 < hardPolicyPosterior M γ h a :=
    (hardPolicyPosterior_pos_iff M γ h a).mpr (hQ a ha)
  have hcross : crossEntropy Q (hardPolicyPosterior M γ h) =
      crossEntropy Q M.policyPrior + γ * expectation Q (expectedFreeEnergy M) +
        Real.log (hardPolicyPartition M γ) := by
    have hterm (a : Policy) :
        -Q a * Real.log (hardPolicyPosterior M γ h a) =
          -Q a * Real.log (M.policyPrior a) +
            γ * (Q a * expectedFreeEnergy M a) + Q a * Real.log (hardPolicyPartition M γ) := by
      by_cases ha : Q a = 0
      · simp [ha]
      obtain ⟨hp, hok⟩ := hQ a ha
      change -Q a * Real.log (hardPolicyWeight M γ a / hardPolicyPartition M γ) = _
      rw [hardPolicyWeight, ite_eq_left hok, policyWeight,
        Real.log_div (mul_pos hp (Real.exp_pos _)).ne' hz.ne',
        Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    unfold crossEntropy expectation
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Q.sum_one, one_mul]
  rw [efeControlObjective,
    finiteKL_eq_crossEntropy_sub_entropy_of_relativeSupport Q M.policyPrior
      (fun a ha => (hQ a ha).1),
    finiteKL_eq_crossEntropy_sub_entropy_of_relativeSupport Q _ hs, hcross]
  field_simp
  ring

theorem hardPolicyObjective_value (M : GenerativeModel Policy State Outcome)
    (γ : ℝ) (hγ : 0 < γ) (h : policyFeasible M) :
    efeControlObjective M.policyPrior γ (expectedFreeEnergy M) (hardPolicyPosterior M γ h) =
      -(γ⁻¹ * Real.log (hardPolicyPartition M γ)) := by
  rw [hardPolicyObjective_eq M γ hγ h _ (hardPolicyPosterior_supported M γ h),
    finiteKL_self, mul_zero, add_zero]

/-- On a supported policy law the finite objective embeds without clipping. -/
theorem extendedControlObjective_eq_of_supported
    [MeasurableSpace Policy] [DiscreteMeasurableSpace Policy]
    [MeasurableSpace Outcome] [DiscreteMeasurableSpace Outcome]
    (M : GenerativeModel Policy State Outcome) (γ : ℝ) (hγ : 0 < γ)
    (Q : FiniteLaw Policy) (hQ : supportedPolicyLaw M Q) :
    extendedControlObjective M γ Q =
      ENNReal.ofReal (efeControlObjective M.policyPrior γ (expectedFreeEnergy M) Q) := by
  have hE : 0 ≤ expectation Q (expectedFreeEnergy M) :=
    Finset.sum_nonneg (fun a _ => weightedCost_nonneg M Q hQ a)
  rw [extendedControlObjective, efeControlObjective,
    ENNReal.ofReal_add hE (mul_nonneg (inv_nonneg.mpr hγ.le) (finiteKL_nonneg _ _)),
    ENNReal.ofReal_mul (inv_nonneg.mpr hγ.le),
    klDiv_finiteWeightMeasure _ _ Q.nonneg M.policyPrior.nonneg (fun a ha => (hQ a ha).1)]
  congr 1
  rw [expectation, ENNReal.ofReal_sum_of_nonneg (fun a _ => weightedCost_nonneg M Q hQ a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : Q a = 0
  · simp [ha]
  · rw [extendedExpectedFreeEnergy_eq_of_relativeSupport M a (hQ a ha).2,
      ENNReal.ofReal_mul (Q.nonneg a)]

/-- Finite cost requires both prior support and coverage of all predicted outcomes. -/
theorem extendedControlObjective_ne_top_iff
    [MeasurableSpace Policy] [DiscreteMeasurableSpace Policy]
    [MeasurableSpace Outcome] [DiscreteMeasurableSpace Outcome]
    (M : GenerativeModel Policy State Outcome) (γ : ℝ) (hγ : 0 < γ) (Q : FiniteLaw Policy) :
    extendedControlObjective M γ Q ≠ ∞ ↔ supportedPolicyLaw M Q := by
  constructor
  · intro hn a ha
    constructor
    · by_contra hp
      apply hn
      rw [extendedControlObjective, nativeKL_forbidden Q M.policyPrior a ha hp,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr hγ)).ne', add_top]
    · intro y hy
      by_contra hbad
      have hinf := (extendedExpectedFreeEnergy_eq_top_iff M a).mpr
        ⟨y, hy, le_antisymm (not_lt.mp hbad) (M.preferences.nonneg y)⟩
      apply hn
      rw [extendedControlObjective, ENNReal.add_eq_top]
      exact Or.inl (ENNReal.sum_eq_top.mpr ⟨a, Finset.mem_univ a,
        ENNReal.mul_eq_top.mpr (Or.inl
          ⟨(ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (Q.nonneg a) ha.symm)).ne', hinf⟩)⟩)
  · intro hQ
    rw [extendedControlObjective_eq_of_supported M γ hγ Q hQ]
    exact ENNReal.ofReal_ne_top

/-- A finite candidate exists exactly when an allowed policy has positive prior. -/
theorem policyFeasible_iff_finite
    [MeasurableSpace Policy] [DiscreteMeasurableSpace Policy]
    [MeasurableSpace Outcome] [DiscreteMeasurableSpace Outcome]
    (M : GenerativeModel Policy State Outcome) (γ : ℝ) (hγ : 0 < γ) :
    policyFeasible M ↔ ∃ Q : FiniteLaw Policy, extendedControlObjective M γ Q ≠ ∞ := by
  constructor
  · intro h
    exact ⟨_, (extendedControlObjective_ne_top_iff M γ hγ _).mpr
      (hardPolicyPosterior_supported M γ h)⟩
  · rintro ⟨Q, hQ⟩
    obtain ⟨a, _, ha⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun a _ => Q.nonneg a)).mp (show 0 < ∑ a, Q a by rw [Q.sum_one]; exact one_pos)
    exact ⟨a, (extendedControlObjective_ne_top_iff M γ hγ Q).mp hQ a ha.ne'⟩

theorem hardPolicy_infeasible
    [MeasurableSpace Policy] [DiscreteMeasurableSpace Policy]
    [MeasurableSpace Outcome] [DiscreteMeasurableSpace Outcome]
    (M : GenerativeModel Policy State Outcome) (γ : ℝ) (hγ : 0 < γ) (h : ¬ policyFeasible M) :
    hardPolicyPartition M γ = 0 ∧ ∀ Q, extendedControlObjective M γ Q = ∞ := by
  refine ⟨le_antisymm (not_lt.mp (mt (hardPolicyPartition_pos_iff M γ).mp h))
    (Finset.sum_nonneg (fun a _ => hardPolicyWeight_nonneg M γ a)), ?_⟩
  intro Q
  by_contra hQ
  exact h ((policyFeasible_iff_finite M γ hγ).mpr ⟨Q, hQ⟩)

/-- The additive Gibbs identity also holds when the candidate has infinite cost.
Its second term detects both failures of absolute continuity. -/
theorem extendedControlObjective_gap
    [MeasurableSpace Policy] [DiscreteMeasurableSpace Policy]
    [MeasurableSpace Outcome] [DiscreteMeasurableSpace Outcome]
    (M : GenerativeModel Policy State Outcome) (γ : ℝ) (hγ : 0 < γ)
    (h : policyFeasible M) (Q : FiniteLaw Policy) :
    extendedControlObjective M γ Q =
      ENNReal.ofReal (-(γ⁻¹ * Real.log (hardPolicyPartition M γ))) +
        ENNReal.ofReal γ⁻¹ * InformationTheory.klDiv (finiteWeightMeasure Q)
          (finiteWeightMeasure (hardPolicyPosterior M γ h)) := by
  by_cases hQ : supportedPolicyLaw M Q
  · have hn := supportedObjective_nonneg M γ hγ _ (hardPolicyPosterior_supported M γ h)
    rw [hardPolicyObjective_value M γ hγ h] at hn
    rw [extendedControlObjective_eq_of_supported M γ hγ Q hQ,
      hardPolicyObjective_eq M γ hγ h Q hQ,
      ENNReal.ofReal_add hn (mul_nonneg (inv_nonneg.mpr hγ.le) (finiteKL_nonneg _ _)),
      ENNReal.ofReal_mul (inv_nonneg.mpr hγ.le),
      klDiv_finiteWeightMeasure _ _ Q.nonneg (hardPolicyPosterior M γ h).nonneg
        (fun a ha => (hardPolicyPosterior_pos_iff M γ h a).mpr (hQ a ha))]
    rfl
  · have ht : extendedControlObjective M γ Q = ∞ :=
      not_ne_iff.mp (mt (extendedControlObjective_ne_top_iff M γ hγ Q).mp hQ)
    have hbad : ∃ a, Q a ≠ 0 ∧ ¬ 0 < hardPolicyPosterior M γ h a := by
      by_contra! hall
      exact hQ fun a ha => (hardPolicyPosterior_pos_iff M γ h a).mp (hall a ha)
    obtain ⟨a, ha, hp⟩ := hbad
    rw [ht, nativeKL_forbidden Q _ a ha hp,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr hγ)).ne', add_top]

/-- Every policy law competes. The optimizer is finite and unique even in the
presence of prior zeros, forbidden predictions and unused outcomes. -/
theorem hardPolicyPosterior_minimizes
    [MeasurableSpace Policy] [DiscreteMeasurableSpace Policy]
    [MeasurableSpace Outcome] [DiscreteMeasurableSpace Outcome]
    (M : GenerativeModel Policy State Outcome) (γ : ℝ) (hγ : 0 < γ)
    (h : policyFeasible M) :
    let P := hardPolicyPosterior M γ h
    extendedControlObjective M γ P =
      ENNReal.ofReal (-(γ⁻¹ * Real.log (hardPolicyPartition M γ))) ∧
    ∀ Q, extendedControlObjective M γ P ≤ extendedControlObjective M γ Q ∧
      (extendedControlObjective M γ Q = extendedControlObjective M γ P ↔ Q = P) := by
  let P := hardPolicyPosterior M γ h
  have hP := hardPolicyPosterior_supported M γ h
  have hv : extendedControlObjective M γ P =
      ENNReal.ofReal (-(γ⁻¹ * Real.log (hardPolicyPartition M γ))) := by
    rw [extendedControlObjective_eq_of_supported M γ hγ _ hP, hardPolicyObjective_value M γ hγ h]
  refine ⟨hv, fun Q => ⟨?_, ?_⟩⟩
  · rw [hv, extendedControlObjective_gap M γ hγ h Q]
    exact le_self_add
  · refine ⟨fun he => ?_, fun he => congrArg (extendedControlObjective M γ) he⟩
    have hQ := (extendedControlObjective_ne_top_iff M γ hγ Q).mp
      (he ▸ (extendedControlObjective_ne_top_iff M γ hγ P).mpr hP)
    rw [extendedControlObjective_eq_of_supported M γ hγ _ hQ,
      extendedControlObjective_eq_of_supported M γ hγ _ hP] at he
    have he' := congrArg ENNReal.toReal he
    rw [ENNReal.toReal_ofReal (supportedObjective_nonneg M γ hγ Q hQ),
      ENNReal.toReal_ofReal (supportedObjective_nonneg M γ hγ P hP),
      hardPolicyObjective_eq M γ hγ h Q hQ, hardPolicyObjective_value M γ hγ h] at he'
    exact (finiteKL_eq_zero_iff _ _).mp
      ((mul_eq_zero.mp (add_left_cancel (he'.trans (add_zero _).symm))).resolve_left
        (inv_ne_zero hγ.ne'))

/-- Under full support no mass is removed. The two posterior laws agree. -/
theorem hardPolicyPosterior_eq_of_fullSupport (M : GenerativeModel Policy State Outcome)
    (γ : ℝ) (hs : FullSupport M) :
    ∃ h : policyFeasible M, hardPolicyPosterior M γ h = policyPosterior γ M hs := by
  have hw (a : Policy) : hardPolicyWeight M γ a = policyWeight γ M a :=
    ite_eq_left (show policyAllowed M a from fun y _ => hs.preference_pos y)
  have hz : hardPolicyPartition M γ = policyPartition γ M := by
    simp only [hardPolicyPartition, policyPartition, hw]
  have h := (hardPolicyPartition_pos_iff M γ).mp (hz.symm ▸ policyPartition_pos γ M)
  refine ⟨h, FiniteLaw.ext_mass (funext fun a => ?_)⟩
  change hardPolicyWeight M γ a / hardPolicyPartition M γ =
    policyWeight γ M a / policyPartition γ M
  rw [hw, hz]

/-- When no policy survives, a common finite penalty returns the prior for every
penalty size. The limiting partition is zero and no finite objective is attained. -/
theorem penalizedPolicy_of_infeasible (M : GenerativeModel Policy State Outcome)
    (h : ¬ policyFeasible M) (γ t : ℝ) :
    controlPosterior M.policyPrior γ (penalizedEFE M t) = M.policyPrior := by
  have hw (a : Policy) : boltzmannWeight M.policyPrior (fun b => γ * penalizedEFE M t b) a =
      M.policyPrior a * Real.exp (-(γ * t)) := by
    by_cases hp : M.policyPrior a = 0
    · simp [boltzmannWeight, hp]
    · have hf : ¬ policyAllowed M a := fun ha =>
        h ⟨a, lt_of_le_of_ne (M.policyPrior.nonneg a) (Ne.symm hp), ha⟩
      simp [boltzmannWeight, penalizedEFE, hf]
  apply FiniteLaw.ext_mass
  funext a
  simp only [controlPosterior, boltzmannPosterior, boltzmannPartition, hw, ← Finset.sum_mul,
    M.policyPrior.sum_one, one_mul, mul_div_cancel_right₀ _ (Real.exp_pos _).ne']

/-! ### A revealing policy can predict a forbidden outcome -/

/-- False resets the state to false, true preserves a fair bit. Observation
is exact and only the false outcome has positive preference. -/
noncomputable def resetOrReveal (prior : FiniteLaw Bool) : GenerativeModel Bool Bool Bool where
  initialState := fairBoolLaw
  transition a := if a then FiniteKernel.identity else FiniteKernel.deterministic (fun _ => false)
  likelihood := FiniteKernel.identity
  preferences := FiniteLaw.pointMass false
  policyPrior := prior

theorem resetOrReveal_allowed (prior : FiniteLaw Bool) (a : Bool) :
    policyAllowed (resetOrReveal prior) a ↔ a = false := by
  cases a
  · refine ⟨fun _ => rfl, fun _ => ?_⟩
    intro y
    cases y <;> norm_num [predictedOutcome, predictedState, resetOrReveal,
      FiniteKernel.predictive_identity, FiniteKernel.predictive_mass, Fintype.sum_bool,
      FiniteKernel.deterministic, FiniteLaw.pointMass]
  · simp only [Bool.true_eq_false, iff_false]
    intro ha
    have ht := ha true (by
      norm_num [predictedOutcome, predictedState, resetOrReveal,
        FiniteKernel.predictive_identity, fairBoolLaw])
    norm_num [resetOrReveal, FiniteLaw.pointMass] at ht

theorem resetOrReveal_scores (prior : FiniteLaw Bool) :
    expectedFreeEnergy (resetOrReveal prior) false = 0 ∧
      expectedFreeEnergy (resetOrReveal prior) true = -Real.log 2 ∧
      extendedExpectedFreeEnergy (resetOrReveal prior) true = ∞ := by
  have ha (a : Bool) : ambiguity (resetOrReveal prior) a = 0 := by
    apply (conditionalEntropy_eq_zero_iff_pointMass _ _).mpr
    intro x _
    exact ⟨x, rfl⟩
  refine ⟨?_, ?_, (extendedExpectedFreeEnergy_eq_top_iff _ _).mpr ⟨true, ?_, rfl⟩⟩
  · rw [expectedFreeEnergy_eq_risk_add_ambiguity_of_relativeSupport _ _
        ((resetOrReveal_allowed prior false).mpr rfl), ha, add_zero, risk, finiteKL_eq_zero_iff]
    apply FiniteLaw.ext_mass
    funext y
    cases y <;> norm_num [predictedOutcome, predictedState, resetOrReveal,
      FiniteKernel.predictive_identity, FiniteKernel.predictive_mass, FiniteKernel.deterministic,
      FiniteLaw.pointMass, fairBoolLaw, Fintype.sum_bool]
  · rw [expectedFreeEnergy, epistemicValue_eq_entropy_sub_ambiguity_sparse, ha, pragmaticCost]
    norm_num [predictedOutcome, predictedState, resetOrReveal, FiniteKernel.predictive_identity,
      fairBoolLaw, entropy, crossEntropy, Fintype.sum_bool, FiniteLaw.pointMass,
      Real.negMulLog_eq_neg, show Real.log (1 / 2) = -Real.log 2 by rw [one_div, Real.log_inv]]
    ring
  · norm_num [predictedOutcome, predictedState, resetOrReveal,
      FiniteKernel.predictive_identity, fairBoolLaw]

/-- With a fair prior and unit precision the unmasked real tilt spends two thirds
of its mass on the forbidden policy. The constrained optimizer pays log 2 for
retaining only half the prior. -/
theorem resetOrReveal_optimum :
    let M := resetOrReveal fairBoolLaw
    let Q := controlPosterior M.policyPrior 1 (expectedFreeEnergy M)
    Q true = 2 / 3 ∧ extendedControlObjective M 1 Q = ∞ ∧
      ∃ h : policyFeasible M, hardPolicyPosterior M 1 h = FiniteLaw.pointMass false ∧
        extendedControlObjective M 1 (FiniteLaw.pointMass false) = ENNReal.ofReal (Real.log 2) := by
  let M := resetOrReveal fairBoolLaw
  let Q := controlPosterior M.policyPrior 1 (expectedFreeEnergy M)
  have hp : M.policyPrior = fairBoolLaw := rfl
  have he := resetOrReveal_scores fairBoolLaw
  have hs : expectedFreeEnergy M false = 0 := he.1
  have hr : expectedFreeEnergy M true = -Real.log 2 := he.2.1
  have ho (a : Bool) : policyAllowed M a ↔ a = false := resetOrReveal_allowed _ a
  have h : policyFeasible M := ⟨false, by norm_num [hp, fairBoolLaw], (ho false).mpr rfl⟩
  have hq : Q true = 2 / 3 := by
    norm_num [Q, controlPosterior, boltzmannPosterior, boltzmannPartition,
      boltzmannWeight, Fintype.sum_bool, hp, fairBoolLaw, hs, hr,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hz : hardPolicyPartition M 1 = 1 / 2 := by
    norm_num [hardPolicyPartition, Fintype.sum_bool, hardPolicyWeight, ho,
      policyWeight, hp, hs, fairBoolLaw]
  have hopt : hardPolicyPosterior M 1 h = FiniteLaw.pointMass false := by
    apply FiniteLaw.ext_mass
    funext a
    cases a <;> norm_num [hardPolicyPosterior, hz, hardPolicyWeight, ho, policyWeight, hp,
      hs, fairBoolLaw, FiniteLaw.pointMass]
  refine ⟨hq, ?_, h, hopt, ?_⟩
  · by_contra hfin
    have hbad := (extendedControlObjective_ne_top_iff M 1 one_pos Q).mp hfin true
      (by rw [hq]; norm_num)
    cases (ho true).mp hbad.2
  · have hm := (hardPolicyPosterior_minimizes M 1 one_pos h).1
    rw [hopt, hz, one_div, Real.log_inv, inv_one, one_mul, neg_neg] at hm
    exact hm

/-- An allowed policy still exists, but a prior concentrated
on revelation excludes it. No normalized candidate has finite cost. -/
theorem resetOrReveal_infeasible :
    let M := resetOrReveal (FiniteLaw.pointMass true)
    ¬ policyFeasible M ∧ hardPolicyPartition M 1 = 0 ∧
      ∀ Q, extendedControlObjective M 1 Q = ∞ := by
  let M := resetOrReveal (FiniteLaw.pointMass true)
  have h : ¬ policyFeasible M := by
    rintro ⟨a, ha, hb⟩
    obtain rfl := (resetOrReveal_allowed _ _).mp hb
    norm_num [M, resetOrReveal, FiniteLaw.pointMass] at ha
  exact ⟨h, hardPolicy_infeasible M 1 one_pos h⟩

end HardPreferences

end FEP.EFEPolicy
