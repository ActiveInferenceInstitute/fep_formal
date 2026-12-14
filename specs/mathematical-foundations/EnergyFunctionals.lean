import FepSketches.active_inference

/-!
# Observed, predictive and generalized free energy

One future observation, finite state and policy sets, and a fixed previous
state distribution. The selected decomposition follows Parr and Friston
(2019), equations 14 and 19–20. All logarithms use nats. Full support keeps
the future and policy KL terms within the ordinary finite interpretation.
-/

open FEP FEP.ActiveInference FEP.FiniteInformation

namespace EnergyFunctionals
noncomputable section

variable {P S O : Type*} [Fintype P] [Fintype S] [Fintype O]

/-- The observed part can come from a different time step and sensor.
The likelihood condition keeps the reference posterior positive. -/
structure Observed (P S O : Type*) [Fintype P] [Fintype S] [Fintype O] where
  model : GenerativeModel P S O
  outcome : O
  evidence : ∀ p, 0 < predictedOutcome model p outcome
  positive : ∀ p s, 0 < posteriorState model p outcome (evidence p) s
  recognition : P → FiniteLaw S

def observedVFE (data : Observed P S O) (p : P) : ℝ :=
  variationalFreeEnergy data.model p data.outcome (data.evidence p) (data.recognition p)

theorem observed_attainment (data : Observed P S O) (p : P) :
    observedVFE data p = outcomeSurprisal data.model p data.outcome ↔
      data.recognition p = posteriorState data.model p data.outcome (data.evidence p) :=
  variationalFreeEnergy_eq_surprisal_iff _ _ _ _ _

variable (m : GenerativeModel P S O)

/-- The candidate state law drives both outcome risk and ambiguity. -/
def futureTerm (p : P) (b : FiniteLaw S) : ℝ :=
  finiteKL b (predictedState m p) +
    finiteKL (m.likelihood.predictive b) m.preferences +
    conditionalEntropy b m.likelihood

/-- A policy distribution, a sum of observed terms, and one future step. -/
def generalizedFreeEnergy (weights : FiniteLaw P) (past : P → ℝ)
    (belief : P → FiniteLaw S) : ℝ :=
  finiteKL weights m.policyPrior +
    ∑ p, weights p * (past p + futureTerm m p (belief p))

theorem predictive_reduction (h : FullSupport m) (p : P) :
    futureTerm m p (predictedState m p) = expectedFreeEnergy m p := by
  rw [futureTerm, finiteKL_self, zero_add,
    expectedFreeEnergy_eq_risk_add_ambiguity m p h]
  rfl

/-- The reduction of the future term leaves both other terms intact. -/
theorem generalized_at_prediction (h : FullSupport m)
    (weights : FiniteLaw P) (past : P → ℝ) :
    generalizedFreeEnergy m weights past (predictedState m) =
      finiteKL weights m.policyPrior +
        ∑ p, weights p * (past p + expectedFreeEnergy m p) := by
  simp only [generalizedFreeEnergy, predictive_reduction m h]

/-- Constant sensors erase the change in prediction, but state complexity
still measures it. -/
theorem constant_sensor_gap (h : FullSupport m) (p : P) (b : FiniteLaw S)
    (row : FiniteLaw O) (same : ∀ s, m.likelihood.row s = row) :
    futureTerm m p b - expectedFreeEnergy m p = finiteKL b (predictedState m p) := by
  have out (q : FiniteLaw S) : m.likelihood.predictive q = row := by
    apply FiniteLaw.ext_mass
    funext o
    change (∑ s, q s * m.likelihood.row s o) = row o
    simp_rw [same]
    rw [← Finset.sum_mul, q.sum_one, one_mul]
  have amb (q : FiniteLaw S) : conditionalEntropy q m.likelihood = entropy row := by
    simp only [conditionalEntropy, same, ← Finset.sum_mul, q.sum_one, one_mul]
  rw [← predictive_reduction m h p, futureTerm, futureTerm, finiteKL_self,
    out, out, amb, amb]
  ring

/-- An explicit Boolean counterexample to unrestricted substitution. -/
theorem strict_gap :
    expectedFreeEnergy (symmetricBoolModel fairBoolLaw) true <
      futureTerm (symmetricBoolModel fairBoolLaw) true (FiniteLaw.pointMass true) := by
  apply sub_pos.mp
  rw [constant_sensor_gap _ (symmetricBoolModel_fullSupport _) _ _ fairBoolLaw
    (fun _ => rfl), symmetricBoolModel_predictedState]
  refine lt_of_le_of_ne (finiteKL_nonneg _ _) ?_
  intro h
  have eq := (finiteKL_eq_zero_iff _ _).mp h.symm
  have atom := congrArg (fun q : FiniteLaw Bool => q false) eq
  norm_num [FiniteLaw.pointMass, fairBoolLaw] at atom

end
end EnergyFunctionals

#print axioms EnergyFunctionals.observed_attainment
#print axioms EnergyFunctionals.predictive_reduction
#print axioms EnergyFunctionals.generalized_at_prediction
#print axioms EnergyFunctionals.constant_sensor_gap
#print axioms EnergyFunctionals.strict_gap
