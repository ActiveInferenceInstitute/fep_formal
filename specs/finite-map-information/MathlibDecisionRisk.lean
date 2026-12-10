import EmpiricalRisk
import FepSketches.decision_risk
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.BigOperators
import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-!
# Average decision risk of an empirical joint law

The parameter space is the finite rectangular table of observation and truth
slots. The prior is a finite sum of weighted Dirac measures on joint atoms.
The experiment reveals the observation coordinate of the selected atom. A
deterministic decision kernel then reports the chosen action. Joint atom
weights handle zero-mass observations and truths without division by a marginal.
-/

namespace FEP.EmpiricalDecision

open FEP FEP.EmpiricalRisk FEP.NativeBlanket MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal MeasureTheory ProbabilityTheory

noncomputable section

variable {n m : ℕ} {Action : Type}

/-- Convert the double rational slot sum into a sum over the product type. -/
private theorem sum_atoms (f : Fin n × Fin m → ℚ) :
    ∑ p, f p = ratTotal (fun x => ratTotal (fun t => f (x, t)) (List.finRange m))
      (List.finRange n) := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_def, ratTotal]

/-- Real finite law on joint atoms, using the empirical rational probability
at each atom. -/
def jointLaw (joint : Joint n m) : FiniteLaw (Fin n × Fin m) where
  mass p := (atomWeight joint p.1 p.2 : ℝ)
  nonneg p := Rat.cast_nonneg.mpr (atomWeight_nonneg joint p.1 p.2)
  sum_one := by
    have h : ∑ p : Fin n × Fin m, atomWeight joint p.1 p.2 = 1 :=
      (sum_atoms (fun p : Fin n × Fin m => atomWeight joint p.1 p.2)).trans (atomWeights_sum_one joint)
    simpa only [Rat.cast_sum, Rat.cast_one] using congrArg (fun q : ℚ => (q : ℝ)) h

/-- The repository's weighted-Dirac embedding makes the joint law a native prior. -/
def prior (joint : Joint n m) : Measure (Fin n × Fin m) := embeddedLaw (jointLaw joint)

instance (joint : Joint n m) : IsProbabilityMeasure (prior joint) :=
  embeddedLaw_isProbabilityMeasure (jointLaw joint)

theorem prior_singleton (joint : Joint n m) (p : Fin n × Fin m) :
    prior joint {p} = ENNReal.ofReal (atomWeight joint p.1 p.2 : ℝ) :=
  embeddedLaw_apply_singleton (jointLaw joint) p

/-- The observed coordinate of a joint draw. -/
def observation : Kernel (Fin n × Fin m) (Fin n) := Kernel.deterministic Prod.fst measurable_fst

instance : IsMarkovKernel (observation (n := n) (m := m)) := by
  unfold observation
  infer_instance

private theorem real_expectedRisk (joint : Joint n m) (loss : Fin m → Action → ℕ)
    (policy : Fin n → Action) :
    (expectedRisk joint loss policy : ℝ) =
      ∑ p : Fin n × Fin m, (atomWeight joint p.1 p.2 : ℝ) * (loss p.2 (policy p.1) : ℝ) := by
  have h : expectedRisk joint loss policy =
      ∑ p : Fin n × Fin m, atomWeight joint p.1 p.2 * (loss p.2 (policy p.1) : ℚ) :=
    (sum_atoms (fun p : Fin n × Fin m => atomWeight joint p.1 p.2 * (loss p.2 (policy p.1) : ℚ))).symm
  simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast] using congrArg (fun q : ℚ => (q : ℝ)) h

variable [MeasurableSpace Action]

/-- Realize a policy on the finite observation slots as a deterministic kernel. -/
def decision (policy : Fin n → Action) : Kernel (Fin n) Action :=
  Kernel.deterministic policy (measurable_of_countable policy)

instance (policy : Fin n → Action) : IsMarkovKernel (decision policy) := by
  unfold decision
  infer_instance

/-- Loss depends only on the truth of the joint draw and on the reported action. -/
def nativeLoss (loss : Fin m → Action → ℕ) (p : Fin n × Fin m) (a : Action) : ℝ≥0∞ :=
  loss p.2 a

variable [MeasurableSingletonClass Action]

/-- Mathlib's average risk of the deterministic rule is precisely the
nonnegative-real embedding of the rational empirical expected loss. -/
theorem avgRisk_eq_expectedRisk (joint : Joint n m) (loss : Fin m → Action → ℕ)
    (policy : Fin n → Action) :
    avgRisk (nativeLoss loss) observation (decision policy) (prior joint) =
      ENNReal.ofReal (expectedRisk joint loss policy : ℝ) := by
  rw [avgRisk, observation, decision, Kernel.deterministic_comp_deterministic]
  simp_rw [Kernel.lintegral_deterministic]
  rw [lintegral_fintype]
  simp only [Function.comp_apply, prior_singleton, nativeLoss]
  rw [real_expectedRisk, ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro p _
    rw [ENNReal.ofReal_mul (Rat.cast_nonneg.mpr (atomWeight_nonneg joint p.1 p.2)),
      ENNReal.ofReal_natCast, mul_comm]
  · intro p _
    exact mul_nonneg (Rat.cast_nonneg.mpr (atomWeight_nonneg joint p.1 p.2)) (Nat.cast_nonneg _)

theorem fixed_avgRisk (joint : Joint n m) (loss : Fin m → Action → ℕ) (a : Action) :
    avgRisk (nativeLoss loss) observation (decision (fun _ => a)) (prior joint) =
      ENNReal.ofReal (((FiniteMAP.fixedLoss (costs joint loss) (List.finRange n) a : ℚ) /
        mass joint.counts : ℚ) : ℝ) := by
  rw [avgRisk_eq_expectedRisk, fixed_expectedRisk]

theorem rowOptimal_avgRisk (joint : Joint n m) (loss : Fin m → Action → ℕ)
    (first : Action) (others : List Action) :
    avgRisk (nativeLoss loss) observation
      (decision (fun x => FiniteMAP.minimumAction (costs joint loss x) first others)) (prior joint) =
      ENNReal.ofReal (((FiniteMAP.observedLoss (costs joint loss) first others (List.finRange n) : ℚ) /
        mass joint.counts : ℚ) : ℝ) := by
  rw [avgRisk_eq_expectedRisk, optimal_expectedRisk]

/-- The rowwise rule minimizes native average risk among deterministic policies
taking actions in the supplied list. -/
theorem rowOptimal_avgRisk_le_policy (joint : Joint n m) (loss : Fin m → Action → ℕ)
    (first : Action) (others : List Action) (policy : Fin n → Action)
    (h : ∀ x, policy x ∈ first :: others) :
    avgRisk (nativeLoss loss) observation
      (decision (fun x => FiniteMAP.minimumAction (costs joint loss x) first others)) (prior joint) ≤
        avgRisk (nativeLoss loss) observation (decision policy) (prior joint) := by
  rw [avgRisk_eq_expectedRisk, avgRisk_eq_expectedRisk]
  exact ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr (optimal_expectedRisk_le_policy joint loss first others policy h))

omit [MeasurableSingletonClass Action] in
/-- Erasing or randomizing the native observation cannot improve Mathlib's
Bayes risk. This is the packaged decision-risk theorem on the empirical prior. -/
theorem bayesRisk_mono_garbling (joint : Joint n m) (loss : Fin m → Action → ℕ)
    {Output : Type*} [MeasurableSpace Output] (garble : Kernel (Fin n) Output) [IsMarkovKernel garble] :
    bayesRisk (nativeLoss loss) observation (prior joint) ≤
      bayesRisk (nativeLoss loss) (garble ∘ₖ observation) (prior joint) :=
  FEP.DecisionRisk.bayesRisk_mono_under_observationGarbling _ _ _ _

namespace FourByThree

/-- The last truth column and observation row have zero mass. The third
observation has one count of each observable class and ties the two reports. -/
def table : Joint 4 3 where
  counts x t := match x.val, t.val with
    | 0, 0 | 1, 1 => 3
    | 0, 1 | 1, 0 | 2, 0 | 2, 1 => 1
    | _, _ => 0
  positive := by decide

/-- False reports A and true reports B. Both cost one against truth C. -/
def loss (truth : Fin 3) (report : Bool) : ℕ :=
  if truth.val = (if report then 1 else 0) then 0 else 1

/-- The native integral is 1/2 for constantly reporting A and 3/10 for the
rowwise decision. The jointly impossible atoms require no default conditional. -/
theorem worked_avgRisks :
    avgRisk (nativeLoss loss) observation (decision (fun _ => false)) (prior table) = 1 / 2 ∧
    avgRisk (nativeLoss loss) observation
      (decision (fun x => FiniteMAP.minimumAction (costs table loss x) false [true]))
      (prior table) = 3 / 10 := by
  have hm : mass table.counts = 10 := by decide
  have hf : FiniteMAP.fixedLoss (costs table loss) (List.finRange 4) false = 5 := by decide
  have ho : FiniteMAP.observedLoss (costs table loss) false [true] (List.finRange 4) = 3 := by decide
  rw [fixed_avgRisk, rowOptimal_avgRisk, hf, ho, hm]
  norm_num [ENNReal.ofReal_div_of_pos]

end FourByThree

#print axioms FourByThree.worked_avgRisks
#print axioms prior_singleton
#print axioms avgRisk_eq_expectedRisk
#print axioms fixed_avgRisk
#print axioms rowOptimal_avgRisk
#print axioms rowOptimal_avgRisk_le_policy
#print axioms bayesRisk_mono_garbling

end

end FEP.EmpiricalDecision
