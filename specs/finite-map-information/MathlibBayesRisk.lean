import MathlibDecisionRisk

/-!
# Optimal empirical risk among all randomized estimators

An action-dependent cost can be averaged over a randomized decision kernel.
On a finite action space that average is bounded below by an attained minimum
for each observed row. This identifies Mathlib's infimum over *all* Markov
estimators with the empirical count optimizer, including rows of prior mass
zero. If the observation is erased, a single action minimizes the prior loss.
-/

namespace FEP.EmpiricalDecision

open FEP EmpiricalRisk MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal MeasureTheory ProbabilityTheory

noncomputable section

variable {n m : ℕ} {Action : Type} [Fintype Action]
  [MeasurableSpace Action] [MeasurableSingletonClass Action]

private def rowScore (joint : Joint n m) (loss : Fin m → Action → ℕ) (x : Fin n) (a : Action) :
    ℝ≥0∞ :=
  ∑ t : Fin m, nativeLoss loss (x, t) a * prior joint {(x, t)}

/-- Express risk as an average over the action distribution for each row.
The weights include the row mass; no conditional law on a null row is used. -/
private theorem avgRisk_rows (joint : Joint n m) (loss : Fin m → Action → ℕ)
    (κ : Kernel (Fin n) Action) :
    avgRisk (nativeLoss loss) observation κ (prior joint) =
      ∑ x : Fin n, ∫⁻ a, rowScore joint loss x a ∂(κ x) := by
  classical
  rw [avgRisk, lintegral_fintype, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  simp only [observation, Kernel.comp_deterministic_eq_comap, Kernel.comap_apply,
    lintegral_fintype, rowScore, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro t _
  ac_rfl

/-- Minimizing separately among all actions at each input attains Mathlib's
Bayes risk, even when competing estimators may randomize their actions. -/
theorem bayesRisk_eq_rowOptimal (joint : Joint n m) (loss : Fin m → Action → ℕ)
    (first : Action) (others : List Action) (exhaustive : ∀ a, a ∈ first :: others) :
    bayesRisk (nativeLoss loss) observation (prior joint) =
      avgRisk (nativeLoss loss) observation
        (decision (fun x => FiniteMAP.minimumAction (costs joint loss x) first others)) (prior joint) := by
  classical
  apply le_antisymm (bayesRisk_le_avgRisk _ _ _ _)
  unfold bayesRisk
  refine le_iInf₂ fun κ hκ => ?_
  letI : IsMarkovKernel κ := hκ
  have best (x : Fin n) : ∃ a : Action, ∀ b, rowScore joint loss x a ≤ rowScore joint loss x b := by
    obtain ⟨a, _, ha⟩ := Finset.univ.exists_min_image (rowScore joint loss x) ⟨first, Finset.mem_univ _⟩
    exact ⟨a, fun b => ha b (Finset.mem_univ b)⟩
  let policy (x : Fin n) : Action := (best x).choose
  refine (rowOptimal_avgRisk_le_policy joint loss first others policy (fun x => exhaustive (policy x))).trans ?_
  rw [avgRisk_rows, avgRisk_rows]
  simp only [decision, Kernel.lintegral_deterministic]
  apply Finset.sum_le_sum
  intro x _
  calc
    rowScore joint loss x (policy x) = ∫⁻ _ : Action, rowScore joint loss x (policy x) ∂(κ x) := by simp
    _ ≤ _ := lintegral_mono (fun a => (best x).choose_spec a)

/-- An explicit finite computation of the native Bayes risk for this experiment. -/
theorem bayesRisk_eq_countRisk (joint : Joint n m) (loss : Fin m → Action → ℕ)
    (first : Action) (others : List Action) (exhaustive : ∀ a, a ∈ first :: others) :
    bayesRisk (nativeLoss loss) observation (prior joint) =
      ENNReal.ofReal (((FiniteMAP.observedLoss (costs joint loss) first others (List.finRange n) : ℚ) /
        mass joint.counts : ℚ) : ℝ) :=
  (bayesRisk_eq_rowOptimal joint loss first others exhaustive).trans (rowOptimal_avgRisk joint loss first others)

omit [Fintype Action] in
private theorem priorRisk_eq_fixed (joint : Joint n m) (loss : Fin m → Action → ℕ) (a : Action) :
    ∫⁻ p, nativeLoss loss p a ∂(prior joint) =
      ENNReal.ofReal (((FiniteMAP.fixedLoss (costs joint loss) (List.finRange n) a : ℚ) /
        mass joint.counts : ℚ) : ℝ) := by
  rw [← fixed_avgRisk joint loss a, avgRisk, observation, decision, Kernel.deterministic_comp_deterministic]
  simp only [Kernel.lintegral_deterministic, Function.comp_apply]

/-- An experiment reporting only the unit value has Bayes risk equal to the
optimal fixed-action loss divided by total count. -/
theorem bayesRisk_erased_eq_countRisk (joint : Joint n m) (loss : Fin m → Action → ℕ)
    (first : Action) (others : List Action) (exhaustive : ∀ a, a ∈ first :: others) :
    bayesRisk (nativeLoss loss) (Kernel.const (Fin n × Fin m) (Measure.dirac ())) (prior joint) =
      ENNReal.ofReal (((FiniteMAP.erasedLoss (costs joint loss) first others (List.finRange n) : ℚ) /
        mass joint.counts : ℚ) : ℝ) := by
  classical
  rw [bayesRisk_const (measurable_of_countable _) (Measure.dirac ()) (prior joint)]
  simp_rw [priorRisk_eq_fixed]
  let score := FiniteMAP.fixedLoss (costs joint loss) (List.finRange n)
  let best := FiniteMAP.minimumAction score first others
  apply le_antisymm (iInf_le _ best)
  refine le_iInf fun a => ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr ?_)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (FiniteMAP.minimumAction_le score first others (exhaustive a))

/-- On the worked table the row observation reduces the optimal risk from
one half to three tenths, even when estimators can randomize. -/
theorem FourByThree.worked_bayesRisks :
    bayesRisk (nativeLoss FourByThree.loss) observation (prior FourByThree.table) = 3 / 10 ∧
      bayesRisk (nativeLoss FourByThree.loss)
        (Kernel.const (Fin 4 × Fin 3) (Measure.dirac ())) (prior FourByThree.table) = 1 / 2 := by
  have actions (a : Bool) : a ∈ false :: [true] := by cases a <;> decide
  constructor
  · exact (bayesRisk_eq_rowOptimal _ _ false [true] actions).trans FourByThree.worked_avgRisks.2
  · rw [bayesRisk_erased_eq_countRisk _ _ false [true] actions]
    have erased : FiniteMAP.erasedLoss (costs FourByThree.table FourByThree.loss)
        false [true] (List.finRange 4) = 5 := by decide
    have total : mass FourByThree.table.counts = 10 := by decide
    rw [erased, total]
    norm_num [ENNReal.ofReal_div_of_pos]

#print axioms bayesRisk_eq_rowOptimal
#print axioms bayesRisk_eq_countRisk
#print axioms bayesRisk_erased_eq_countRisk
#print axioms FourByThree.worked_bayesRisks

end

end FEP.EmpiricalDecision
