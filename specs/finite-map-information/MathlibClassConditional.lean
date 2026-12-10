import MathlibBayesRisk

/-!
# The truth as the native decision parameter

A draw from the empirical joint table can be generated in two stages. Draw
the truth from the column marginal and then draw an observation from its
conditional column. Each null column may use its own normalized observation law.
Multiplication by the truth marginal removes the fallback from both the joint
atoms and the risk of every estimator.
-/

namespace FEP.EmpiricalDecision

open FEP FEP.EmpiricalRisk FEP.NativeBlanket MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal MeasureTheory ProbabilityTheory

noncomputable section

variable {n m : ℕ} {Action : Type}

/-- Distribution of hidden truths, obtained by summing the observations. -/
def truthMarginal (joint : Joint n m) : FiniteLaw (Fin m) := (jointLaw joint).sndMarginal

/-- At a positive-mass truth, normalize the corresponding joint column.
At each impossible truth `t`, use the observation law `fallback t`. -/
def classConditional (joint : Joint n m) (fallback : Fin m → FiniteLaw (Fin n)) :
    FiniteKernel (Fin m) (Fin n) where
  mass t x := if truthMarginal joint t = 0 then fallback t x
    else jointLaw joint (x, t) / truthMarginal joint t
  nonneg t x := by
    split
    · exact (fallback t).nonneg x
    · exact div_nonneg ((jointLaw joint).nonneg _) ((truthMarginal joint).nonneg _)
  sum_one t := by
    by_cases ht : truthMarginal joint t = 0
    · simpa only [ht, ite_true] using (fallback t).sum_one
    · simp only [ite_eq_right ht, ← Finset.sum_div]
      exact div_self ht

theorem classConditional_of_pos (joint : Joint n m) (fallback : Fin m → FiniteLaw (Fin n))
    (t : Fin m) (ht : 0 < truthMarginal joint t) (x : Fin n) :
    classConditional joint fallback t x = jointLaw joint (x, t) / truthMarginal joint t := by
  change (if truthMarginal joint t = 0 then _ else _) = _
  rw [ite_eq_right (ne_of_gt ht)]

theorem classConditional_of_zero (joint : Joint n m) (fallback : Fin m → FiniteLaw (Fin n))
    (t : Fin m) (ht : truthMarginal joint t = 0) (x : Fin n) :
    classConditional joint fallback t x = fallback t x := by
  change (if truthMarginal joint t = 0 then _ else _) = _
  rw [ite_eq_left ht]

/-- The factorized model reconstructs every joint atom, including those in
a column completed by its own fallback law. -/
theorem truth_mul_classConditional (joint : Joint n m) (fallback : Fin m → FiniteLaw (Fin n))
    (t : Fin m) (x : Fin n) :
    truthMarginal joint t * classConditional joint fallback t x = jointLaw joint (x, t) := by
  by_cases ht : truthMarginal joint t = 0
  · have hx : jointLaw joint (x, t) ≤ truthMarginal joint t :=
      Finset.single_le_sum (fun i _ => (jointLaw joint).nonneg (i, t)) (Finset.mem_univ x)
    rw [ht, zero_mul]
    exact le_antisymm ((jointLaw joint).nonneg _) (ht ▸ hx)
  · rw [classConditional_of_pos joint fallback t (lt_of_le_of_ne ((truthMarginal joint).nonneg _) (Ne.symm ht))]
    exact mul_div_cancel₀ _ ht

/-- The native prior times the native observation probability equals the
weighted-Dirac probability of the original atom in (observation, truth) order. -/
theorem classConditional_reconstructs_atom (joint : Joint n m) (fallback : Fin m → FiniteLaw (Fin n))
    (t : Fin m) (x : Fin n) :
    embeddedLaw (truthMarginal joint) {t} * embeddedKernel (classConditional joint fallback) t {x} =
      prior joint {(x, t)} := by
  rw [embeddedLaw_apply_singleton, embeddedKernel_apply_singleton,
    ← ENNReal.ofReal_mul ((truthMarginal joint).nonneg _), truth_mul_classConditional]
  exact (prior_singleton joint (x, t)).symm

/-- The entire native truth–observation joint measure is the original
observation–truth prior with its coordinates exchanged. -/
theorem classConditional_compProd (joint : Joint n m) (fallback : Fin m → FiniteLaw (Fin n)) :
    embeddedLaw (truthMarginal joint) ⊗ₘ embeddedKernel (classConditional joint fallback) =
      Measure.map Prod.swap (prior joint) := by
  apply Measure.ext_of_singleton
  rintro ⟨t, x⟩
  rw [← embeddedLaw_joint_eq_compProd, embeddedLaw_apply_singleton,
    Measure.map_apply measurable_swap (measurableSet_singleton _)]
  have preimage : Prod.swap ⁻¹' ({(t, x)} : Set (Fin m × Fin n)) = {(x, t)} := by
    ext ⟨i, j⟩
    simp [and_comm]
  rw [preimage, prior_singleton]
  change ENNReal.ofReal (truthMarginal joint t * classConditional joint fallback t x) = _
  rw [truth_mul_classConditional, jointLaw_apply]

variable [MeasurableSpace Action]

/-- Any decision kernel on the observations has the same average risk under
the class-conditional experiment as under first-coordinate observation of a
joint draw. The loss may take any nonnegative extended-real values. -/
theorem classConditional_avgRisk (joint : Joint n m) (fallback : Fin m → FiniteLaw (Fin n))
    (loss : Fin m → Action → ℝ≥0∞) (hloss : ∀ t, Measurable (loss t))
    (estimator : Kernel (Fin n) Action) :
    avgRisk loss (embeddedKernel (classConditional joint fallback)) estimator
        (embeddedLaw (truthMarginal joint)) =
      avgRisk (fun p : Fin n × Fin m => loss p.2) observation estimator (prior joint) := by
  let expected (x : Fin n) (t : Fin m) := ∫⁻ a, loss t a ∂estimator x
  have expanded (t : Fin m) :
      ∫⁻ a, loss t a ∂(estimator ∘ₖ embeddedKernel (classConditional joint fallback)) t =
        ∑ x, expected x t * embeddedKernel (classConditional joint fallback) t {x} := by
    rw [Kernel.lintegral_comp _ _ _ (hloss t), lintegral_fintype]
  simp only [avgRisk, lintegral_fintype, expanded, observation,
    Kernel.comp_deterministic_eq_comap, Kernel.comap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [← classConditional_reconstructs_atom joint fallback t x]
  change expected x t * _ * _ = expected x t * (_ * _)
  ac_rfl

/-- Taking the infimum over all Markov estimators preserves the same native
Bayes risk in both experiments. -/
theorem classConditional_bayesRisk (joint : Joint n m) (fallback : Fin m → FiniteLaw (Fin n))
    (loss : Fin m → Action → ℝ≥0∞) (hloss : ∀ t, Measurable (loss t)) :
    bayesRisk loss (embeddedKernel (classConditional joint fallback)) (embeddedLaw (truthMarginal joint)) =
      bayesRisk (fun p : Fin n × Fin m => loss p.2) observation (prior joint) := by
  unfold bayesRisk
  simp_rw [classConditional_avgRisk joint fallback loss hloss]

/-- For a countable action space and integer losses the native average risk of
each deterministic policy recovers the empirical rational expectation. -/
theorem classConditional_policyRisk [Countable Action] [MeasurableSingletonClass Action]
    (joint : Joint n m) (fallback : Fin m → FiniteLaw (Fin n)) (loss : Fin m → Action → ℕ)
    (policy : Fin n → Action) :
    avgRisk (fun t a => (loss t a : ℝ≥0∞)) (embeddedKernel (classConditional joint fallback))
        (decision policy) (embeddedLaw (truthMarginal joint)) =
      ENNReal.ofReal (expectedRisk joint loss policy : ℝ) :=
  (classConditional_avgRisk joint fallback _ (fun _ => measurable_of_countable _) _).trans
    (avgRisk_eq_expectedRisk joint loss policy)

namespace FourByThree

theorem truthC_zero : truthMarginal table 2 = 0 := by
  have hz : ∀ x : Fin 4, table.counts x 2 = 0 := by decide
  change ∑ x : Fin 4, jointLaw table (x, 2) = 0
  apply Finset.sum_eq_zero
  intro x _
  simp [jointLaw_apply, atomWeight, hz]

/-- Class C has no counts. Point-mass completions at observation 0 or 3
assign different observations to C, yet every completion gives Bayes risk 3/10. -/
theorem worked_classConditional :
    classConditional table (fun _ => FiniteLaw.pointMass 0) 2 0 = 1 ∧
    classConditional table (fun _ => FiniteLaw.pointMass 3) 2 0 = 0 ∧
    ∀ fallback : Fin 3 → FiniteLaw (Fin 4),
      bayesRisk (fun t a => (loss t a : ℝ≥0∞)) (embeddedKernel (classConditional table fallback))
        (embeddedLaw (truthMarginal table)) = 3 / 10 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [classConditional_of_zero table _ 2 truthC_zero]
    norm_num [FiniteLaw.pointMass]
  · rw [classConditional_of_zero table _ 2 truthC_zero]
    norm_num [FiniteLaw.pointMass]
  · intro fallback
    exact (classConditional_bayesRisk table fallback _ (fun _ => measurable_of_countable _)).trans
      worked_bayesRisks.1

end FourByThree

#print axioms classConditional_of_pos
#print axioms classConditional_of_zero
#print axioms truth_mul_classConditional
#print axioms classConditional_reconstructs_atom
#print axioms classConditional_compProd
#print axioms classConditional_avgRisk
#print axioms classConditional_bayesRisk
#print axioms classConditional_policyRisk
#print axioms FourByThree.worked_classConditional

end

end FEP.EmpiricalDecision
