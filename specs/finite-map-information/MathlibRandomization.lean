import MathlibDeficiencyDuality

/-!
# The finite randomization criterion

The prior ranges over all finite laws. The loss is measured on [0,1].
A worst decision problem exists on the target alphabet itself. The native
risk infimum still ranges over every randomized Markov decision rule.
-/

namespace FEP.DeficiencyCertificate

open FEP.NativeBlanket FEP.ApproximateSimulation MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal MeasureTheory ProbabilityTheory

noncomputable section

universe uY
variable {Θ X A : Type*} {Y : Type uY} [Fintype Θ] [Fintype X] [Fintype Y] [Fintype A]

def unitLoss (ℓ : Θ → A → ℝ) : Prop := ∀ i a, ℓ i a ∈ Set.Icc (0 : ℝ) 1

/-- Prior-weighted row cost, with no division by the probability of the signal. -/
def actionCost (P : FiniteKernel Θ X) (p : FiniteLaw Θ) (ℓ : Θ → A → ℝ) (x : X) (a : A) : ℝ :=
  ∑ i, p i * ℓ i a * P i x

def rowMinimum [Nonempty A] (P : FiniteKernel Θ X) (p : FiniteLaw Θ)
    (ℓ : Θ → A → ℝ) (x : X) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (actionCost P p ℓ x)

def decisionRisk [Nonempty A] (P : FiniteKernel Θ X) (p : FiniteLaw Θ) (ℓ : Θ → A → ℝ) : ℝ :=
  ∑ x, rowMinimum P p ℓ x

omit [Fintype A] in
theorem actionCost_nonneg (P : FiniteKernel Θ X) (p : FiniteLaw Θ)
    {ℓ : Θ → A → ℝ} (hl : unitLoss ℓ) (x : X) (a : A) : 0 ≤ actionCost P p ℓ x a :=
  Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (p.nonneg i) (hl i a).1) (P.nonneg i x)

theorem decisionRisk_nonneg [Nonempty A] (P : FiniteKernel Θ X) (p : FiniteLaw Θ)
    {ℓ : Θ → A → ℝ} (hl : unitLoss ℓ) : 0 ≤ decisionRisk P p ℓ :=
  Finset.sum_nonneg fun x _ =>
    Finset.le_inf' _ _ (fun a _ => actionCost_nonneg P p hl x a)

section Discrete

variable [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
  [MeasurableSpace X] [DiscreteMeasurableSpace X]
  [MeasurableSpace A] [DiscreteMeasurableSpace A]

/-- Integrate a randomized rule using the unnormalized real costs by signal. -/
theorem avgRisk_by_signal (P : FiniteKernel Θ X) (p : FiniteLaw Θ)
    {ℓ : Θ → A → ℝ} (hl : unitLoss ℓ) (κ : Kernel X A) :
    avgRisk (fun i a => ENNReal.ofReal (ℓ i a)) (embeddedKernel P) κ (embeddedLaw p) =
      ∑ x, ∫⁻ a, ENNReal.ofReal (actionCost P p ℓ x a) ∂κ x := by
  classical
  rw [avgRisk, lintegral_fintype]
  simp only [Kernel.lintegral_comp _ _ _ (measurable_of_countable _), lintegral_fintype,
    embeddedLaw_apply_singleton, embeddedKernel_apply_singleton, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [actionCost, ENNReal.ofReal_sum_of_nonneg
    (fun i _ => mul_nonneg (mul_nonneg (p.nonneg i) (hl i a).1) (P.nonneg i x)),
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [ENNReal.ofReal_mul (mul_nonneg (p.nonneg i) (hl i a).1), ENNReal.ofReal_mul (p.nonneg i)]
  ac_rfl

variable [Nonempty A]

/-- The minimum over all Markov rules is achieved by a minimizing action at each signal. -/
theorem native_risk_eq (P : FiniteKernel Θ X) (p : FiniteLaw Θ)
    {ℓ : Θ → A → ℝ} (hl : unitLoss ℓ) :
    bayesRisk (fun i a => ENNReal.ofReal (ℓ i a)) (embeddedKernel P) (embeddedLaw p) =
      ENNReal.ofReal (decisionRisk P p ℓ) := by
  classical
  have hmin (x : X) : ∃ a, rowMinimum P p ℓ x = actionCost P p ℓ x a := by
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (actionCost P p ℓ x)
    exact ⟨a, ha⟩
  choose d hd using hmin
  rw [decisionRisk, ENNReal.ofReal_sum_of_nonneg (fun x _ => show 0 ≤ rowMinimum P p ℓ x from
    Finset.le_inf' _ _ (fun a _ => actionCost_nonneg P p hl x a))]
  apply le_antisymm
  · let κ := Kernel.deterministic d (measurable_of_countable _)
    refine (bayesRisk_le_avgRisk _ _ κ _).trans_eq ?_
    rw [avgRisk_by_signal _ _ hl]
    simp only [κ, Kernel.lintegral_deterministic, hd]
  · unfold bayesRisk
    refine le_iInf₂ fun κ hk => ?_
    let : IsMarkovKernel κ := hk
    rw [avgRisk_by_signal _ _ hl]
    apply Finset.sum_le_sum
    intro x _
    calc
      _ = ∫⁻ _ : A, ENNReal.ofReal (rowMinimum P p ℓ x) ∂κ x := by simp
      _ ≤ _ := lintegral_mono fun a =>
        ENNReal.ofReal_le_ofReal (Finset.inf'_le _ (Finset.mem_univ a))

theorem native_risk_finite (P : FiniteKernel Θ X) (p : FiniteLaw Θ)
    {ℓ : Θ → A → ℝ} (hl : unitLoss ℓ) :
    bayesRisk (fun i a => ENNReal.ofReal (ℓ i a)) (embeddedKernel P) (embeddedLaw p) < ∞ := by
  rw [native_risk_eq P p hl]
  exact ENNReal.ofReal_lt_top

theorem native_risk_real (P : FiniteKernel Θ X) (p : FiniteLaw Θ)
    {ℓ : Θ → A → ℝ} (hl : unitLoss ℓ) :
    (bayesRisk (fun i a => ENNReal.ofReal (ℓ i a)) (embeddedKernel P) (embeddedLaw p)).toReal =
      decisionRisk P p ℓ := by
  rw [native_risk_eq P p hl, ENNReal.toReal_ofReal (decisionRisk_nonneg P p hl)]

end Discrete

variable [Nonempty Θ] [Nonempty Y]

theorem risk_gap_le_deficiency [Nonempty A]
    (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y) (p : FiniteLaw Θ)
    {ℓ : Θ → A → ℝ} (hl : unitLoss ℓ) :
    decisionRisk P p ℓ - decisionRisk Q p ℓ ≤ deficiency P Q := by
  let : MeasurableSpace Θ := ⊤
  let : MeasurableSpace X := ⊤
  let : MeasurableSpace Y := ⊤
  let : MeasurableSpace A := ⊤
  obtain ⟨K, hk⟩ := deficiency_attained P Q
  have hu := bayesRisk_le_of_approximatePostprocessing P K Q
    (fun i a => ENNReal.ofReal (ℓ i a)) (fun _ => measurable_of_countable _)
    (fun i a => ENNReal.ofReal_le_one.mpr (hl i a).2)
    (embeddedLaw p) (deficiency P Q) (fun i => (row_le_error P Q K i).trans_eq hk)
  rw [native_risk_eq P p hl, native_risk_eq Q p hl,
    ← ENNReal.ofReal_add (decisionRisk_nonneg Q p hl) (deficiency_nonneg P Q)] at hu
  exact sub_le_iff_le_add'.mpr ((ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (decisionRisk_nonneg Q p hl) (deficiency_nonneg P Q))).mp hu)

/-- Null prior rows receive the harmless loss one. -/
def testLoss (d : Tester Θ Y) (i : Θ) (y : Y) : ℝ :=
  if 0 < d.1 i then 1 - d.2 i y / d.1 i else 1

omit [Nonempty Θ] [Nonempty Y] [Fintype Y] in
theorem testLoss_valid (d : Tester Θ Y) (hd : d ∈ testers Θ Y) : unitLoss (testLoss d) := by
  intro i y
  unfold testLoss
  split
  · next h =>
    exact ⟨sub_nonneg.mpr ((div_le_one h).mpr (test_le d hd i y)),
      sub_le_self _ (div_nonneg (hd.1.1.2 i y) h.le)⟩
  · exact ⟨zero_le_one, le_rfl⟩

omit [Nonempty Θ] [Nonempty Y] [Fintype Y] in
theorem weighted_testLoss (d : Tester Θ Y) (hd : d ∈ testers Θ Y) (i : Θ) (y : Y) :
    testPrior d hd i * testLoss d i y = d.1 i - d.2 i y := by
  change d.1 i * _ = _
  unfold testLoss
  split
  · next h => rw [mul_sub, mul_one, mul_div_cancel₀ _ h.ne']
  · next h =>
    have hz : d.2 i y = 0 :=
      le_antisymm ((test_le d hd i y).trans (le_of_not_gt h)) (hd.1.1.2 i y)
    rw [hz, sub_zero, mul_one]

omit [Nonempty Θ] in
theorem testLoss_risk (P : FiniteKernel Θ X) (d : Tester Θ Y) (hd : d ∈ testers Θ Y) :
    decisionRisk P (testPrior d hd) (testLoss d) = 1 - ∑ x, signalReward P d.2 x := by
  let p := testPrior d hd
  have cost (x : X) (y : Y) :
      actionCost P p (testLoss d) x y =
      P.predictive p x - ∑ i, d.2 i y * P i x := by
    unfold actionCost
    simp_rw [show ∀ i, p i * testLoss d i y = _ from fun i => weighted_testLoss d hd i y,
      sub_mul, Finset.sum_sub_distrib]
    rfl
  rw [decisionRisk, ← (P.predictive p).sum_one, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a => ∑ i, d.2 i a * P i x)
  apply le_antisymm
  · apply (Finset.inf'_le (actionCost P p (testLoss d) x) (Finset.mem_univ y)).trans_eq
    rw [cost, signalReward, hy]
  · apply Finset.le_inf'
    intro a _
    rw [cost]
    exact sub_le_sub_left (Finset.le_sup' (fun z => ∑ i, d.2 i z * P i x)
      (Finset.mem_univ a)) _

omit [Nonempty Θ] in
/-- The identity decision on the target provides an upper bound on its optimum. -/
theorem target_risk_le_identity (Q : FiniteKernel Θ Y) (d : Tester Θ Y)
    (hd : d ∈ testers Θ Y) :
    decisionRisk Q (testPrior d hd) (testLoss d) ≤ 1 - ∑ i, ∑ y, d.2 i y * Q i y := by
  rw [testLoss_risk Q d hd, Finset.sum_comm (f := fun i y => d.2 i y * Q i y)]
  exact sub_le_sub_left (Finset.sum_le_sum fun y _ =>
    Finset.le_sup' (fun z => ∑ i, d.2 i z * Q i y) (Finset.mem_univ y)) _

/-- A single prior and bounded decision problem on the fixed target reports
attain the directed deficiency. -/
theorem attaining_decision (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y) :
    ∃ p : FiniteLaw Θ, ∃ ℓ : Θ → Y → ℝ, unitLoss ℓ ∧
      decisionRisk P p ℓ - decisionRisk Q p ℓ = deficiency P Q := by
  obtain ⟨d, hd, hg⟩ := exists_optimal_tester P Q
  refine ⟨testPrior d hd, testLoss d, testLoss_valid d hd,
    le_antisymm (risk_gap_le_deficiency P Q _ (testLoss_valid d hd)) ?_⟩
  rw [testLoss_risk P d hd, ← hg, rewardGap]
  linarith [target_risk_le_identity Q d hd]

/-- Equality for native risks of all randomized decision rules. Both
quantities converted to reals below are finite by native_risk_finite. -/
theorem native_randomization_value [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y) :
    IsGreatest {v | ∃ p : FiniteLaw Θ, ∃ ℓ : Θ → Y → ℝ, unitLoss ℓ ∧
      (bayesRisk (fun i a => ENNReal.ofReal (ℓ i a)) (embeddedKernel P) (embeddedLaw p)).toReal -
      (bayesRisk (fun i a => ENNReal.ofReal (ℓ i a)) (embeddedKernel Q) (embeddedLaw p)).toReal = v}
      (deficiency P Q) := by
  constructor
  · obtain ⟨p, ℓ, hl, hv⟩ := attaining_decision P Q
    refine ⟨p, ℓ, hl, ?_⟩
    rw [native_risk_real P p hl, native_risk_real Q p hl, hv]
  · rintro _ ⟨p, ℓ, hl, rfl⟩
    rw [native_risk_real P p hl, native_risk_real Q p hl]
    exact risk_gap_le_deficiency _ _ _ hl

/-- Every finite decision problem, in the same universe as the target alphabet.
The forward inequality risk_gap_le_deficiency also works in any action universe. -/
theorem randomization_criterion (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y) (ε : ℝ) :
    deficiency P Q ≤ ε ↔
      ∀ (A : Type uY) [Fintype A] [Nonempty A] (p : FiniteLaw Θ) (ℓ : Θ → A → ℝ),
        unitLoss ℓ → decisionRisk P p ℓ ≤ decisionRisk Q p ℓ + ε := by
  constructor
  · intro h A _ _ p ℓ hl
    exact sub_le_iff_le_add'.mp ((risk_gap_le_deficiency P Q p hl).trans h)
  · intro h
    obtain ⟨p, ℓ, hl, he⟩ := attaining_decision P Q
    exact he.symm.trans_le (sub_le_iff_le_add'.mpr (h Y p ℓ hl))

theorem blackwell_criterion (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y) :
    (∃ K : FiniteKernel X Y, FiniteKernel.comp K P = Q) ↔
      ∀ (A : Type uY) [Fintype A] [Nonempty A] (p : FiniteLaw Θ) (ℓ : Θ → A → ℝ),
        unitLoss ℓ → decisionRisk P p ℓ ≤ decisionRisk Q p ℓ := by
  rw [← deficiency_eq_zero_iff, show deficiency P Q = 0 ↔ deficiency P Q ≤ 0 from
      ⟨fun he => he.le, fun h => le_antisymm h (deficiency_nonneg P Q)⟩,
    randomization_criterion]
  simp only [add_zero]

omit [Nonempty Θ] in
theorem decisionRisk_eq_selected [Nonempty A] (P : FiniteKernel Θ X) (p : FiniteLaw Θ)
    (ℓ : Θ → A → ℝ) (d : X → A)
    (hd : ∀ x a, actionCost P p ℓ x (d x) ≤ actionCost P p ℓ x a) :
    decisionRisk P p ℓ = ∑ x, actionCost P p ℓ x (d x) :=
  Finset.sum_congr rfl fun x _ => le_antisymm
    (Finset.inf'_le _ (Finset.mem_univ (d x))) (Finset.le_inf' _ _ (fun a _ => hd x a))

omit [Nonempty Θ] in
/-- A prior supported at one truth makes all experiments equivalent for this prior. -/
theorem point_decisionRisk [Nonempty A] [DecidableEq Θ]
    (P : FiniteKernel Θ X) (i : Θ) (ℓ : Θ → A → ℝ) :
    decisionRisk P (FiniteLaw.pointMass i) ℓ = Finset.univ.inf' Finset.univ_nonempty (ℓ i) := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (ℓ i)
  rw [decisionRisk_eq_selected P _ ℓ (fun _ => a), ha]
  · simp [actionCost, FiniteLaw.pointMass, ← Finset.mul_sum, P.sum_one]
  · intro x b
    have h := (Finset.inf'_le (ℓ i) (Finset.mem_univ b))
    rw [ha] at h
    simpa [actionCost, FiniteLaw.pointMass] using mul_le_mul_of_nonneg_right h (P.nonneg i x)

def blindBit : FiniteKernel Bool Bool := FiniteKernel.deterministic (fun _ => false)

def bitLoss (i a : Bool) : ℝ := if i = a then 0 else 1

/-- At the fair prior both reports tie after the blind observation, while
the perfect experiment has zero risk and exactly simulates the blind one. -/
theorem bit_randomization :
    let p := (FiniteLaw.uniform : FiniteLaw Bool)
    let Q := (FiniteKernel.identity : FiniteKernel Bool Bool)
    actionCost blindBit p bitLoss false false = actionCost blindBit p bitLoss false true ∧
    decisionRisk blindBit p bitLoss = 1 / 2 ∧ decisionRisk Q p bitLoss = 0 ∧
    deficiency blindBit Q = 1 / 2 ∧ deficiency Q blindBit = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, blind_bit_dual.1, (deficiency_eq_zero_iff _ _).mpr
    ⟨blindBit, FiniteKernel.comp_identity_right _⟩⟩
  · norm_num [actionCost, blindBit, FiniteKernel.deterministic,
      FiniteLaw.uniform, bitLoss, Fintype.sum_bool]
  · rw [decisionRisk_eq_selected _ _ _ (fun _ => false)]
    · norm_num [actionCost, blindBit, FiniteKernel.deterministic,
        FiniteLaw.uniform, bitLoss, Fintype.sum_bool]
    · intro x a
      cases x <;> cases a <;> norm_num [actionCost, blindBit, FiniteKernel.deterministic,
        FiniteLaw.uniform, bitLoss, Fintype.sum_bool]
  · rw [decisionRisk_eq_selected _ _ _ id]
    · norm_num [actionCost, FiniteKernel.identity, FiniteKernel.deterministic,
        FiniteLaw.uniform, bitLoss, Fintype.sum_bool]
    · intro x a
      cases x <;> cases a <;> norm_num [actionCost, FiniteKernel.identity,
        FiniteKernel.deterministic, FiniteLaw.uniform, bitLoss, Fintype.sum_bool]

theorem point_prior_is_insufficient [Nonempty A] (ℓ : Bool → A → ℝ) :
    decisionRisk blindBit (FiniteLaw.pointMass false) ℓ =
      decisionRisk (FiniteKernel.identity : FiniteKernel Bool Bool) (FiniteLaw.pointMass false) ℓ ∧
    0 < deficiency blindBit (FiniteKernel.identity : FiniteKernel Bool Bool) := by
  rw [point_decisionRisk, point_decisionRisk, bit_randomization.2.2.2.1]
  norm_num

/-- The middle report ties, so either truth decision earns the same risk there. -/
theorem rectangular_risk_gap :
    let p := (FiniteLaw.uniform : FiniteLaw (Fin 2))
    let ℓ : Fin 2 → Fin 3 → ℝ := ![![0,0,1], ![1,1,0]]
    decisionRisk blindTicket.kernel p ℓ = 1 / 2 ∧ decisionRisk triTicket.kernel p ℓ = 1 / 8 ∧
    decisionRisk blindTicket.kernel p ℓ - decisionRisk triTicket.kernel p ℓ =
      deficiency blindTicket.kernel triTicket.kernel := by
  intro p ℓ
  have hP : decisionRisk blindTicket.kernel p ℓ = 1 / 2 := by
    rw [decisionRisk_eq_selected _ _ _ (fun _ => 0)]
    · norm_num [actionCost, TicketRows.kernel, TicketRows.prob, blindTicket, p, ℓ,
        FiniteLaw.uniform, Fin.sum_univ_succ]
    · intro x a
      fin_cases x <;> fin_cases a <;> norm_num [actionCost, TicketRows.kernel,
        TicketRows.prob, blindTicket, p, ℓ, FiniteLaw.uniform, Fin.sum_univ_succ]
  have hQ : decisionRisk triTicket.kernel p ℓ = 1 / 8 := by
    rw [decisionRisk_eq_selected _ _ _ id]
    · norm_num [actionCost, TicketRows.kernel, TicketRows.prob, triTicket, p, ℓ,
        FiniteLaw.uniform, Fin.sum_univ_succ]
    · intro x a
      fin_cases x <;> fin_cases a <;> norm_num [actionCost, TicketRows.kernel,
        TicketRows.prob, triTicket, p, ℓ, FiniteLaw.uniform, Fin.sum_univ_succ]
  exact ⟨hP, hQ, by rw [hP, hQ, rectangular_dual.2.1]; norm_num⟩
#print axioms actionCost_nonneg
#print axioms decisionRisk_nonneg
#print axioms avgRisk_by_signal
#print axioms native_risk_eq
#print axioms native_risk_finite
#print axioms native_risk_real
#print axioms risk_gap_le_deficiency
#print axioms testLoss_valid
#print axioms weighted_testLoss
#print axioms testLoss_risk
#print axioms target_risk_le_identity
#print axioms attaining_decision
#print axioms native_randomization_value
#print axioms randomization_criterion
#print axioms blackwell_criterion
#print axioms decisionRisk_eq_selected
#print axioms point_decisionRisk
#print axioms bit_randomization
#print axioms point_prior_is_insufficient
#print axioms rectangular_risk_gap

end

end FEP.DeficiencyCertificate
