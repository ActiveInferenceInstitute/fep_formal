import MathlibTicketKernel
import FepSketches.finite_markov_dynamics
import FepSketches.decision_risk
import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-!
# Risk bounds from approximate observation simulation

For unit-bounded losses, replacing an observation law changes its expected
loss by at most total variation (half its ℓ¹ distance). An approximate
postprocessor therefore gives a bound on the source's native Bayes risk.
The argument compares every randomized target decision rule.
-/

namespace FEP.ApproximateSimulation

open FEP FEP.FiniteMarkovDynamics FEP.NativeBlanket MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal MeasureTheory ProbabilityTheory

noncomputable section

variable {Θ X Y A : Type*} [Fintype Θ] [Fintype X] [Fintype Y]

/-- An interval-valued test changes expectation by at most its interval width
times total variation. Both endpoints may have either sign. -/
theorem expectation_le_add_range_mul_tv (p q : FiniteLaw Y) (f : Y → ℝ) (lo hi : ℝ)
    (hlo : ∀ y, lo ≤ f y) (hhi : ∀ y, f y ≤ hi) :
    ∑ y, f y * p y ≤ (∑ y, f y * q y) + (hi - lo) * totalVariation p q := by
  have centered (y : Y) :
      2 * (f y * p y - f y * q y) ≤
        (hi + lo) * (p y - q y) + (hi - lo) * |p y - q y| := by
    by_cases h : q y ≤ p y
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      nlinarith [mul_nonneg (sub_nonneg.mpr (hhi y)) (sub_nonneg.mpr h)]
    · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
      nlinarith [mul_nonneg (sub_nonneg.mpr (hlo y)) (sub_nonneg.mpr (le_of_not_ge h))]
  have whole := Finset.sum_le_sum (s := Finset.univ) (fun y _ => centered y)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_sub_distrib, p.sum_one, q.sum_one,
    ← Finset.mul_sum] at whole
  unfold totalVariation
  linarith

/-- The expectation of a test in the unit interval increases by at most total variation. -/
theorem expectation_le_add_totalVariation (p q : FiniteLaw Y) (f : Y → ℝ)
    (h₀ : ∀ y, 0 ≤ f y) (h₁ : ∀ y, f y ≤ 1) :
    ∑ y, f y * p y ≤ (∑ y, f y * q y) + totalVariation p q := by
  simpa using expectation_le_add_range_mul_tv p q f 0 1 h₀ h₁

private theorem simulated_payoff_le (source : FiniteKernel Θ X) (post : FiniteKernel X Y)
    (reward : Θ → Y → ℝ) (best : X → ℝ)
    (hbest : ∀ x y, ∑ θ, reward θ y * source θ x ≤ best x) :
    ∑ θ, ∑ y, reward θ y * FiniteKernel.comp post source θ y ≤ ∑ x, best x := by
  change ∑ θ, ∑ y, reward θ y * (∑ x, source θ x * post x y) ≤ _
  simp only [Finset.mul_sum, ← mul_assoc]
  calc
    _ = ∑ θ, ∑ x, ∑ y, reward θ y * source θ x * post x y :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x, ∑ θ, ∑ y, reward θ y * source θ x * post x y := Finset.sum_comm
    _ = ∑ x, ∑ y, (∑ θ, reward θ y * source θ x) * post x y := by
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ ∑ x, ∑ y, best x * post x y :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_right (hbest x y) (post.nonneg x y)
    _ = _ := by simp only [← Finset.mul_sum, post.sum_one, mul_one]

/-- The payoff certificate used by the finite solver. Direct reporting under the target
earns at most the best source score plus ε times the sum of input payoff ranges.
Use row minima and maxima for lo and hi, and at each source output use the largest
score over target reports for best. Scores here are summed over inputs. -/
theorem payoff_gap_le_error_mul_range (source : FiniteKernel Θ X) (post : FiniteKernel X Y)
    (target : FiniteKernel Θ Y) (reward : Θ → Y → ℝ) (lo hi : Θ → ℝ) (best : X → ℝ)
    (hrange : ∀ θ, lo θ ≤ hi θ) (hlo : ∀ θ y, lo θ ≤ reward θ y)
    (hhi : ∀ θ y, reward θ y ≤ hi θ) (hbest : ∀ x y, ∑ θ, reward θ y * source θ x ≤ best x)
    (ε : ℝ) (error : ∀ θ, totalVariation ((FiniteKernel.comp post source).row θ) (target.row θ) ≤ ε) :
    (∑ θ, ∑ y, reward θ y * target θ y) - ∑ x, best x ≤ ε * ∑ θ, (hi θ - lo θ) := by
  let sim := FiniteKernel.comp post source
  have row (θ : Θ) : ∑ y, reward θ y * target θ y ≤
      (∑ y, reward θ y * sim θ y) + ε * (hi θ - lo θ) := by
    have symmetry : totalVariation (target.row θ) (sim.row θ) = totalVariation (sim.row θ) (target.row θ) := by
      unfold totalVariation
      simp_rw [abs_sub_comm (target.row θ _)]
    have increase := expectation_le_add_range_mul_tv (target.row θ) (sim.row θ)
      (reward θ) (lo θ) (hi θ) (hlo θ) (hhi θ)
    rw [symmetry] at increase
    apply increase.trans
    rw [mul_comm ε]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (error θ) (sub_nonneg.mpr (hrange θ))) _
  have combined := Finset.sum_le_sum (s := Finset.univ) fun θ _ => row θ
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at combined
  have sourceBound := simulated_payoff_le source post reward best hbest
  change ∑ θ, ∑ y, reward θ y * sim θ y ≤ ∑ x, best x at sourceBound
  linarith

/-- Lower certificate computed from the two normalized ticket matrices and a payoff
table. A constant payoff at every input gives denominator zero and bound zero. -/
def payoffLowerBound [Nonempty Y] (source : FiniteKernel Θ X) (target : FiniteKernel Θ Y)
    (reward : Θ → Y → ℝ) : ℝ :=
  let best x := Finset.univ.sup' Finset.univ_nonempty (fun y => ∑ θ, reward θ y * source θ x)
  let width θ := Finset.univ.sup' Finset.univ_nonempty (reward θ) -
    Finset.univ.inf' Finset.univ_nonempty (reward θ)
  max 0 (((∑ θ, ∑ y, reward θ y * target θ y) - ∑ x, best x) / ∑ θ, width θ)

/-- The executable checker's normalized payoff gap is a lower bound for the
worst-row TV error of every stochastic postprocessor, even for tied payoff maxima
and rows with zero range. Multiplying a uniform-prior score by the number of
inputs supplies the unnormalized score used here. -/
theorem payoffLowerBound_le [Nonempty Θ] [Nonempty Y] (source : FiniteKernel Θ X)
    (post : FiniteKernel X Y) (target : FiniteKernel Θ Y) (reward : Θ → Y → ℝ) (ε : ℝ)
    (error : ∀ θ, totalVariation ((FiniteKernel.comp post source).row θ) (target.row θ) ≤ ε) :
    payoffLowerBound source target reward ≤ ε := by
  let lo θ := Finset.univ.inf' Finset.univ_nonempty (reward θ)
  let hi θ := Finset.univ.sup' Finset.univ_nonempty (reward θ)
  let best x := Finset.univ.sup' Finset.univ_nonempty (fun y => ∑ θ, reward θ y * source θ x)
  have hlo θ y : lo θ ≤ reward θ y := Finset.inf'_le _ (Finset.mem_univ y)
  have hhi θ y : reward θ y ≤ hi θ := Finset.le_sup' _ (Finset.mem_univ y)
  have hrange θ := (hlo θ (Classical.arbitrary Y)).trans (hhi θ (Classical.arbitrary Y))
  have bound := payoff_gap_le_error_mul_range source post target reward lo hi best hrange hlo hhi
    (fun x y => Finset.le_sup' (fun z => ∑ θ, reward θ z * source θ x) (Finset.mem_univ y)) ε error
  have hε := (totalVariation_nonneg _ _).trans (error (Classical.arbitrary Θ))
  change max 0 ((_ - ∑ x, best x) / ∑ θ, (hi θ - lo θ)) ≤ ε
  apply max_le hε
  rcases eq_or_lt_of_le (Finset.sum_nonneg (s := Finset.univ) fun θ _ => sub_nonneg.mpr (hrange θ)) with hz | hp
  · rwa [← hz, div_zero]
  · exact (div_le_iff₀ hp).mpr bound

variable [MeasurableSpace Y] [DiscreteMeasurableSpace Y]

private theorem bounded_lintegral_eq (p : FiniteLaw Y) (f : Y → ℝ≥0∞) (hf : ∀ y, f y ≤ 1) :
    ∫⁻ y, f y ∂embeddedLaw p = ENNReal.ofReal (∑ y, (f y).toReal * p y) := by
  rw [lintegral_fintype, ENNReal.ofReal_sum_of_nonneg
    (fun y _ => mul_nonneg ENNReal.toReal_nonneg (p.nonneg y))]
  apply Finset.sum_congr rfl
  intro y _
  rw [embeddedLaw_apply_singleton, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hf y))]

private theorem bounded_lintegral_le (p q : FiniteLaw Y) (f : Y → ℝ≥0∞) (hf : ∀ y, f y ≤ 1) :
    ∫⁻ y, f y ∂embeddedLaw p ≤ (∫⁻ y, f y ∂embeddedLaw q) + ENNReal.ofReal (totalVariation p q) := by
  rw [bounded_lintegral_eq p f hf, bounded_lintegral_eq q f hf,
    ← ENNReal.ofReal_add (Finset.sum_nonneg fun y _ => mul_nonneg ENNReal.toReal_nonneg (q.nonneg y))
      (totalVariation_nonneg p q)]
  apply ENNReal.ofReal_le_ofReal
  apply expectation_le_add_totalVariation _ _ _ (fun _ => ENNReal.toReal_nonneg)
  intro y
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hf y)

variable [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ] [MeasurableSpace A]

/-- Integrating the row-wise variation gives a prior-weighted bound for the average
risk of a fixed Markov estimator. The prior need not be uniform. -/
theorem avgRisk_le_add_integral_totalVariation (p q : FiniteKernel Θ Y)
    (loss : Θ → A → ℝ≥0∞) (hmeas : ∀ θ, Measurable (loss θ)) (hbound : ∀ θ a, loss θ a ≤ 1)
    (estimator : Kernel Y A) [IsMarkovKernel estimator] (prior : Measure Θ) :
    avgRisk loss (embeddedKernel p) estimator prior ≤
      avgRisk loss (embeddedKernel q) estimator prior +
        ∫⁻ θ, ENNReal.ofReal (totalVariation (p.row θ) (q.row θ)) ∂prior := by
  unfold avgRisk
  rw [← lintegral_add_right _ (measurable_of_countable _)]
  apply lintegral_mono
  intro θ
  simp only [Kernel.lintegral_comp _ _ _ (hmeas θ), embeddedKernel_apply]
  apply bounded_lintegral_le
  intro y
  calc
    _ ≤ ∫⁻ _ : A, (1 : ℝ≥0∞) ∂estimator y := lintegral_mono (hbound θ)
    _ = 1 := by simp

variable [MeasurableSpace X] [DiscreteMeasurableSpace X]

/-- Every target rule can be used after the postprocessor. Its extra average loss
is bounded by the prior-weighted variation of the simulated and target rows. -/
theorem bayesRisk_le_add_integral_totalVariation
    (source : FiniteKernel Θ X) (post : FiniteKernel X Y) (target : FiniteKernel Θ Y)
    (loss : Θ → A → ℝ≥0∞) (hmeas : ∀ θ, Measurable (loss θ)) (hbound : ∀ θ a, loss θ a ≤ 1)
    (prior : Measure Θ) :
    bayesRisk loss (embeddedKernel source) prior ≤ bayesRisk loss (embeddedKernel target) prior +
      ∫⁻ θ, ENNReal.ofReal (totalVariation ((FiniteKernel.comp post source).row θ) (target.row θ)) ∂prior := by
  have simulate : bayesRisk loss (embeddedKernel source) prior ≤
      bayesRisk loss (embeddedKernel (FiniteKernel.comp post source)) prior := by
    rw [embeddedKernel_comp]
    exact bayesRisk_le_bayesRisk_comp _ _ _ _
  unfold bayesRisk at ⊢
  simp only [ENNReal.iInf_add, le_iInf_iff]
  intro estimator hMarkov
  exact simulate.trans ((bayesRisk_le_avgRisk _ _ estimator _).trans
    (avgRisk_le_add_integral_totalVariation _ target loss hmeas hbound estimator prior))

/-- Under any probability prior, a postprocessor that simulates each target row
within ε in total variation certifies source Bayes risk ≤ target Bayes risk + ε. -/
theorem bayesRisk_le_of_approximatePostprocessing
    (source : FiniteKernel Θ X) (post : FiniteKernel X Y) (target : FiniteKernel Θ Y)
    (loss : Θ → A → ℝ≥0∞) (hmeas : ∀ θ, Measurable (loss θ)) (hbound : ∀ θ a, loss θ a ≤ 1)
    (prior : Measure Θ) [IsProbabilityMeasure prior] (ε : ℝ)
    (error : ∀ θ, totalVariation ((FiniteKernel.comp post source).row θ) (target.row θ) ≤ ε) :
    bayesRisk loss (embeddedKernel source) prior ≤
      bayesRisk loss (embeddedKernel target) prior + ENNReal.ofReal ε := by
  refine (bayesRisk_le_add_integral_totalVariation source post target loss hmeas hbound prior).trans ?_
  apply add_le_add_right
  calc
    _ ≤ ∫⁻ _ : Θ, ENNReal.ofReal ε ∂prior :=
      lintegral_mono fun θ => ENNReal.ofReal_le_ofReal (error θ)
    _ = _ := by simp

open FEP.TicketExperiment FEP.FiniteMAP in
/-- Direct bridge for integer ticket matrices. Row errors use the normalized
composition, including when the target and simulated denominators differ. -/
theorem ticket_bayesRisk_le_of_rowTV {n m k : ℕ} (source : Channel n m) (post : Channel m k)
    (target : Channel n k) (loss : Fin n → A → ℝ≥0∞)
    (hmeas : ∀ i, Measurable (loss i)) (hbound : ∀ i a, loss i a ≤ 1)
    (prior : Measure (Fin n)) [IsProbabilityMeasure prior] (ε : ℝ)
    (error : ∀ i, totalVariation ((finiteKernel (FiniteChannel.compose source post)).row i)
      ((finiteKernel target).row i) ≤ ε) :
    bayesRisk loss (embeddedKernel (finiteKernel source)) prior ≤
      bayesRisk loss (embeddedKernel (finiteKernel target)) prior + ENNReal.ofReal ε := by
  rw [finiteKernel_compose] at error
  exact bayesRisk_le_of_approximatePostprocessing _ (finiteKernel post) _ loss hmeas hbound prior ε error

namespace FairBit

open FEP.DecisionRisk

/-- A sensor that reports an independent fair bit. -/
def noise : FiniteKernel Bool Bool where
  mass _ := boolFairLaw.mass
  nonneg _ := boolFairLaw.nonneg
  sum_one _ := boolFairLaw.sum_one

private theorem native_noise : embeddedKernel noise = garbledBoolExperiment := by
  rw [show garbledBoolExperiment = Kernel.const Bool boolPrior by
    simp [garbledBoolExperiment, independentBoolGarbling, revealingBoolExperiment]]
  apply Kernel.ext
  intro _
  rfl

/-- The identity postprocessor attains row error 1/2. No other postprocessor
can do better, since the native risks are 1/2 after noise and 0 on observation. -/
theorem sharp_half :
    (∀ θ, totalVariation (noise.row θ) ((FiniteKernel.identity : FiniteKernel Bool Bool).row θ) = 1 / 2) ∧
    ∀ (post : FiniteKernel Bool Bool) (ε : ℝ),
      (∀ θ, totalVariation ((FiniteKernel.comp post noise).row θ)
        ((FiniteKernel.identity : FiniteKernel Bool Bool).row θ) ≤ ε) → 1 / 2 ≤ ε := by
  constructor
  · intro θ
    cases θ <;> norm_num [totalVariation, Fintype.sum_bool, FiniteKernel.row, noise,
      boolFairLaw, FiniteKernel.identity, FiniteKernel.deterministic]
  · intro post ε herror
    have h := bayesRisk_le_of_approximatePostprocessing noise post FiniteKernel.identity boolZeroOneLoss
      (fun _ => measurable_of_countable _) (fun θ a => by cases θ <;> cases a <;> simp [boolZeroOneLoss])
      boolPrior ε herror
    rw [native_noise, embeddedKernel_identity, garbledBool_bayesRisk_eq_half,
      ← show revealingBoolExperiment = Kernel.id from rfl, revealingBool_bayesRisk_eq_zero, zero_add] at h
    have hε := (totalVariation_nonneg _ _).trans (herror false)
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    simpa [ENNReal.toReal_ofReal hε] using hreal

end FairBit

#print axioms expectation_le_add_range_mul_tv
#print axioms expectation_le_add_totalVariation
#print axioms payoff_gap_le_error_mul_range
#print axioms payoffLowerBound_le
#print axioms avgRisk_le_add_integral_totalVariation
#print axioms bayesRisk_le_add_integral_totalVariation
#print axioms bayesRisk_le_of_approximatePostprocessing
#print axioms ticket_bayesRisk_le_of_rowTV
#print axioms FairBit.sharp_half

end

end FEP.ApproximateSimulation
