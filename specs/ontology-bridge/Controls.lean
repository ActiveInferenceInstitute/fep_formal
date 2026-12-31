module
public import FepSketches.state_resolution
public import FepSketches.generalized_inference
public import FepSketches.compositions.finite_policy_action

@[expose] public section

/-! Imported-consumer controls. No additional hypotheses on a Bayesian
fallback, and no divisions by a zero-mass report. -/

open FEP FEP.ActiveInference FEP.DecisionRisk FEP.EFEPolicy FEP.FiniteInformation
  FEP.NativeBlanket FEP.StateResolution FEPComposed.FinitePolicyAction
open scoped ENNReal MeasureTheory

noncomputable section

-- The perfect fair-bit experiment gains one bit, even with arbitrary fallback.
example (f : Bool → FiniteLaw Bool) :
    (∫⁻ y, InformationTheory.klDiv
      (embeddedLaw ((bayesReverse boolFairLaw FiniteKernel.identity f).row y))
      (embeddedLaw boolFairLaw) ∂embeddedLaw (FiniteKernel.identity.predictive boolFairLaw)) =
      ENNReal.ofReal (Real.log 2) := by
  rw [lintegral_posterior_klDiv_eq_mutualInformation]
  exact congrArg ENNReal.ofReal repeatBit_first_information

-- The constant sensor has an impossible report and gains no information.
example (f : Bool → FiniteLaw Bool) :
    (∫⁻ y, InformationTheory.klDiv
      (embeddedLaw ((bayesReverse boolFairLaw eraseBit f).row y))
      (embeddedLaw boolFairLaw) ∂embeddedLaw (eraseBit.predictive boolFairLaw)) = 0 := by
  rw [lintegral_posterior_klDiv_eq_mutualInformation]
  have h := erasedBit_information_loss.2.2.1
  have hbit : mutualInformation (FiniteKernel.identity.joint boolFairLaw) =
      Real.log 2 := repeatBit_first_information
  rw [show mutualInformation (eraseBit.joint boolFairLaw) = 0 by linarith, ENNReal.ofReal_zero]

-- A null output may use a singular fallback. Its pointwise KL is actually infinite.
example :
    let p := FiniteLaw.pointMass false
    let f : Bool → FiniteLaw Bool := fun _ => FiniteLaw.pointMass true
    let D := bayesReverse p FiniteKernel.identity f
    InformationTheory.klDiv (embeddedLaw (D.row true)) (embeddedLaw p) = ∞ ∧
      (∫⁻ y, InformationTheory.klDiv (embeddedLaw (D.row y))
        (embeddedLaw p) ∂embeddedLaw (FiniteKernel.identity.predictive p)) = 0 := by
  intro p f D
  have hu : FiniteKernel.identity.predictive p true = 0 := by
    rw [FiniteKernel.predictive_identity]
    simp [p, FiniteLaw.pointMass]
  constructor
  · have hrow : D.row true = FiniteLaw.pointMass true := by
      apply FiniteLaw.ext_mass
      funext x
      simp only [D, FiniteKernel.row, bayesReverse, hu, lt_self_iff_false, ↓reduceDIte, f]
    rw [hrow]
    exact boolPointMass_klDiv_eq_top
  · unfold D
    rw [lintegral_posterior_klDiv_eq_mutualInformation]
    have h : mutualInformation (FiniteKernel.identity.joint p) = 0 := by
      change adaptiveInformation [] p (FiniteKernel.deterministic id) = _
      rw [adaptiveInformation_deterministic]
      change entropy (FiniteKernel.identity.predictive p) = _
      rw [FiniteKernel.predictive_identity]
      exact (entropy_eq_zero_iff_pointMass p).mpr ⟨false, rfl⟩
    rw [h, ENNReal.ofReal_zero]

-- A positive observation does not license a trial on an impossible state.
example :
    let m := resetOrReveal boolFairLaw
    let h : 0 < predictedOutcome m true false := by
      norm_num [m, predictedOutcome, predictedState, resetOrReveal,
        FiniteKernel.predictive_identity, fairBoolLaw]
    fep_fep002.FEP002.fep002_variationalFreeEnergy
      (embeddedLaw (FiniteLaw.pointMass true))
      (embeddedLaw (posteriorState m true false h))
      (ENNReal.ofReal (outcomeSurprisal m true false)) = ∞ := by
  intro m h
  by_contra hfinite
  have hs := (fep002_vfe_ne_top_iff m true false h _).mp hfinite true
    (by simp [FiniteLaw.pointMass])
  norm_num [posteriorState, FiniteKernel.posterior, m, resetOrReveal,
    FiniteKernel.identity, FiniteKernel.deterministic] at hs

-- Identical expansion rows erase the cell label completely. A point candidate
-- costs one bit on cells and nothing after expansion.
example :
    let R : FiniteKernel Bool Bool := ⟨fun _ => boolFairLaw,
      fun _ => boolFairLaw.nonneg, fun _ => boolFairLaw.sum_one⟩
    discarded (FiniteLaw.pointMass false) boolFairLaw R = Real.log 2 := by
  intro R
  have h (p : FiniteLaw Bool) : R.predictive p = boolFairLaw := by
    apply FiniteLaw.ext_mass
    funext i
    rw [FiniteKernel.predictive_mass]
    change (∑ j, p j * boolFairLaw i) = _
    rw [← Finset.sum_mul, p.sum_one, one_mul]
  have hpos (s : Bool) : 0 < boolFairLaw s := by norm_num [boolFairLaw]
  rw [discarded, ← finiteKL_gap_eq_posterior _ _ _ (fun s _ => hpos s), h, h,
    finiteKL_self, sub_zero, finiteKL_eq_crossEntropy_sub_entropy _ _ hpos,
    (entropy_eq_zero_iff_pointMass _).mpr ⟨false, rfl⟩]
  norm_num [crossEntropy, FiniteLaw.pointMass, boolFairLaw, Fintype.sum_bool,
    show Real.log (1 / 2) = -Real.log 2 by rw [one_div, Real.log_inv]]

namespace OntologyControls

-- A perfect sensor, fair forecast, and preferences (1/5, 4/5).
-- The unique optimum is (1/3, 2/3), strictly better than using the forecast.
def preference : FiniteLaw Bool where
  mass i := if i then 4 / 5 else 1 / 5
  nonneg i := by cases i <;> norm_num
  sum_one := by norm_num [Fintype.sum_bool]

def optimum : FiniteLaw Bool where
  mass i := if i then 2 / 3 else 1 / 3
  nonneg i := by cases i <;> norm_num
  sum_one := by norm_num [Fintype.sum_bool]

private theorem perfect_weight (v : FiniteLaw Bool) (hv : ∀ s, 0 < v s) (s : Bool) :
    Real.exp (-(1 * rowCost FiniteKernel.identity preference v s)) =
      preference s / v s := by
  have hc : 0 < preference s := by cases s <;> norm_num [preference]
  have row : FiniteKernel.identity.row s = FiniteLaw.pointMass s := rfl
  have score : rowCost FiniteKernel.identity preference v s =
      Real.log (v s) - Real.log (preference s) := by
    rw [rowCost, row, (entropy_eq_zero_iff_pointMass _).mpr ⟨s, rfl⟩]
    cases s <;> norm_num [crossEntropy, Fintype.sum_bool, FiniteLaw.pointMass] <;> ring
  rw [score, one_mul, neg_sub, Real.exp_sub, Real.exp_log hc, Real.exp_log (hv s)]

def straight (v : FiniteLaw Bool) : FiniteLaw Bool :=
  ControlledMarkov.controlPosterior boolFairLaw 1
    (rowCost FiniteKernel.identity preference (FiniteKernel.identity.predictive v))

private theorem straight_mass (v : FiniteLaw Bool) (hv : ∀ s, 0 < v s) (s : Bool) :
    straight v s = (boolFairLaw s * (preference s / v s)) /
      ∑ i, boolFairLaw i * (preference i / v i) := by
  simp only [straight, FiniteKernel.predictive_identity, ControlledMarkov.controlPosterior,
    ControlledMarkov.boltzmannPosterior, ControlledMarkov.boltzmannWeight,
    ControlledMarkov.boltzmannPartition, perfect_weight v hv]

private theorem tilt_optimum : straight optimum = optimum := by
  apply FiniteLaw.ext_mass
  funext s
  rw [straight_mass optimum (by intro i; cases i <;> norm_num [optimum])]
  cases s <;> norm_num [boolFairLaw, preference, optimum, Fintype.sum_bool]

-- Direct substitution cycles, although a unique fixed point exists.
theorem direct_cycle : straight boolFairLaw = preference ∧ straight preference = boolFairLaw ∧
    preference ≠ boolFairLaw := by
  refine ⟨FiniteLaw.ext_mass ?_, FiniteLaw.ext_mass ?_, ?_⟩
  · funext s
    rw [straight_mass boolFairLaw (by intro i; norm_num [boolFairLaw])]
    cases s <;> norm_num [boolFairLaw, preference, Fintype.sum_bool]
  · funext s
    rw [straight_mass preference (by intro i; cases i <;> norm_num [preference])]
    cases s <;> norm_num [boolFairLaw, preference, Fintype.sum_bool]
  · intro h
    have := congrArg (fun w : FiniteLaw Bool => w false) h
    norm_num [preference, boolFairLaw] at this

-- The half step reaches the optimizer immediately for a perfect sensor.
example : GeneralizedInference.dampedStep boolFairLaw boolFairLaw
    FiniteKernel.identity preference = optimum := by
  let d := GeneralizedInference.dampedStep boolFairLaw boolFairLaw FiniteKernel.identity preference
  have hf (s : Bool) : 0 < boolFairLaw s := by norm_num [boolFairLaw]
  have hc (y : Bool) (_ : FiniteKernel.identity.predictive boolFairLaw y ≠ 0) :
      0 < preference y := by cases y <;> norm_num [preference]
  have prog := GeneralizedInference.damped_identity 0 optimum boolFairLaw boolFairLaw
    FiniteKernel.identity preference (fun s _ => hf s) (fun s _ => hf s) hc
  have loss : finiteKL optimum boolFairLaw - finiteKL (FiniteKernel.identity.predictive optimum)
      (FiniteKernel.identity.predictive boolFairLaw) =
        discarded optimum boolFairLaw FiniteKernel.identity :=
    finiteKL_gap_eq_posterior _ _ _ (fun s _ => hf s) _ _
  rw [FiniteKernel.predictive_identity, FiniteKernel.predictive_identity, sub_self] at loss
  have drop : 0 ≤ discarded d boolFairLaw FiniteKernel.identity := conditionalKL_nonneg _ _ _
  by_contra h
  linarith only [prog, loss, drop, finiteKL_nonneg optimum d,
    generalized_fixed_point_strict 0 optimum d boolFairLaw FiniteKernel.identity preference
      (fun s _ => hf s) hc tilt_optimum h]

example (past : ℝ) (b : FiniteLaw Bool) (h : b ≠ optimum) :
    generalized past optimum boolFairLaw FiniteKernel.identity preference <
      generalized past b boolFairLaw FiniteKernel.identity preference := by
  exact generalized_fixed_point_strict past optimum b boolFairLaw FiniteKernel.identity preference
    (fun s _ => by norm_num [boolFairLaw])
    (fun y _ => by cases y <;> norm_num [preference]) tilt_optimum h


-- Deleting one bit of state information reverses two policy scores.
-- A constant report of false is preferred to a true report by a factor two.
private def choice : GenerativeModel Bool Bool Bool :=
  { resetOrReveal boolFairLaw with preferences := ⟨
      fun i => if i then 1 / 3 else 2 / 3, by intro i; cases i <;> norm_num,
      by norm_num [Fintype.sum_bool]⟩ }

private theorem choice_support (a y : Bool) (_ : 0 < predictedOutcome choice a y) :
    0 < choice.preferences y := by
  cases y <;> norm_num [choice]

private theorem pooled_choice (a : Bool) (f : Bool → FiniteLaw Bool) :
    pooled choice a eraseBit f - expectedFreeEnergy choice a =
      entropy (predictedState choice a) := by
  let r := predictedState choice a
  let R := bayesReverse r eraseBit f
  have erased : mutualInformation (eraseBit.joint r) = 0 := by
    change adaptiveInformation [] r eraseBit = 0
    rw [eraseBit, adaptiveInformation_deterministic]
    apply (entropy_eq_zero_iff_pointMass _).mpr
    refine ⟨false, FiniteLaw.ext_mass ?_⟩
    funext y
    rw [FiniteKernel.predictive_mass]
    change (∑ i, r i * FiniteLaw.pointMass false y) = _
    rw [← Finset.sum_mul, r.sum_one, one_mul]
  rw [pooled_gap choice a eraseBit f (choice_support a)]
  change within (eraseBit.predictive r) R FiniteKernel.identity = _
  rw [within_identity]
  have h := information_eq_entropy_sub_posterior_mean r eraseBit R.row (bayesReverse_joint r eraseBit f)
  rw [erased] at h
  exact (sub_eq_zero.mp h.symm).symm

example (f : Bool → FiniteLaw Bool) :
    expectedFreeEnergy choice true < expectedFreeEnergy choice false ∧
    pooled choice false eraseBit f < pooled choice true eraseBit f := by
  have hf : predictedState choice false = FiniteLaw.pointMass false := by
    apply FiniteLaw.ext_mass
    funext i
    cases i <;> norm_num [choice, predictedState, resetOrReveal, FiniteKernel.predictive_mass,
      FiniteKernel.deterministic, fairBoolLaw, FiniteLaw.pointMass, Fintype.sum_bool]
  have ht : predictedState choice true = fairBoolLaw := by
    simp [predictedState, choice, resetOrReveal, FiniteKernel.predictive_identity]
  have ha (a : Bool) : ambiguity choice a = 0 :=
    (conditionalEntropy_eq_zero_iff_pointMass _ _).mpr fun x _ => ⟨x, rfl⟩
  have hb : entropy fairBoolLaw = Real.log 2 := by
    have h := repeatBit_first_information
    rw [FiniteKernel.identity, adaptiveInformation_deterministic] at h
    change entropy (FiniteKernel.identity.predictive fairBoolLaw) = _ at h
    rwa [FiniteKernel.predictive_identity] at h
  have hp : entropy (FiniteLaw.pointMass false) = 0 :=
    (entropy_eq_zero_iff_pointMass _).mpr ⟨false, rfl⟩
  have sensor (a : Bool) : predictedOutcome choice a = predictedState choice a :=
    FiniteKernel.predictive_identity _
  have fine : expectedFreeEnergy choice false - expectedFreeEnergy choice true =
      Real.log 2 / 2 := by
    simp only [expectedFreeEnergy, epistemicValue_eq_entropy_sub_ambiguity_sparse, ha,
      pragmaticCost, sensor, hf, ht, hb, hp]
    norm_num [crossEntropy, choice, fairBoolLaw, FiniteLaw.pointMass,
      Fintype.sum_bool, Real.log_div]
    ring
  have t := pooled_choice true f
  have u := pooled_choice false f
  rw [ht, hb] at t
  rw [hf, hp] at u
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor <;> linarith only [pos, t, u, fine]

-- A dormant policy need not have a feasible forecast or a uniquely
-- identifiable future law. Its state can change at no cost.
open FEP.GeneralizedInference

private theorem false_control (f : Bool → ℝ) :
    ControlledMarkov.controlPosterior (FiniteLaw.pointMass false) 1 f =
      FiniteLaw.pointMass false := by
  apply FiniteLaw.ext_mass
  funext i
  cases i <;> simp [ControlledMarkov.controlPosterior, ControlledMarkov.boltzmannPosterior,
    ControlledMarkov.boltzmannWeight, ControlledMarkov.boltzmannPartition,
    FiniteLaw.pointMass, Real.exp_ne_zero]

example :
    let p := FiniteLaw.pointMass false
    let r := fun i : Bool => FiniteLaw.pointMass i
    let x := fun _ : Bool => p
    let V := fun _ : Bool => (0 : ℝ)
    let v := policyTilt p V r FiniteKernel.identity p r
    x true ≠ r true ∧
      total p V r FiniteKernel.identity p v x = total p V r FiniteKernel.identity p v r := by
  intro p r x V v
  have only (i : Bool) (h : 0 < p i) : i = false := by
    cases i
    · rfl
    · norm_num [p, FiniteLaw.pointMass] at h
  have hw : ∀ i, v i ≠ 0 → 0 < p i := controlPosterior_relativeSupport p _ _
  constructor
  · intro h
    have bad := congrArg (fun u : FiniteLaw Bool => u true) h
    norm_num [x, r, p, FiniteLaw.pointMass] at bad
  refine (total_minimum p V r FiniteKernel.identity p v x r hw ?_ ?_ ?_).2.mpr
    ⟨rfl, fun i hi => by rw [only i hi]⟩
  · intro i hi s hs
    rw [only i (hw i hi)]
    exact lt_of_le_of_ne (p.nonneg s) hs.symm
  · intro i hi y hy
    rw [only i hi, FiniteKernel.predictive_identity] at hy
    exact lt_of_le_of_ne (p.nonneg y) hy.symm
  · intro i hi
    rw [only i hi]
    exact false_control _

-- With a common sensor, preferences and past, optimizing the state laws
-- can reverse the posterior mode. Policy false resets and true preserves.
def habit : FiniteLaw Bool where
  mass i := if i then 4 / 21 else 17 / 21
  nonneg i := by cases i <;> norm_num
  sum_one := by norm_num [Fintype.sum_bool]

def eitherLaw (w : FiniteLaw Bool) (i : Bool) : FiniteLaw Bool :=
  if i then w else FiniteLaw.pointMass false

def forecast := eitherLaw boolFairLaw
def solution := eitherLaw optimum
def pastZero (_ : Bool) : ℝ := 0

private theorem solution_fixed (i : Bool) (_ : 0 < habit i) :
    ControlledMarkov.controlPosterior (forecast i) 1
      (rowCost FiniteKernel.identity preference
        (FiniteKernel.identity.predictive (solution i))) = solution i := by
  cases i
  · exact false_control _
  · exact tilt_optimum

private theorem tilted_mass (u : FiniteLaw Bool) (k : ℝ) (hk : 0 < k)
    (hu : generalized 0 u boolFairLaw FiniteKernel.identity preference = -Real.log k) :
    policyTilt habit pastZero forecast FiniteKernel.identity preference (eitherLaw u) true =
      4 * k / (4 * k + 17 / 5) := by
  have zero (x : FiniteLaw Bool) : conditionalEntropy x FiniteKernel.identity = 0 :=
    (conditionalEntropy_eq_zero_iff_pointMass _ _).mpr fun i _ => ⟨i, rfl⟩
  have hr : generalized 0 (FiniteLaw.pointMass false) (FiniteLaw.pointMass false)
      FiniteKernel.identity preference = -Real.log (1 / 5) := by
    rw [generalized, finiteKL_self, predictiveCost, FiniteKernel.predictive_identity, zero,
      finiteKL_eq_crossEntropy_sub_entropy _ _ (by intro i; cases i <;> norm_num [preference]),
      (entropy_eq_zero_iff_pointMass _).mpr ⟨false, rfl⟩]
    norm_num [crossEntropy, Fintype.sum_bool, FiniteLaw.pointMass, preference]
  simp only [policyTilt, ControlledMarkov.controlPosterior, ControlledMarkov.boltzmannPosterior,
    ControlledMarkov.boltzmannPartition, ControlledMarkov.boltzmannWeight, Fintype.sum_bool,
    policyScore, pastZero, forecast, eitherLaw, Bool.false_eq_true, ↓reduceIte, hr, hu, one_mul,
    neg_neg, Real.exp_log hk, Real.exp_log (show (0 : ℝ) < 1/5 by norm_num), habit]
  field_simp

theorem tilt_change :
    policyTilt habit pastZero forecast FiniteKernel.identity preference forecast true =
      16 / 33 ∧
    policyTilt habit pastZero forecast FiniteKernel.identity preference solution true =
      18 / 35 := by
  have hc (i : Bool) : 0 < preference i := by cases i <;> norm_num [preference]
  constructor
  · refine (tilted_mass boolFairLaw (4/5) (by norm_num) ?_).trans (by norm_num)
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have hz : conditionalEntropy boolFairLaw FiniteKernel.identity = 0 :=
      (conditionalEntropy_eq_zero_iff_pointMass _ _).mpr fun i _ => ⟨i, rfl⟩
    rw [generalized, finiteKL_self, predictiveCost, FiniteKernel.predictive_identity, hz,
      finiteKL_eq_crossEntropy_sub_entropy _ _ hc]
    norm_num [crossEntropy, entropy, Real.negMulLog_eq_neg, Fintype.sum_bool, boolFairLaw,
      preference, Real.log_div, h4]
    ring
  · refine (tilted_mass optimum (9/10) (by norm_num) ?_).trans (by norm_num)
    have h := generalized_certificate 0 optimum boolFairLaw FiniteKernel.identity preference
      (FiniteKernel.identity.predictive optimum) (fun s _ => by norm_num [boolFairLaw])
      (fun i _ => hc i) (fun y hy => lt_of_le_of_ne
        ((FiniteKernel.identity.predictive optimum).nonneg y) hy.symm)
    have fixed := tilt_optimum
    unfold straight at fixed
    rw [fixed, finiteKL_self, finiteKL_self, zero_sub, add_zero, add_zero] at h
    rw [h, FiniteKernel.predictive_identity]
    have ho (i : Bool) : 0 < optimum i := by cases i <;> norm_num [optimum]
    simp only [efeControlPartition, ControlledMarkov.boltzmannPartition,
      ControlledMarkov.boltzmannWeight, perfect_weight optimum ho]
    norm_num [Fintype.sum_bool, boolFairLaw, preference, optimum]

-- The larger probability in the preceding example is at a joint optimum.
theorem joint_optimum (w : FiniteLaw Bool) (x : Bool → FiniteLaw Bool)
    (hx : ∀ i, w i ≠ 0 → ∀ s, x i s ≠ 0 → 0 < forecast i s) :
    let v := policyTilt habit pastZero forecast FiniteKernel.identity preference solution
    total habit pastZero forecast FiniteKernel.identity preference v solution ≤
      total habit pastZero forecast FiniteKernel.identity preference w x := by
  exact (total_minimum habit pastZero forecast FiniteKernel.identity preference w x solution
    (by intro i _; cases i <;> norm_num [habit]) hx
    (by intro _ _ y _; cases y <;> norm_num [preference]) solution_fixed).1

end OntologyControls

end
