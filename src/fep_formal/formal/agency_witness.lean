module
public import FepSketches.inventory_control
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section

/-!
# Closed examples of sensing, control and trade

Matched to the finite examples in tests/test_jet_control.py. The two
latent states are trajectories with velocity +1 and -1. There is no
fitting or execution of external data here.
-/
namespace FEP.AgencyWitness

open FEP.ActiveInference FEP.ControlledMarkov FEP.PacketFusion
  FEP.Intervention FEP.AdaptiveValue FEP.InventoryControl Polynomial

noncomputable section

def path (b : Bool) : ℝ[X] := if b then C 100 + X else C 100 - X

def position : Packet Bool :=
  sensor path 0 1 4 (by norm_num) (fun z => if 100 < z then 3/4 else 1/4)
    (fun z => by split <;> constructor <;> norm_num)

def velocity : Packet Bool :=
  sensor path 1 2 2 le_rfl (fun z => if 0 < z then 2/3 else 1/3)
    (fun z => by split <;> constructor <;> norm_num)

theorem position_score (b : Bool) : position.score b = if b then 3/4 else 1/4 := by
  cases b <;> norm_num [position, sensor, path, JetTransport.coord, JetTransport.advance,
    Polynomial.taylor_coeff_zero]

theorem velocity_score (b : Bool) : velocity.score b = if b then 2/3 else 1/3 := by
  cases b <;> norm_num [velocity, sensor, path, JetTransport.coord, JetTransport.advance,
    Polynomial.taylor_coeff_one]

def reports : List (Packet Bool) := [position, velocity]

theorem report_weights (b : Bool) :
    weight 2 reports b = (if b then 2/3 else 1/3) ∧
    weight 4 reports b = (if b then 1/2 else 1/12) := by
  have hp : position.arrived = 4 := rfl
  have hv : velocity.arrived = 2 := rfl
  cases b <;> norm_num [weight, reports, factor, hp, hv, position_score, velocity_score]

theorem evidence_pair :
    evidence fairBoolLaw 2 reports = 1/2 ∧ evidence fairBoolLaw 4 reports = 7/24 := by
  norm_num [evidence, TemporalInference.smoothingNormalizer, Fintype.sum_bool,
    fairBoolLaw, fun b => (report_weights b).1, fun b => (report_weights b).2]

theorem late_belief :
    ∃ (h : 0 < evidence fairBoolLaw 2 reports) (k : 0 < evidence fairBoolLaw 4 reports),
      fuse fairBoolLaw 2 reports h true = 2/3 ∧
      fuse fairBoolLaw 4 reports k true = 6/7 := by
  refine ⟨by rw [evidence_pair.1]; norm_num, by rw [evidence_pair.2]; norm_num, ?_⟩
  rw [fuse_mass, fuse_mass, evidence_pair.1, evidence_pair.2,
    (report_weights true).1, (report_weights true).2]
  norm_num [fairBoolLaw]

/-- The same observation counted twice is not two independent measurements. -/
theorem duplicate_overconfidence :
    ∃ (h : 0 < evidence fairBoolLaw 4 [position])
      (k : 0 < evidence fairBoolLaw 4 [position, position]),
      fuse fairBoolLaw 4 [position] h true = 3/4 ∧
      fuse fairBoolLaw 4 [position, position] k true = 9/10 := by
  have hp : position.arrived = 4 := rfl
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [fuse_mass, evidence, TemporalInference.smoothingNormalizer, fairBoolLaw,
      Fintype.sum_bool, weight, factor, hp, position_score]

def brake (q : ℝ) (m : Motion) : ℝ := -q * m.velocity^2

def atTime (t : ℝ) (b : Bool) : Motion :=
  Motion.advance ⟨100, if b then 1 else -1, 0⟩ t

def tradeCost (t w : ℝ) (b : Bool) (q : ℝ) : ℝ :=
  trade (atTime t b) 1 2 (1/4) 0 w brake q

theorem trade_line (p : FiniteLaw Bool) (t w : ℝ) :
    cost p (tradeCost t w) 1 = 9/4 - 4*p true + 2*w := by
  have h := p.sum_one
  rw [Fintype.sum_bool] at h
  unfold cost
  rw [Fintype.sum_bool, show p false = 1-p true by linarith]
  norm_num [tradeCost, trade, atTime, Motion.advance, brake, quote, pnl, downside, mix]
  ring

/-- The delayed packet changes which impact levels make the unit position
weakly preferable to flat. Both thresholds include ties. -/
theorem learning_switch (w : ℝ) :
    ∃ (h : 0 < evidence fairBoolLaw 2 reports) (k : 0 < evidence fairBoolLaw 4 reports),
      (cost (fuse fairBoolLaw 2 reports h) (tradeCost 2 w) 1 ≤ 0 ↔ w ≤ 5/24) ∧
      (cost (fuse fairBoolLaw 4 reports k) (tradeCost 4 w) 1 ≤ 0 ↔ w ≤ 33/56) := by
  obtain ⟨h,k,h1,h2⟩ := late_belief
  refine ⟨h,k,?_⟩
  rw [trade_line, trade_line, h1, h2]
  constructor <;> constructor <;> intro hw <;> linarith

theorem single_report_switch (w : ℝ) :
    ∃ h : 0 < evidence fairBoolLaw 4 [position],
      (cost (fuse fairBoolLaw 4 [position] h) (tradeCost 4 w) 1 ≤ 0 ↔ w ≤ 3/8) := by
  obtain ⟨h, _, h1, _⟩ := duplicate_overconfidence
  refine ⟨h,?_⟩
  rw [trade_line, h1]
  constructor <;> intro hw <;> linarith

def impulse (m : Motion) (dt q : ℝ) : Motion :=
  { m.advance dt with acceleration := brake q (m.advance dt) }

/-- Commands are evaluated in execution order, with fresh velocity. -/
theorem delayed_reversal :
    (impulse (impulse (atTime 0 true) 1 3) 1 1).advance 1 =
      (⟨193/2, -6, -4⟩ : Motion) := by
  norm_num [impulse, atTime, brake, Motion.advance]

theorem rare_report :
    ratio 0 1 (1/1000) 1 (1/1000) = 1000/1999 := by
  norm_num [ratio, mix]

theorem trajectory_consistency (t : ℝ) (b : Bool) :
    (atTime t b).position = JetTransport.coord (JetTransport.advance (path b) t) 0 ∧
    (atTime t b).velocity = JetTransport.coord (JetTransport.advance (path b) t) 1 := by
  cases b <;> simp [atTime, Motion.advance, path, JetTransport.coord, JetTransport.advance]
  ring

theorem downside_cancels :
    ∃ h : 0 < evidence fairBoolLaw 4 [position],
      cost (fuse fairBoolLaw 4 [position] h)
        (fun b => trade (atTime 4 b) 1 2 0 1 0 brake) 1 = 0 := by
  obtain ⟨h, _, ht, _⟩ := duplicate_overconfidence
  have hs := (fuse fairBoolLaw 4 [position] h).sum_one
  rw [Fintype.sum_bool, ht] at hs
  refine ⟨h,?_⟩
  rw [cost, Fintype.sum_bool, ht,
    show fuse fairBoolLaw 4 [position] h false = 1/4 by linarith]
  norm_num [trade, atTime, Motion.advance, mix, downside, pnl]

theorem binary_best (f : Bool → ℝ) : best f = min (f true) (f false) := by
  refine le_antisymm (le_min (finiteArgmin_le _ _) (finiteArgmin_le _ _)) ?_
  unfold best
  cases finiteArgmin f
  · exact min_le_right _ _
  · exact min_le_left _ _

/-- The same binary observation and action sets serve both comparisons. -/
theorem perfect_gain (c : Bool → Bool → ℝ) :
    gain fairBoolLaw boolObservationKernel c =
      min (c true true/2 + c false true/2) (c true false/2 + c false false/2) -
        (min (c true true/2) (c true false/2) + min (c false true/2) (c false false/2)) := by
  simp only [gain, AdaptiveValue.risk, binary_best, cost, row, Fintype.sum_bool,
    boolObservationKernel, FiniteKernel.identity, FiniteKernel.deterministic, fairBoolLaw]
  norm_num [div_eq_mul_inv, mul_comm]

/-- A tracking action has no cost when the gate stays shut. -/
theorem tracking_value (w : ℝ) (hw : 0 ≤ w) :
    gain fairBoolLaw boolObservationKernel
      (fun x a => mix 0 (boolMismatchCost x a) w) = w/2 := by
  rw [gain_scales fairBoolLaw boolObservationKernel (fun _ => 0) boolMismatchCost w hw,
    perfect_gain]
  norm_num [boolMismatchCost]
  ring

def exposureCost (w : ℝ) (x a : Bool) : ℝ :=
  tradeCost 0 w x (if a then 1 else 0)

/-- For the same sensor, mandatory adverse impact reduces the value of
learning the sign. The flat option eliminates that value at w = 7/8.
A trader with optional impact could always decline it. -/
theorem exposure_value (w : ℝ) (hw : 0 ≤ w) :
    gain fairBoolLaw boolObservationKernel (exposureCost w) = max (7/8 - w) 0 := by
  have hu : exposureCost w true true = -7/4+2*w := by
    norm_num [exposureCost, tradeCost, trade, atTime, Motion.advance, brake, quote,
      pnl, downside, mix]
    ring
  have hd : exposureCost w false true = 9/4+2*w := by
    norm_num [exposureCost, tradeCost, trade, atTime, Motion.advance, brake, quote,
      pnl, downside, mix]
    ring
  have hz (x : Bool) : exposureCost w x false = 0 := trade_flat _ _ _ _ _ _ _
  rw [perfect_gain, hu, hd, hz, hz, zero_div, add_zero,
    min_eq_right (by linarith : 0 ≤ (-7/4+2*w)/2 + (9/4+2*w)/2),
    min_eq_right (by linarith : 0 ≤ (9/4+2*w)/2)]
  by_cases h : w ≤ 7/8
  · rw [min_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    ring

namespace Deadline

open FEP.PolicyTrees FEP.EFEPolicy FEP.AdaptiveValue.Dynamic FEP.VariationalDuality

/-- A paid request returns a usable bit with probability p. An idle
instrument never delivers. At the last stage only the flag matters.
In the informed state action true means following the report. -/
def delivery (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) : FiniteLaw Bool where
  mass o := if o then p else 1 - p
  nonneg o := by cases o <;> simp [h₀, h₁]
  sum_one := by simp

def task (p w c : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) : PolicyTreeModel Bool Bool Bool where
  observationLaw _ a :=
    if a then delivery p h₀ h₁ else delivery 0 le_rfl zero_le_one
  update _ _ o := o
  stageCost i b a :=
    if i = 0 then (if b then (if a then 0 else w) else w/2)
    else if a then c else 0

def fair : Rule Bool Bool := fun _ _ => fairBoolLaw

def premium (γ w : ℝ) : ℝ := γ⁻¹ * Real.log (Real.cosh (γ*w/2))

def logOdds (q : FiniteLaw Bool) : ℝ := Real.log (q true) - Real.log (q false)

theorem odds_cost (γ : ℝ) (f : Bool → ℝ) :
    logOdds (controlPosterior fairBoolLaw γ f) = γ * (f false - f true) := by
  have hp : ∀ a, 0 < fairBoolLaw a := fun _ => by norm_num [fairBoolLaw]
  rw [logOdds, controlPosterior, log_boltzmannPosterior _ _ _ (hp true),
    log_boltzmannPosterior _ _ _ (hp false)]
  simp only [fairBoolLaw]
  ring

theorem prefers_iff (γ : ℝ) (hγ : 0 < γ) (f : Bool → ℝ) :
    1/2 < controlPosterior fairBoolLaw γ f true ↔ f true < f false := by
  let q := controlPosterior fairBoolLaw γ f
  have hp : ∀ a, 0 < q a := fun a =>
    (boltzmannPosterior_pos_iff _ _ _).mpr (by norm_num [fairBoolLaw])
  have hs := q.sum_one
  rw [Fintype.sum_bool] at hs
  calc
    1/2 < q true ↔ q false < q true := by constructor <;> intro h <;> linarith
    _ ↔ 0 < logOdds q := by rw [logOdds, sub_pos, Real.log_lt_log_iff (hp false) (hp true)]
    _ ↔ _ := by rw [odds_cost, mul_pos_iff_of_pos_left hγ, sub_pos]

theorem premium_bounds (γ w : ℝ) (hγ : 0 < γ) (hw : 0 < w) :
    0 < premium γ w ∧ premium γ w < w/2 := by
  let z := γ*w/2
  have hz : 0 < z := by unfold z; positivity
  have he : 1 < Real.exp z := Real.one_lt_exp_iff.mpr hz
  have he' : 1 < Real.cosh z := by
    rw [Real.cosh_eq, Real.exp_neg]
    have hx := sq_pos_of_pos (sub_pos.mpr he)
    field_simp
    linarith
  have hl : Real.cosh z < Real.exp z := by
    rw [Real.cosh_eq]
    linarith [Real.exp_lt_exp.mpr (show -z < z by linarith)]
  refine ⟨mul_pos (inv_pos.mpr hγ) (Real.log_pos he'), ?_⟩
  rw [premium, inv_mul_lt_iff₀ hγ, Real.log_lt_iff_lt_exp (by linarith : 0 < Real.cosh z),
    ← mul_div_assoc]
  exact hl

theorem premium_zero (γ : ℝ) : premium γ 0 = 0 := by simp [premium]

/-- Uniform small-effect control and a finite-precision correction
to the hard decision value. -/
theorem premium_envelope (γ w : ℝ) (hγ : 0 < γ) :
    w/2 - γ⁻¹ * Real.log 2 ≤ premium γ w ∧ premium γ w ≤ γ * w^2 / 8 := by
  let z := γ*w/2
  have hu := (Real.log_le_iff_le_exp (Real.cosh_pos z)).mpr (Real.cosh_le_exp_half_sq z)
  have hl : Real.exp z / 2 ≤ Real.cosh z := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-z)]
  have hl' := Real.log_le_log (by positivity) hl
  rw [Real.log_div (Real.exp_pos z).ne' (by norm_num), Real.log_exp] at hl'
  unfold premium
  unfold z at hu hl'
  constructor
  · field_simp
    rw [mul_comm w γ]
    linarith
  · field_simp
    linarith

def slope (γ w : ℝ) : ℝ := Real.sinh (γ*w/2) / (2 * Real.cosh (γ*w/2))

theorem premium_derivative (γ w : ℝ) (hγ : γ ≠ 0) :
    HasDerivAt (premium γ) (slope γ w) w := by
  have hd := ((hasDerivAt_id' w).const_mul γ).div_const 2
  have hc := (Real.hasDerivAt_cosh (γ*w/2)).comp w hd
  have hl := (hc.log (Real.cosh_pos _).ne').const_mul γ⁻¹
  unfold premium slope
  convert hl using 1
  · rfl
  · simp only [Function.comp_apply]
    field_simp

theorem origin_response (γ : ℝ) (hγ : γ ≠ 0) :
    deriv (premium γ) 0 = 0 ∧ deriv (deriv (premium γ)) 0 = γ/4 := by
  have he : deriv (premium γ) = slope γ :=
    funext fun w => (premium_derivative γ w hγ).deriv
  rw [he]
  have hd := ((hasDerivAt_id' (0 : ℝ)).const_mul γ).div_const 2
  have hs := (Real.hasDerivAt_sinh (γ*0/2)).comp 0 hd
  have hc := ((Real.hasDerivAt_cosh (γ*0/2)).comp 0 hd).const_mul 2
  have h := (hs.div hc (by simp)).deriv
  constructor
  · simp [slope]
  · unfold slope
    convert h using 1
    · rfl
    · simp
      ring

variable (p w c γ : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1)

theorem blind_value (hγ : γ ≠ 0) :
    value (task p w c h₀ h₁) fair γ 1 false = w/2 := by
  rw [value, efeControlObjective_optimizer_value _ _ hγ]
  simp [efeControlPartition, boltzmannPartition, boltzmannWeight,
    backup, nextValue, expectation, value, task, fair, fairBoolLaw]
  ring_nf
  field_simp

theorem informed_value (hγ : γ ≠ 0) :
    value (task p w c h₀ h₁) fair γ 1 true = w/2 - premium γ w := by
  rw [value, efeControlObjective_optimizer_value _ _ hγ]
  have hc : 1/2 + 1/2 * Real.exp (-(γ*w)) =
      Real.exp (-(γ*w/2)) * Real.cosh (γ*w/2) := by
    rw [Real.cosh_eq, ← mul_div_assoc, mul_add, ← Real.exp_add, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, show -(γ*w/2) + -(γ*w/2) = -(γ*w) by ring]
    ring
  simp [efeControlPartition, boltzmannPartition, boltzmannWeight,
    backup, nextValue, expectation, value, task, fair, fairBoolLaw]
  simp only [one_div] at hc
  rw [hc, Real.log_mul (Real.exp_pos _).ne' (Real.cosh_pos _).ne', Real.log_exp, premium]
  field_simp
  ring

theorem request_gap (hγ : γ ≠ 0) :
    let m := task p w c h₀ h₁
    let f := backup m 1 (value m fair γ 1) false
    f false - f true = p * premium γ w - c := by
  dsimp only
  unfold backup nextValue expectation
  rw [Fintype.sum_bool, Fintype.sum_bool]
  change 0 + (0 * _ + (1 - 0) * value (task p w c h₀ h₁) fair γ 1 false) -
    (c + (p * value (task p w c h₀ h₁) fair γ 1 true +
      (1 - p) * value (task p w c h₀ h₁) fair γ 1 false)) = _
  rw [blind_value _ _ _ _ _ _ hγ, informed_value _ _ _ _ _ _ hγ]
  ring

theorem request_odds (hγ : γ ≠ 0) :
    logOdds (optimal (task p w c h₀ h₁) fair γ 1 false) =
      γ * (p * premium γ w - c) := by
  rw [optimal, fair, odds_cost]
  exact congrArg (γ * ·) (request_gap _ _ _ _ _ _ hγ)

theorem threshold (hγ : 0 < γ) :
    1/2 < optimal (task p w c h₀ h₁) fair γ 1 false true ↔ c < p * premium γ w := by
  rw [optimal, fair, prefers_iff _ hγ, ← sub_pos, request_gap _ _ _ _ _ _ hγ.ne', sub_pos]

/-- Strict reversal for every positive delivery chance and effective loss. -/
theorem reversal (hp : 0 < p) (hp' : p ≤ 1) (hw : 0 < w) (hγ : 0 < γ) :
    ∃ fee : ℝ, 0 < fee ∧
      let m := task p w fee hp.le hp'
      logOdds (controlPosterior fairBoolLaw γ (m.stageCost 1 false)) < 0 ∧
        0 < logOdds (optimal m fair γ 1 false) := by
  have hv := mul_pos hp (premium_bounds γ w hγ hw).1
  refine ⟨p * premium γ w / 2, half_pos hv, ?_⟩
  dsimp only
  rw [odds_cost, request_odds _ _ _ _ _ _ hγ.ne']
  exact ⟨mul_neg_of_pos_of_neg hγ (sub_neg.mpr (half_pos hv)),
    mul_pos hγ (by linarith)⟩

/-- The two delayed packets tilt the odds of the unit position against
flat by a fixed amount at every impact, under a fair reference. -/
def tradeRule (γ w t : ℝ) (q : FiniteLaw Bool) : FiniteLaw Bool :=
  controlPosterior fairBoolLaw γ fun a => if a then cost q (tradeCost t w) 1 else 0

theorem late_trade_odds :
    ∃ (h : 0 < evidence fairBoolLaw 2 reports) (k : 0 < evidence fairBoolLaw 4 reports),
      logOdds (tradeRule γ w 4 (fuse fairBoolLaw 4 reports k)) -
      logOdds (tradeRule γ w 2 (fuse fairBoolLaw 2 reports h)) = 16*γ/21 := by
  obtain ⟨h, k, h₁, h₂⟩ := late_belief
  refine ⟨h, k, ?_⟩
  simp only [tradeRule, odds_cost, trade_line, h₁, h₂, ite_true, Bool.false_eq_true, ite_false]
  ring

end Deadline

end

end FEP.AgencyWitness
