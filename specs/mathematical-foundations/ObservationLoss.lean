import FepSketches.decision_risk
import FepSketches.active_inference
import FepSketches.path_thermodynamics
import FepSketches.information_geometry

/-!
# Information lost by reporting

The same finite reporting channel can be applied to two hypotheses, two
aligned path laws, or the outcomes and preferences of a generative model.
A separate quadratic identity works on scores of those same channels.
-/

open FEP FEP.FiniteInformation FEP.DecisionRisk FEP.ActiveInference
  FEP.PathThermodynamics

namespace ObservationLoss
noncomputable section

variable {X Y Z A : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A]

/-- Expected disagreement of the two reverse channels. Fallback rows at
unused observations have zero weight under relative support. -/
def lost (p q : FiniteLaw X) (K : FiniteKernel X Y) : ℝ :=
  conditionalKL (K.predictive p) (bayesReverse p K (fun _ => p))
    (bayesReverse q K (fun _ => q))

def Supports (p q : FiniteLaw X) : Prop := ∀ x, p x ≠ 0 → 0 < q x

theorem lost_nonneg (p q : FiniteLaw X) (K : FiniteKernel X Y) :
    0 ≤ lost p q K := conditionalKL_nonneg _ _ _

theorem balance (p q : FiniteLaw X) (K : FiniteKernel X Y) (h : Supports p q) :
    finiteKL p q = finiteKL (K.predictive p) (K.predictive q) + lost p q K := by
  unfold lost
  rw [← finiteKL_gap_eq_posterior p q K h]
  ring

/-- The two stages need not have strictly positive rows. -/
theorem cascade (p q : FiniteLaw X) (K : FiniteKernel X Y) (G : FiniteKernel Y Z)
    (h : Supports p q) :
    lost p q (G.comp K) = lost p q K + lost (K.predictive p) (K.predictive q) G := by
  have a := balance p q (G.comp K) h
  rw [FiniteKernel.predictive_comp, FiniteKernel.predictive_comp] at a
  linarith [balance p q K h, balance _ _ G (predictive_relativeSupport p q K h)]

def Reconstructs (p q : FiniteLaw X) (K : FiniteKernel X Y) : Prop :=
  ∃ R : FiniteKernel Y X, R.predictive (K.predictive p) = p ∧
    R.predictive (K.predictive q) = q

theorem zero_iff (p q : FiniteLaw X) (K : FiniteKernel X Y) (h : Supports p q) :
    lost p q K = 0 ↔ Reconstructs p q K := by
  unfold Reconstructs
  rw [← finiteKL_eq_iff_common_reverse p q K h]
  constructor <;> intro hz <;> linarith [balance p q K h]

/-- Joint recoverability of two input laws through a cascade is equivalent
to joint recoverability at every stage, for the appropriate input laws. -/
theorem cascade_recovery (p q : FiniteLaw X) (K : FiniteKernel X Y)
    (G : FiniteKernel Y Z) (h : Supports p q) :
    Reconstructs p q (G.comp K) ↔
      Reconstructs p q K ∧ Reconstructs (K.predictive p) (K.predictive q) G := by
  rw [← zero_iff p q _ h, ← zero_iff p q K h,
    ← zero_iff _ _ G (predictive_relativeSupport p q K h), cascade p q K G h]
  exact add_eq_zero_iff_of_nonneg (lost_nonneg _ _ _) (lost_nonneg _ _ _)

/-- A change of hidden coordinates invisible to a sensor can erase all
evidence, even for a randomized sensor. -/
theorem hidden_symmetry (p q : FiniteLaw X) (K : FiniteKernel X Y) (e : X ≃ X)
    (hp : ∀ x, q (e x) = p x) (hk : ∀ x y, K (e x) y = K x y) :
    K.predictive p = K.predictive q := by
  apply FiniteLaw.ext_mass
  funext y
  simp only [FiniteKernel.predictive_mass]
  rw [← Equiv.sum_comp e (fun x => q x * K x y)]
  simp only [hp, hk]

/-- This compares the forward and aligned reverse experiments at the
same sensor. The physical reversal must be specified separately. -/
theorem hidden_path_loss (P : FinitePathProtocol X) (K : FiniteKernel X Y)
    (h : Supports P.forward P.reverseAligned) (e : X ≃ X)
    (hp : ∀ x, P.reverseAligned (e x) = P.forward x)
    (hk : ∀ x y, K (e x) y = K x y) :
    entropyProduction P = lost P.forward P.reverseAligned K := by
  unfold entropyProduction
  rw [balance _ _ K h, hidden_symmetry _ _ K e hp hk, finiteKL_self, zero_add]

/-- Preferences live on the same reported alphabet as outcomes. -/
def report (M : GenerativeModel A X Y) (G : FiniteKernel Y Z) :
    GenerativeModel A X Z where
  initialState := M.initialState
  transition := M.transition
  policyPrior := M.policyPrior
  likelihood := G.comp M.likelihood
  preferences := G.predictive M.preferences

theorem risk_balance (M : GenerativeModel A X Y) (G : FiniteKernel Y Z)
    (a : A) (h : Supports (predictedOutcome M a) M.preferences) :
    risk M a = risk (report M G) a + lost (predictedOutcome M a) M.preferences G := by
  have he : predictedOutcome (report M G) a = G.predictive (predictedOutcome M a) :=
    FiniteKernel.predictive_comp _ _ _
  unfold risk
  rw [he]
  exact balance _ _ _ h

/-- Risk always contracts. The ambiguity correction may have either sign. -/
def shift (M : GenerativeModel A X Y) (G : FiniteKernel Y Z) (a : A) : ℝ :=
  ambiguity (report M G) a - ambiguity M a - lost (predictedOutcome M a) M.preferences G

theorem efe_balance (M : GenerativeModel A X Y) (G : FiniteKernel Y Z)
    (a : A) (h : FullSupport M) (k : FullSupport (report M G)) :
    expectedFreeEnergy (report M G) a = expectedFreeEnergy M a + shift M G a := by
  rw [expectedFreeEnergy_eq_risk_add_ambiguity _ _ k,
    expectedFreeEnergy_eq_risk_add_ambiguity _ _ h,
    risk_balance M G a (fun y _ => h.preference_pos y)]
  unfold shift
  ring

/-- Compare best scores by their signed margin. Equality at the threshold
is a tie, including when the initial comparison was strict. -/
theorem reported_choice_iff (M : GenerativeModel A X Y) (G : FiniteKernel Y Z)
    (a b : A) (h : FullSupport M) (k : FullSupport (report M G)) :
    expectedFreeEnergy (report M G) b < expectedFreeEnergy (report M G) a ↔
      expectedFreeEnergy M b - expectedFreeEnergy M a < shift M G a - shift M G b := by
  rw [efe_balance M G a h k, efe_balance M G b h k]
  constructor <;> intro he <;> linarith

/-- The epistemic term is preserved precisely when a single decoder
recovers the original experiment on all occupied states. -/
theorem epistemic_preserved (M : GenerativeModel A X Y) (G : FiniteKernel Y Z)
    (a : A) :
    epistemicValue M a = epistemicValue (report M G) a ↔
      ∃ R, RecoversExperiment (predictedState M a) M.likelihood G R :=
  mutualInformation_eq_iff_recovery _ _ _

open FEP.InformationGeometry

/-- Posterior mean of a directional score. A null observation uses the
input law as a fallback. Only its weighted mean enters the results. -/
def projected (p : FiniteLaw X) (K : FiniteKernel X Y) (s : X → ℝ) (y : Y) : ℝ :=
  ∑ x, bayesReverse p K (fun _ => p) y x * s x

theorem projected_mass (p : FiniteLaw X) (K : FiniteKernel X Y) (s : X → ℝ) (y : Y) :
    K.predictive p y * projected p K s y = ∑ x, p x * K x y * s x := by
  unfold projected
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [← mul_assoc, bayesReverse_joint]

/-- A posterior mean after a cascade equals the iterated conditional mean
on every occupied output. No equality of arbitrary null rows is required. -/
theorem projected_cascade (p : FiniteLaw X) (K : FiniteKernel X Y)
    (G : FiniteKernel Y Z) (s : X → ℝ) (z : Z)
    (hz : 0 < (G.comp K).predictive p z) :
    projected p (G.comp K) s z =
      projected (K.predictive p) G (projected p K s) z := by
  apply mul_left_cancel₀ hz.ne'
  rw [projected_mass, FiniteKernel.predictive_comp, projected_mass]
  simp only [FiniteKernel.comp, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_right_comm (K.predictive p y) (G y z), projected_mass, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by ring

def energy (p : FiniteLaw X) (s : X → ℝ) : ℝ := ∑ x, p x * (s x)^2

def residual (p : FiniteLaw X) (K : FiniteKernel X Y) (s : X → ℝ) : ℝ :=
  ∑ y, ∑ x, p x * K x y * (s x - projected p K s y)^2

theorem residual_nonneg (p : FiniteLaw X) (K : FiniteKernel X Y) (s : X → ℝ) :
    0 ≤ residual p K s :=
  Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun x _ =>
    mul_nonneg (mul_nonneg (p.nonneg x) (K.nonneg x y)) (sq_nonneg _)

private theorem row_energy (p : FiniteLaw X) (K : FiniteKernel X Y)
    (s : X → ℝ) (y : Y) :
    (∑ x, p x * K x y * (s x)^2) = K.predictive p y * (projected p K s y)^2 +
      ∑ x, p x * K x y * (s x - projected p K s y)^2 := by
  let t := projected p K s y
  have cross : (∑ x, p x * K x y * (s x - t)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, ← projected_mass]
    exact sub_self _
  have first : K.predictive p y * t^2 = ∑ x, p x * K x y * t^2 := by
    rw [FiniteKernel.predictive_mass, Finset.sum_mul]
  change _ = K.predictive p y * t^2 + ∑ x, p x * K x y * (s x - t)^2
  rw [first, ← Finset.sum_add_distrib]
  calc
    _ = (∑ x, ((p x * K x y * t^2 + p x * K x y * (s x - t)^2) +
        p x * K x y * (s x - t) * (2*t))) := Finset.sum_congr rfl fun x _ => by ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, cross, zero_mul, add_zero]

theorem energy_balance (p : FiniteLaw X) (K : FiniteKernel X Y) (s : X → ℝ) :
    energy p s = energy (K.predictive p) (projected p K s) + residual p K s := by
  unfold energy residual
  rw [← Finset.sum_add_distrib]
  simp_rw [← row_energy]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, K.sum_one, mul_one]

/-- The metric loss in a given direction is a squared prediction error
computed under the original joint law. -/
theorem fisher_balance {d : ℕ} (M : ScoreModel X d) (v : Fin d → ℝ)
    (K : FiniteKernel X Y) :
    fisherMetric M v v = energy (K.predictive M.law) (projected M.law K (scorePairing M v)) +
      residual M.law K (scorePairing M v) := by
  rw [← energy_balance]
  simp only [energy, fisherMetric, sq, mul_assoc]

theorem residual_zero_iff (p : FiniteLaw X) (K : FiniteKernel X Y) (s : X → ℝ) :
    residual p K s = 0 ↔ ∀ x y, 0 < p x * K x y → s x = projected p K s y := by
  have hn (y : Y) (x : X) : 0 ≤ p x * K x y * (s x - projected p K s y)^2 :=
    mul_nonneg (mul_nonneg (p.nonneg x) (K.nonneg x y)) (sq_nonneg _)
  constructor
  · intro h x y hxy
    have row := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ =>
      Finset.sum_nonneg (fun i _ => hn z i))).mp h y (Finset.mem_univ y)
    have cell := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn y i)).mp row x
      (Finset.mem_univ x)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp cell).resolve_left hxy.ne'))
  · intro h
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun x _ => ?_
    rcases (mul_nonneg (p.nonneg x) (K.nonneg x y)).eq_or_lt with hz | hz
    · rw [← hz, zero_mul]
    simp [h x y hz]

/-- A finite likelihood ratio. When the denominator is zero, relative
support also forces the numerator to be zero. -/
def ratio (p q : FiniteLaw X) (x : X) : ℝ := p x / q x

theorem ratio_mass (p q : FiniteLaw X) (h : Supports p q) (x : X) :
    q x * ratio p q x = p x := by
  unfold ratio
  by_cases hx : p x = 0
  · simp [hx]
  exact mul_div_cancel₀ _ (h x hx).ne'

theorem projected_ratio (p q : FiniteLaw X) (K : FiniteKernel X Y)
    (h : Supports p q) (y : Y) :
    K.predictive q y * projected q K (ratio p q) y = K.predictive p y := by
  rw [projected_mass, FiniteKernel.predictive_mass]
  exact Finset.sum_congr rfl fun x _ => by rw [mul_right_comm, ratio_mass p q h]

/-- The missing KL and the missing quadratic information vanish together
for the likelihood ratio. The two losses need not be numerically equal. -/
theorem kl_zero_iff_quadratic (p q : FiniteLaw X) (K : FiniteKernel X Y)
    (h : Supports p q) :
    lost p q K = 0 ↔ residual q K (ratio p q) = 0 := by
  rw [residual_zero_iff, lost, conditionalKL_zero_iff_on_support]
  let P := bayesReverse p K (fun _ => p)
  let Q := bayesReverse q K (fun _ => q)
  let t := projected q K (ratio p q)
  have hp (x : X) (y : Y) :
      K.predictive p y * P y x = q x * K x y * ratio p q x := by
    rw [mul_right_comm (q x), ratio_mass p q h]
    exact bayesReverse_joint _ _ _ _ _
  have hq (x : X) (y : Y) :
      K.predictive p y * Q y x = q x * K x y * t y := by
    rw [← projected_ratio p q K h, mul_right_comm]
    unfold Q t
    rw [bayesReverse_joint]
  constructor
  · intro he x y hxy
    apply mul_left_cancel₀ hxy.ne'
    change _ = _ * t y
    rw [← hp, ← hq]
    rcases (K.predictive p).nonneg y |>.eq_or_lt with hy | hy
    · rw [← hy, zero_mul, zero_mul]
    have e : P.row y = Q.row y := he y hy
    exact congrArg (fun r : FiniteLaw X => K.predictive p y * r x) e
  · intro he y hy
    apply FiniteLaw.ext_mass
    funext x
    change P y x = Q y x
    apply mul_left_cancel₀ hy.ne'
    rw [hp, hq]
    rcases (mul_nonneg (q.nonneg x) (K.nonneg x y)).eq_or_lt with hz | hz
    · rw [← hz, zero_mul, zero_mul]
    rw [he x y hz]

/-- Centering the ratio gives the directional score of the mixture
q + u (p - q) at u = 0 on the support of q. -/
def mixtureScore (p q : FiniteLaw X) (h : Supports p q) : ScoreModel X 1 where
  law := q
  score x _ := ratio p q x - 1
  centered _ := by
    simp_rw [mul_sub, ratio_mass p q h, mul_one]
    rw [Finset.sum_sub_distrib, p.sum_one, q.sum_one, sub_self]

theorem residual_center (p : FiniteLaw X) (K : FiniteKernel X Y) (s : X → ℝ) :
    residual p K (fun x => s x - 1) = residual p K s := by
  have mean (y : Y) : projected p K (fun x => s x - 1) y = projected p K s y - 1 := by
    unfold projected
    simp_rw [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, FiniteKernel.sum_one]
  unfold residual
  simp_rw [mean, sub_sub_sub_cancel_right]

/-- An exact local-to-global test in the *specific* mixture direction.
Arbitrary directions do not certify recovery of this pair of hypotheses. -/
theorem fisher_preserved_iff (p q : FiniteLaw X) (K : FiniteKernel X Y)
    (h : Supports p q) :
    fisherMetric (mixtureScore p q h) (fun _ => 1) (fun _ => 1) =
      energy (K.predictive q) (projected q K (fun x => ratio p q x - 1)) ↔
    Reconstructs p q K := by
  have sc : scorePairing (mixtureScore p q h) (fun _ => 1) = fun x => ratio p q x - 1 := by
    funext x
    simp [scorePairing, mixtureScore]
  rw [fisher_balance _ _ K, sc, ← zero_iff p q K h, kl_zero_iff_quadratic p q K h]
  change energy (K.predictive q) (projected q K (fun x => ratio p q x - 1)) +
    residual q K (fun x => ratio p q x - 1) = _ ↔ _
  rw [residual_center]
  constructor <;> intro he <;> linarith

/-- Even unused outputs are harmless because the projected score at
such outputs is multiplied by zero in the Fisher pairing. -/
theorem reported_fisher (p q : FiniteLaw X) (K : FiniteKernel X Y)
    (h : Supports p q) :
    fisherMetric (mixtureScore (K.predictive p) (K.predictive q)
      (predictive_relativeSupport p q K h)) (fun _ => 1) (fun _ => 1) =
      energy (K.predictive q) (projected q K (fun x => ratio p q x - 1)) := by
  unfold fisherMetric energy
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : K.predictive q y = 0
  · simp only [mixtureScore, hy, zero_mul]
  have he : projected q K (ratio p q) y = ratio (K.predictive p) (K.predictive q) y := by
    apply mul_left_cancel₀ hy
    rw [projected_ratio _ _ K h, ratio_mass _ _ (predictive_relativeSupport p q K h)]
  have hc : projected q K (fun x => ratio p q x - 1) y =
      projected q K (ratio p q) y - 1 := by
    unfold projected
    simp_rw [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, FiniteKernel.sum_one]
  rw [hc, he]
  simp [scorePairing, mixtureScore, sq, mul_assoc]

/-- At the reference endpoint of this mixture path, preservation of one
Fisher self-pairing certifies lossless testing of the two finite laws. -/
theorem fisher_iff_kl (p q : FiniteLaw X) (K : FiniteKernel X Y) (h : Supports p q) :
    fisherMetric (mixtureScore p q h) (fun _ => 1) (fun _ => 1) =
      fisherMetric (mixtureScore (K.predictive p) (K.predictive q)
        (predictive_relativeSupport p q K h)) (fun _ => 1) (fun _ => 1) ↔
    finiteKL p q = finiteKL (K.predictive p) (K.predictive q) := by
  rw [reported_fisher p q K h, fisher_preserved_iff, finiteKL_eq_iff_common_reverse p q K h]
  rfl

end
end ObservationLoss

#print axioms ObservationLoss.lost_nonneg
#print axioms ObservationLoss.balance
#print axioms ObservationLoss.cascade
#print axioms ObservationLoss.zero_iff
#print axioms ObservationLoss.cascade_recovery
#print axioms ObservationLoss.hidden_symmetry
#print axioms ObservationLoss.hidden_path_loss
#print axioms ObservationLoss.risk_balance
#print axioms ObservationLoss.efe_balance
#print axioms ObservationLoss.reported_choice_iff
#print axioms ObservationLoss.epistemic_preserved
#print axioms ObservationLoss.projected_mass
#print axioms ObservationLoss.projected_cascade
#print axioms ObservationLoss.residual_nonneg
#print axioms ObservationLoss.energy_balance
#print axioms ObservationLoss.fisher_balance
#print axioms ObservationLoss.residual_zero_iff
#print axioms ObservationLoss.ratio_mass
#print axioms ObservationLoss.projected_ratio
#print axioms ObservationLoss.kl_zero_iff_quadratic
#print axioms ObservationLoss.residual_center
#print axioms ObservationLoss.fisher_preserved_iff
#print axioms ObservationLoss.reported_fisher
#print axioms ObservationLoss.fisher_iff_kl
