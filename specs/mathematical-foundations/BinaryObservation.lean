import FepSketches.decision_risk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The decision value of a symmetric binary observation

A fair hidden bit generates one noisy report before a single choice. The
loss may be any real table indexed by state and then action. A decision
rule may randomize separately after each report.
-/

namespace FEP.BinaryObservation

open FEP.DecisionRisk
noncomputable section

variable {a b d c : ℝ} {loss : Bool → Bool → ℝ}

/-- The observation agrees with the hidden state with probability `a`. -/
def sensor (a : ℝ) (ha : a ∈ Set.Icc (1 / 2 : ℝ) 1) : FiniteKernel Bool Bool where
  mass s y := if s = y then a else 1 - a
  nonneg s y := by split <;> linarith [ha.1, ha.2]
  sum_one s := by cases s <;> simp

theorem report_mass (ha : a ∈ Set.Icc (1 / 2 : ℝ) 1) (y : Bool) :
    (sensor a ha).predictive boolFairLaw y = 1 / 2 := by
  cases y <;> simp [FiniteKernel.predictive_mass, sensor, boolFairLaw] <;> ring

/-- Both reports have positive predictive mass, even at perfect accuracy. -/
def belief (a : ℝ) (ha : a ∈ Set.Icc (1 / 2 : ℝ) 1) (y : Bool) : FiniteLaw Bool :=
  (sensor a ha).posterior boolFairLaw y (by rw [report_mass]; norm_num)

theorem belief_mass (ha : a ∈ Set.Icc (1 / 2 : ℝ) 1) (y s : Bool) :
    belief a ha y s = if s = y then a else 1 - a := by
  change boolFairLaw s * sensor a ha s y / (sensor a ha).predictive boolFairLaw y = _
  rw [report_mass]
  simp only [sensor, boolFairLaw]
  ring

/-- Risk of a fixed action under a specified belief. -/
def risk (loss : Bool → Bool → ℝ) (p : FiniteLaw Bool) (u : Bool) : ℝ :=
  ∑ s, p s * loss s u

def best (loss : Bool → Bool → ℝ) (p : FiniteLaw Bool) : ℝ :=
  min (risk loss p true) (risk loss p false)

/-- Minimize separately for each observed report. -/
def observedRisk (loss : Bool → Bool → ℝ) (a : ℝ) (ha : a ∈ Set.Icc (1 / 2 : ℝ) 1) : ℝ :=
  ∑ y, (sensor a ha).predictive boolFairLaw y * best loss (belief a ha y)

/-- Reduction in optimal expected loss before charging for the observation. -/
def value (loss : Bool → Bool → ℝ) (a : ℝ) (ha : a ∈ Set.Icc (1 / 2 : ℝ) 1) : ℝ :=
  best loss boolFairLaw - observedRisk loss a ha

/-- Difference between the losses of actions `true` and `false` in each state. -/
def Gaps (loss : Bool → Bool → ℝ) (b d : ℝ) : Prop :=
  loss true true - loss true false = b + d ∧
  loss false true - loss false false = b - d

/-- Any real table has this representation. -/
theorem gaps_exist (loss : Bool → Bool → ℝ) : ∃ b d, Gaps loss b d := by
  let x := loss true true - loss true false
  let y := loss false true - loss false false
  exact ⟨(x + y) / 2, (x - y) / 2, by change x = _; ring, by change y = _; ring⟩

theorem prior_gap (h : Gaps loss b d) :
    risk loss boolFairLaw true - risk loss boolFairLaw false = b := by
  simp only [risk, Fintype.sum_bool, boolFairLaw]
  linarith [h.1, h.2]

theorem posterior_gaps (ha : a ∈ Set.Icc (1 / 2 : ℝ) 1) (h : Gaps loss b d) :
    risk loss (belief a ha true) true - risk loss (belief a ha true) false =
      b + (2 * a - 1) * d ∧
    risk loss (belief a ha false) true - risk loss (belief a ha false) false =
      b - (2 * a - 1) * d := by
  simp [risk, belief_mass]
  constructor <;> linarith [h.1, h.2, congrArg (a * ·) h.1, congrArg (a * ·) h.2]

private theorem risk_average (ha : a ∈ Set.Icc (1 / 2 : ℝ) 1) (u : Bool) :
    risk loss (belief a ha true) u + risk loss (belief a ha false) u =
      2 * risk loss boolFairLaw u := by
  simp [risk, belief_mass, boolFairLaw]
  ring

private theorem min_formula (x y : ℝ) : min x y = (x + y - |x - y|) / 2 := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

private theorem abs_pair (x y : ℝ) : |x + y| + |x - y| = 2 * max |x| |y| := by
  rcases le_total 0 (x + y) with h | h <;> rcases le_total 0 (x - y) with k | k
  · rw [abs_of_nonneg h, abs_of_nonneg k, abs_of_nonneg (show 0 ≤ x by linarith),
      max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)]
    ring
  · rw [abs_of_nonneg h, abs_of_nonpos k, abs_of_nonneg (show 0 ≤ y by linarith),
      max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]
    ring
  · rw [abs_of_nonpos h, abs_of_nonneg k, abs_of_nonpos (show y ≤ 0 by linarith),
      max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]
    ring
  · rw [abs_of_nonpos h, abs_of_nonpos k, abs_of_nonpos (show x ≤ 0 by linarith),
      max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)]
    ring

/-- The common level of the two action losses cancels in each state. -/
theorem value_eq (ha : a ∈ Set.Icc (1 / 2 : ℝ) 1) (h : Gaps loss b d) :
    value loss a ha = max 0 ((2 * a - 1) * |d| - |b|) / 2 := by
  obtain ⟨hp, hm⟩ := posterior_gaps ha h
  have habs := abs_pair b ((2 * a - 1) * d)
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * a - 1 by linarith [ha.1])] at habs
  have hmax := max_sub_sub_right |b| ((2 * a - 1) * |d|) |b|
  rw [sub_self] at hmax
  simp only [value, observedRisk, Fintype.sum_bool, report_mass, best, min_formula,
    prior_gap h, hp, hm, hmax]
  linarith only [habs, risk_average (loss := loss) ha true, risk_average (loss := loss) ha false]

/-- A nonnegative fee is worth paying exactly past this strict threshold. -/
theorem worth_price_iff (ha : a ∈ Set.Icc (1 / 2 : ℝ) 1) (h : Gaps loss b d) (hc : 0 ≤ c) :
    observedRisk loss a ha + c < best loss boolFairLaw ↔
      |b| + 2 * c < (2 * a - 1) * |d| := by
  have hv := value_eq ha h
  unfold value at hv
  rw [show observedRisk loss a ha + c < best loss boolFairLaw ↔
    2 * c < max 0 ((2 * a - 1) * |d| - |b|) by constructor <;> intro he <;> linarith,
    lt_max_iff, or_iff_right (by linarith : ¬ 2 * c < 0)]
  constructor <;> intro he <;> linarith

theorem value_pos_iff (ha : a ∈ Set.Icc (1 / 2 : ℝ) 1) (h : Gaps loss b d) :
    0 < value loss a ha ↔ |b| < (2 * a - 1) * |d| := by
  rw [value, sub_pos]
  simpa using worth_price_iff ha h (le_refl 0)

theorem value_zero_iff (ha : a ∈ Set.Icc (1 / 2 : ℝ) 1) (h : Gaps loss b d) :
    value loss a ha = 0 ↔ (2 * a - 1) * |d| ≤ |b| := by
  rw [value_eq ha h, div_eq_zero_iff, or_iff_left (by norm_num : (2 : ℝ) ≠ 0),
    max_eq_left_iff, sub_nonpos]

/-- At chance accuracy every loss table gives zero improvement. -/
theorem value_fair (loss : Bool → Bool → ℝ) :
    value loss (1 / 2) (by constructor <;> norm_num) = 0 := by
  obtain ⟨b, d, h⟩ := gaps_exist loss
  rw [value_zero_iff _ h]
  norm_num

theorem value_le (ha : a ∈ Set.Icc (1 / 2 : ℝ) 1) (h : Gaps loss b d) (hd : |d| ≤ 1) :
    value loss a ha ≤ (2 * a - 1) / 2 := by
  have ht : 0 ≤ 2 * a - 1 := by linarith [ha.1]
  rw [value_eq ha h]
  exact div_le_div_of_nonneg_right (max_le ht ((sub_le_self _ (abs_nonneg _)).trans
    (mul_le_of_le_one_right ht hd))) (by norm_num)

theorem value_peak (ha : a ∈ Set.Icc (1 / 2 : ℝ) 1) (h : Gaps loss 0 d) (hd : |d| = 1) :
    value loss a ha = (2 * a - 1) / 2 := by
  rw [value_eq ha h, hd, abs_zero, sub_zero, mul_one, max_eq_right (by linarith [ha.1])]

/-- Pick the first action at a tie. -/
def choose (loss : Bool → Bool → ℝ) (p : FiniteLaw Bool) : Bool :=
  if risk loss p true ≤ risk loss p false then true else false

theorem choose_attains (loss : Bool → Bool → ℝ) (p : FiniteLaw Bool) :
    risk loss p (choose loss p) = best loss p := by
  unfold choose best
  split
  · exact (min_eq_left (by assumption)).symm
  · exact (min_eq_right (le_of_not_ge (by assumption))).symm

/-- Randomization cannot beat either optimum, before or after a report. -/
theorem best_le_mixture (loss : Bool → Bool → ℝ) (p q : FiniteLaw Bool) :
    best loss p ≤ ∑ u, q u * risk loss p u := by
  calc
    _ = ∑ u, q u * best loss p := by rw [← Finset.sum_mul, q.sum_one, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
      (by cases u; exact min_le_right _ _; exact min_le_left _ _) (q.nonneg u)

/-- Expected loss computed directly from the state, report and randomized action. -/
def ruleRisk (loss : Bool → Bool → ℝ) (a : ℝ) (ha : a ∈ Set.Icc (1 / 2 : ℝ) 1)
    (rule : FiniteKernel Bool Bool) : ℝ :=
  ∑ y, ∑ u, rule y u * ∑ s, (sensor a ha).joint boolFairLaw (s, y) * loss s u

theorem ruleRisk_eq (ha : a ∈ Set.Icc (1 / 2 : ℝ) 1) (rule : FiniteKernel Bool Bool) :
    ruleRisk loss a ha rule =
      ∑ y, (sensor a ha).predictive boolFairLaw y *
        ∑ u, rule y u * risk loss (belief a ha y) u := by
  unfold ruleRisk risk
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [mul_left_comm ((sensor a ha).predictive boolFairLaw y)]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [← mul_assoc, mul_comm ((sensor a ha).predictive boolFairLaw y), belief,
    FiniteKernel.posterior_mul_predictive]
  rfl

/-- The sum of posterior minima is attained among all randomized decision rules. -/
theorem observedRisk_minimum (loss : Bool → Bool → ℝ) (ha : a ∈ Set.Icc (1 / 2 : ℝ) 1) :
    IsLeast (Set.range (ruleRisk loss a ha)) (observedRisk loss a ha) := by
  constructor
  · refine ⟨FiniteKernel.deterministic (fun y => choose loss (belief a ha y)), ?_⟩
    rw [ruleRisk_eq]
    simp [observedRisk, FiniteKernel.deterministic, ite_mul, choose_attains]
  · rintro _ ⟨rule, rfl⟩
    rw [ruleRisk_eq]
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
      (best_le_mixture loss _ (rule.row y)) (((sensor a ha).predictive boolFairLaw).nonneg y)

end
end FEP.BinaryObservation
