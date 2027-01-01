module
public import FepSketches.compositions.continuous_gate
public import FepSketches.compositions.belief_pomdp

@[expose] public section

/-!
# A nonlinear actuator and a noisy binary sensor

For control u in the unit interval the chance of entering the true state is
(1 + 2x + u²)/5 given the current bit x. A fresh reading is correct with
probability 3/4. Both state and observation predictions have uniform positive
lower bounds on the entire belief simplex, including point masses.
-/

namespace FEPComposed.NonlinearSensor

open FEP FEP.FiniteInformation FEPComposed.ContinuousGate FEPComposed.BeliefPOMDP

noncomputable section

def chance (u : Intensity) (x : Bool) : ℝ :=
  (1 + (if x then 2 else 0) + (u:ℝ)^2) / 5

theorem square_bounds (u : Intensity) : (u:ℝ)^2 ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _, by nlinarith [u.property.1, u.property.2]⟩

theorem chance_bounds (u : Intensity) (x : Bool) : chance u x ∈ Set.Icc (1/5:ℝ) (4/5) := by
  obtain ⟨hl,hr⟩ := square_bounds u
  unfold chance
  split <;> constructor <;> linarith

def transition (u : Intensity) : FiniteKernel Bool Bool where
  mass x s := if s then chance u x else 1 - chance u x
  nonneg x s := by
    obtain ⟨hl,hr⟩ := chance_bounds u x
    split <;> linarith
  sum_one x := by simp

def sensor : FiniteKernel Bool Bool where
  mass s y := if s = y then 3 / 4 else 1 / 4
  nonneg s y := by split <;> norm_num
  sum_one s := by cases s <;> norm_num

def system (β : ℝ) (h0 : 0 ≤ β) (h1 : β < 1) : System Bool Intensity Bool where
  transition := transition
  likelihood _ := sensor
  preferences := FiniteLaw.uniform
  charge _ _ := 0
  transition_cont x s := by
    cases s <;> simp only [transition, chance, Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
  likelihood_cont _ _ := continuous_const
  charge_cont := continuous_const
  transition_pos u x s := by
    obtain ⟨hl,hr⟩ := chance_bounds u x
    change 0 < if s then chance u x else 1 - chance u x
    split <;> linarith
  visible _ y := ⟨y, by norm_num [sensor]⟩
  preference_pos := uniform_mass_pos
  discount := β
  nonneg := h0
  lt_one := h1

def signal (b : Belief Bool) (u : Intensity) : ℝ :=
  (1 + 2 * b.val true + (u:ℝ)^2) / 5

def response (b : Belief Bool) (u : Intensity) : ℝ :=
  1 / 4 + signal b u / 2

theorem false_mass (p : FiniteLaw Bool) : p false = 1 - p true := by
  have h := p.sum_one
  rw [Fintype.sum_bool] at h
  linarith

theorem signal_bounds (b : Belief Bool) (u : Intensity) :
    signal b u ∈ Set.Icc (1/5:ℝ) (4/5) := by
  have hb : b.val true ∈ Set.Icc (0:ℝ) 1 := (law b).mass_mem_Icc true
  obtain ⟨hl,hr⟩ := square_bounds u
  unfold signal
  constructor <;> linarith [hb.1,hb.2]

theorem response_bounds (b : Belief Bool) (u : Intensity) :
    response b u ∈ Set.Icc (7/20:ℝ) (13/20) := by
  obtain ⟨hl,hr⟩ := signal_bounds b u
  unfold response
  constructor <;> linarith

variable (β : ℝ) (h0 : 0 ≤ β) (h1 : β < 1)

theorem prediction_true (b : Belief Bool) (u : Intensity) :
    prediction (system β h0 h1) b u true = signal b u := by
  unfold prediction
  rw [FiniteKernel.predictive_mass, Fintype.sum_bool, false_mass]
  change b.val true * chance u true + (1 - b.val true) * chance u false = _
  simp [chance, signal]
  ring

theorem report_true (b : Belief Bool) (u : Intensity) :
    report (system β h0 h1) b u true = response b u := by
  unfold report
  rw [FiniteKernel.predictive_mass, Fintype.sum_bool, false_mass, prediction_true]
  change signal b u * (3 / 4) + (1 - signal b u) * (1 / 4) = _
  unfold response
  ring

theorem report_false (b : Belief Bool) (u : Intensity) :
    report (system β h0 h1) b u false = 1 - response b u := by
  rw [false_mass, report_true]

/-- Scalar Bayes recursion for the updated probability of the true state. -/
def readout (y : Bool) (p : ℝ) : ℝ :=
  if y then 3 * p / (1 + 2 * p) else p / (3 - 2 * p)

theorem bayes (b : Belief Bool) (u : Intensity) (y : Bool) :
    (posterior (system β h0 h1) b u y).val true = readout y (signal b u) := by
  change prediction (system β h0 h1) b u true * sensor true y /
    report (system β h0 h1) b u y = _
  rw [prediction_true]
  cases y
  · rw [report_false]
    change signal b u * (1 / 4) / (1 - response b u) = signal b u / (3 - 2 * signal b u)
    rw [show 1 - response b u = (3 - 2 * signal b u) / 4 by unfold response; ring]
    rw [div_div_eq_mul_div]
    ring
  · rw [report_true]
    change signal b u * (3 / 4) / response b u = 3 * signal b u / (1 + 2 * signal b u)
    rw [show response b u = (1 + 2 * signal b u) / 4 by unfold response; ring]
    rw [div_div_eq_mul_div]
    ring

theorem readout_strict (y : Bool) : StrictMonoOn (readout y) (Set.Icc (0 : ℝ) 1) := by
  intro p hp q hq h
  cases y
  · change p / (3 - 2 * p) < q / (3 - 2 * q)
    rw [div_lt_div_iff₀ (by linarith [hp.2]) (by linarith [hq.2])]
    linarith
  · change 3 * p / (1 + 2 * p) < 3 * q / (1 + 2 * q)
    rw [div_lt_div_iff₀ (by linarith [hp.1]) (by linarith [hq.1])]
    linarith

theorem signal_unit (b : Belief Bool) (u : Intensity) :
    signal b u ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨hl,hr⟩ := signal_bounds b u
  constructor <;> linarith

theorem posterior_mono {b c : Belief Bool} (h : b.val true ≤ c.val true)
    (u : Intensity) (y : Bool) :
    (posterior (system β h0 h1) b u y).val true ≤
      (posterior (system β h0 h1) c u y).val true := by
  rw [bayes, bayes]
  exact (readout_strict y).monotoneOn (signal_unit b u) (signal_unit c u)
    (by unfold signal; linarith)

theorem posterior_strict {b c : Belief Bool} (h : b.val true < c.val true)
    (u : Intensity) (y : Bool) :
    (posterior (system β h0 h1) b u y).val true <
      (posterior (system β h0 h1) c u y).val true := by
  rw [bayes, bayes]
  exact readout_strict y (signal_unit b u) (signal_unit c u) (by unfold signal; linarith)

theorem posterior_order (b : Belief Bool) (u : Intensity) :
    (posterior (system β h0 h1) b u false).val true <
      (posterior (system β h0 h1) b u true).val true := by
  rw [bayes, bayes]
  obtain ⟨hl,hr⟩ := signal_bounds b u
  change signal b u / (3 - 2 * signal b u) < 3 * signal b u / (1 + 2 * signal b u)
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_pos (show 0 < signal b u by linarith) (show 0 < 1 - signal b u by linarith)]

theorem actuator_strict (b : Belief Bool) (y : Bool) :
    StrictMono (fun u ↦ (posterior (system β h0 h1) b u y).val true) := by
  intro u v h
  dsimp only
  have hs : (u:ℝ)^2 < (v:ℝ)^2 := by
    have huv : (u:ℝ) < v := h
    nlinarith [u.property.1]
  rw [bayes, bayes]
  exact readout_strict y (signal_unit b u) (signal_unit b v) (by unfold signal; linarith)

/-- Each report has positive mass under every action. Even for a single
starting belief and fixed report, the set of successors contains an
injective image of the whole control interval. -/
theorem reachable (b : Belief Bool) (y : Bool) :
    Function.Injective (fun u ↦ (process (system β h0 h1)).update b u y) := by
  intro u v h
  exact (actuator_strict β h0 h1 b y).injective
    (congrArg (fun d : Belief Bool ↦ d.val true) h)

theorem sensor_entropy (s : Bool) : entropy (sensor.row s) = entropy (sensor.row true) := by
  cases s
  · simp [entropy, FiniteKernel.row, sensor, add_comm]
  · rfl

theorem stage_kl (b : Belief Bool) (u : Intensity) :
    (process (system β h0 h1)).stage b u =
      finiteKL (report (system β h0 h1) b u) FiniteLaw.uniform + entropy (sensor.row true) := by
  rw [risk_form]
  change finiteKL _ FiniteLaw.uniform +
    (∑ s, prediction (system β h0 h1) b u s * entropy (sensor.row s)) + 0 = _
  simp_rw [sensor_entropy]
  rw [← Finset.sum_mul, FiniteLaw.sum_one, one_mul, add_zero]

theorem stage_formula (b : Belief Bool) (u : Intensity) :
    (process (system β h0 h1)).stage b u =
      Real.log 2 - (Real.negMulLog (response b u) + Real.negMulLog (1 - response b u)) +
        entropy (sensor.row true) := by
  rw [stage_kl, finiteKL_eq_crossEntropy_sub_entropy _ _ uniform_mass_pos, crossEntropy_uniform,
    entropy, Fintype.sum_bool, report_true, report_false]
  norm_num

/-- A uniform report is preferred. Its unconstrained target for u² is
3/2 - 2b(true). Project that target before taking the nonnegative root. -/
def myopic (b : Belief Bool) : Intensity :=
  let r := project (3 / 2 - 2 * b.val true)
  ⟨Real.sqrt r, Real.sqrt_nonneg _, Real.sqrt_le_iff.mpr
    ⟨zero_le_one, by simpa using r.property.2⟩⟩

theorem myopic_sq (b : Belief Bool) :
    (myopic b : ℝ)^2 = min 1 (max 0 (3 / 2 - 2 * b.val true)) :=
  Real.sq_sqrt (project (3 / 2 - 2 * b.val true)).property.1

/-- The clipped target minimizes the distance to a fair report. The
multiplicative sign also controls the logarithmic tangent to KL. -/
theorem projection_sign (b : Belief Bool) (u : Intensity) :
    (response b (myopic b) ≤ response b u ∧ 1 / 2 ≤ response b (myopic b)) ∨
    (response b u ≤ response b (myopic b) ∧ response b (myopic b) ≤ 1 / 2) := by
  obtain ⟨hl,hr⟩ := square_bounds u
  unfold response signal
  rw [myopic_sq]
  rcases le_total (3 / 2 - 2 * b.val true) 0 with h | h
  · rw [max_eq_left h, min_eq_right zero_le_one]
    left
    constructor <;> linarith
  rw [max_eq_right h]
  rcases le_total 1 (3 / 2 - 2 * b.val true) with k | k
  · rw [min_eq_left k]
    right
    constructor <;> linarith
  rw [min_eq_right k]
  rcases le_total (3 / 2 - 2 * b.val true) ((u:ℝ)^2) with hh | hh
  · left
    constructor <;> linarith
  · right
    constructor <;> linarith

theorem kl_tangent (p q : FiniteLaw Bool) (hp : ∀ s, 0 < p s) :
    finiteKL q FiniteLaw.uniform - finiteKL p FiniteLaw.uniform =
      finiteKL q p + (q true - p true) * (Real.log (p true) - Real.log (p false)) := by
  rw [finiteKL_eq_crossEntropy_sub_entropy _ _ uniform_mass_pos,
    finiteKL_eq_crossEntropy_sub_entropy _ _ uniform_mass_pos,
    finiteKL_eq_crossEntropy_sub_entropy _ _ hp, crossEntropy_uniform, crossEntropy_uniform]
  simp only [entropy, crossEntropy, Fintype.sum_bool, Real.negMulLog, false_mass]
  ring

/-- The excess EFE dominates a KL divergence even when the actuator
saturates. For an attainable uniform report, the tangent term vanishes. -/
theorem myopic_regret (b : Belief Bool) (u : Intensity) :
    finiteKL (report (system β h0 h1) b u) (report (system β h0 h1) b (myopic b)) ≤
      (process (system β h0 h1)).stage b u -
        (process (system β h0 h1)).stage b (myopic b) := by
  have hp := report_pos (system β h0 h1) b (myopic b)
  rw [stage_kl, stage_kl, add_sub_add_right_eq_sub, kl_tangent _ _ hp]
  apply le_add_of_nonneg_right
  rcases projection_sign b u with ⟨h,k⟩ | ⟨h,k⟩
  · refine mul_nonneg (sub_nonneg.mpr ?_) (sub_nonneg.mpr (Real.log_le_log (hp false) ?_))
    · rw [report_true, report_true]
      exact h
    · rw [report_false, report_true]
      linarith
  · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ?_)
      (sub_nonpos.mpr (Real.log_le_log (hp true) ?_))
    · rw [report_true, report_true]
      exact h
    · rw [report_true, report_false]
      linarith

theorem myopic_min (b : Belief Bool) (u : Intensity) :
    (process (system β h0 h1)).stage b (myopic b) ≤
      (process (system β h0 h1)).stage b u :=
  sub_nonneg.mp ((finiteKL_nonneg _ _).trans (myopic_regret β h0 h1 b u))

theorem myopic_unique (b : Belief Bool) (u : Intensity) :
    (process (system β h0 h1)).stage b u =
      (process (system β h0 h1)).stage b (myopic b) ↔ u = myopic b := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hk := myopic_regret β h0 h1 b u
  rw [h, sub_self] at hk
  have he := (finiteKL_eq_zero_iff _ _).mp (le_antisymm hk (finiteKL_nonneg _ _))
  have ht := congrArg (fun p : FiniteLaw Bool ↦ p true) he
  rw [report_true, report_true] at ht
  unfold response signal at ht
  apply Subtype.ext
  nlinarith [u.property.1, (myopic b).property.1]

/-- Equal randomization between two commands and applying their mean
give different report laws. The exact discrepancy is quadratic. -/
def midpoint (u v : Intensity) : Intensity :=
  ⟨((u:ℝ) + v) / 2, by constructor <;> linarith [u.property.1, u.property.2,
    v.property.1, v.property.2]⟩

theorem report_curvature (b : Belief Bool) (u v : Intensity) :
    (report (system β h0 h1) b u true + report (system β h0 h1) b v true) / 2 -
      report (system β h0 h1) b (midpoint u v) true = ((u:ℝ) - v)^2 / 40 := by
  rw [report_true, report_true, report_true]
  unfold response signal midpoint
  ring

def denominator (y : Bool) (p : ℝ) := if y then 1 + 2 * p else 3 - 2 * p

theorem denominator_pos (y : Bool) (b : Belief Bool) (u : Intensity) :
    0 < denominator y (signal b u) := by
  obtain ⟨hl,hr⟩ := signal_bounds b u
  unfold denominator
  split <;> linarith

theorem readout_difference (y : Bool) (b : Belief Bool) (u v : Intensity) :
    readout y (signal b v) - readout y (signal b u) =
      3 * (signal b v - signal b u) /
        (denominator y (signal b v) * denominator y (signal b u)) := by
  have hu := denominator_pos y b u
  have hv := denominator_pos y b v
  cases y <;> simp only [denominator, readout, Bool.false_eq_true, ite_false, ite_true] at * <;>
    rw [div_sub_div _ _ hv.ne' hu.ne'] <;> ring

/-- Even after conditioning, the true-state mass is strictly below
the midpoint chord for either reading. -/
theorem posterior_curvature (b : Belief Bool) (u v : Intensity) (h : u ≠ v) (y : Bool) :
    (posterior (system β h0 h1) b (midpoint u v) y).val true <
      ((posterior (system β h0 h1) b u y).val true +
        (posterior (system β h0 h1) b v y).val true) / 2 := by
  let w := midpoint u v
  have hu := denominator_pos y b u
  have hv := denominator_pos y b v
  have hw := denominator_pos y b w
  have hs : 0 < ((u:ℝ) - v)^2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr fun he ↦ h (Subtype.ext he))
  have hb : b.val true ∈ Set.Icc (0:ℝ) 1 := (law b).mass_mem_Icc true
  have hk : 0 < (signal b v - signal b w) * denominator y (signal b u) -
      (signal b w - signal b u) * denominator y (signal b v) := by
    cases y
    · have hp : 0 < 13 - 4 * b.val true + (u:ℝ)^2 + 4 * u.val * v.val + (v:ℝ)^2 := by
        nlinarith [hb.2, mul_nonneg u.property.1 v.property.1]
      convert div_pos (mul_pos hs hp) (show (0:ℝ) < 50 by norm_num) using 1
      simp [signal, denominator, w, midpoint]
      ring
    · have hp : 0 < 7 + 4 * b.val true - (u:ℝ)^2 - 4 * u.val * v.val - (v:ℝ)^2 := by
        nlinarith [hb.1, (square_bounds u).2, (square_bounds v).2, sq_nonneg ((u:ℝ) - v)]
      convert div_pos (mul_pos hs hp) (show (0:ℝ) < 50 by norm_num) using 1
      simp [signal, denominator, w, midpoint]
      ring
  rw [bayes, bayes, bayes]
  have hd : readout y (signal b w) - readout y (signal b u) <
      readout y (signal b v) - readout y (signal b w) := by
    rw [readout_difference, readout_difference,
      div_lt_div_iff₀ (mul_pos hw hu) (mul_pos hv hw)]
    linarith only [mul_pos hk hw]
  unfold w at hd
  linarith only [hd]

/-- Distance of the current belief from the interval where a fair report
is attainable with some admissible actuator setting. -/
def band (b : Belief Bool) : ℝ := max 0 (|b.val true - 1 / 2| - 1 / 4)

theorem displacement (b : Belief Bool) :
    |signal b (myopic b) - 1 / 2| = 2 / 5 * band b := by
  unfold band signal
  rw [myopic_sq]
  rcases le_total (b.val true) (1 / 4) with h | h
  · rw [max_eq_right (by linarith), min_eq_left (by linarith),
      abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), max_eq_right (by linarith)]
    ring
  rcases le_total (3 / 4) (b.val true) with k | k
  · rw [max_eq_left (by linarith), min_eq_right zero_le_one,
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), max_eq_right (by linarith)]
    ring
  have hl : |b.val true - 1 / 2| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [max_eq_right (by linarith), min_eq_right (by linarith),
    max_eq_left (sub_nonpos.mpr hl), mul_zero]
  exact abs_eq_zero.mpr (by ring)

end

end FEPComposed.NonlinearSensor
