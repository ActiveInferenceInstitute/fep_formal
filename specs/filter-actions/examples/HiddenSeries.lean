import FepSketches.composed

/-!
# A hidden bit shifts the optimal intervention

Each mode replaces the state with a fair visible bit and an independent
hidden bit. The report reveals the first coordinate. Both modes have
zero expected free energy, but they produce different forecast risks.
The posterior index records the executed mode and the report.
-/

namespace FilterActions.Examples.HiddenSeries

open FEP FEP.ActiveInference FEP.FiniteInformation FEP.TemporalInference
open FEPComposed.ActiveSeries FEPComposed.DiscountedControl FEPComposed.DiscountedEFE
open FEPComposed.ContinuousGate FEPComposed.VectorControl Finset Filter
open scoped Topology

noncomputable section

def fair : FiniteLaw Bool where
  mass _ := 1/2
  nonneg _ := by norm_num
  sum_one := by norm_num [Fintype.sum_bool]

def hidden (i : Bool) : FiniteLaw Bool where
  mass x := if i then (if x then 1/10 else 9/10) else 1/2
  nonneg x := by cases i <;> cases x <;> norm_num
  sum_one := by cases i <;> norm_num [Fintype.sum_bool]

def transition (i : Bool) : FiniteKernel (Bool × Bool) (Bool × Bool) where
  mass _ := (fair.product (hidden i)).mass
  nonneg _ := (fair.product (hidden i)).nonneg
  sum_one _ := (fair.product (hidden i)).sum_one

def sensor : FiniteKernel (Bool × Bool) Bool := FiniteKernel.deterministic Prod.fst

def world : GenerativeModel Bool (Bool × Bool) Bool :=
  ⟨fair.product fair, transition, sensor, fair, fair⟩

def belief (b : Bool × Bool) : FiniteLaw (Bool × Bool) :=
  (FiniteLaw.pointMass b.2).product (hidden b.1)

theorem prediction (p : FiniteLaw (Bool × Bool)) (i : Bool) :
    (transition i).predictive p = fair.product (hidden i) := by
  apply FiniteLaw.ext_mass
  funext s
  rw [FiniteKernel.predictive_mass]
  change (∑ t, p t * (fair.product (hidden i)) s) = _
  rw [← sum_mul, p.sum_one, one_mul]

theorem reports (p : FiniteLaw (Bool × Bool)) (i : Bool) :
    sensor.predictive ((transition i).predictive p) = fair := by
  rw [prediction]
  apply FiniteLaw.ext_mass
  funext y
  have hn : hidden i true + hidden i false = 1 := by
    simpa using (hidden i).sum_one
  simp [FiniteKernel.predictive_mass, Fintype.sum_prod_type, sensor,
    FiniteKernel.deterministic, FiniteLaw.product, mul_ite, ← mul_sum, hn]

theorem support (b : Bool × Bool) : FullSupport (withInitialState world (belief b)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i s
    change 0 < (transition i).predictive (belief b) s
    rw [prediction]
    rcases s with ⟨x, z⟩
    cases i <;> cases z <;> norm_num [FiniteLaw.product, fair, hidden]
  · intro i y
    change 0 < sensor.predictive ((transition i).predictive (belief b)) y
    rw [reports]
    norm_num [fair]
  · intro y
    change 0 < fair y
    norm_num [fair]

def chart : Chart (Bool × Bool) Bool (Bool × Bool) Bool where
  world := world
  belief := belief
  update _ i y := (i, y)
  support := support
  bayes b i y := by
    apply FiniteLaw.ext_mass
    funext s
    change belief (i,y) s = (transition i).predictive (belief b) s * sensor s y /
      sensor.predictive ((transition i).predictive (belief b)) y
    rw [reports, prediction]
    by_cases h : s.1 = y
    · simp [belief, FiniteLaw.product, FiniteLaw.pointMass, sensor, FiniteKernel.deterministic,
        h, fair]
      ring
    · simp [belief, FiniteLaw.product, FiniteLaw.pointMass, sensor, FiniteKernel.deterministic,
        h, Ne.symm h]

def feature (s : Bool × Bool) (j : Bool) : ℝ :=
  if (if j then s.2 else s.1) then 1 else 0

def task : Task (Bool × Bool) (Bool × Bool) Bool Bool where
  chart := chart
  feature := feature
  weight := diagonal (fun _ => 1)
  positive := diagonal_positive _ (fun _ => zero_lt_one)
  reference _ := 1/2
  cost := 1/2
  cost_pos := by norm_num
  discount := 9/10
  nonneg := by norm_num
  lt_one := by norm_num

theorem report_law (b : Bool × Bool) (i : Bool) :
    (base task).observation b i = fair := reports (belief b) i

theorem stage_zero (b : Bool × Bool) (i : Bool) : (base task).stage b i = 0 := by
  have he := risk_form chart task.discount task.nonneg task.lt_one b i
  have ha : ambiguity (withInitialState chart.world (chart.belief b)) i = 0 := by
    have h (s : Bool × Bool) : entropy (sensor.row s) = 0 := by
      simp [entropy, FiniteKernel.row, sensor, FiniteKernel.deterministic]
      cases s.1 <;> simp
    change conditionalEntropy _ sensor = _
    simp [conditionalEntropy, h]
  rw [ha, add_zero] at he
  change (base task).stage b i = finiteKL ((base task).observation b i) fair at he
  rw [he, report_law, finiteKL_self]

theorem mode_backup (v : Bool × Bool → ℝ) (b : Bool × Bool) (i : Bool) :
    Q (base task) v b i = 9/10 * ((v (i,true) + v (i,false))/2) := by
  rw [Q, backup, stage_zero, report_law, Fintype.sum_bool]
  change 0 + (9/10:ℝ) * (1/2 * v (i,true) + 1/2 * v (i,false)) = _
  ring

def variance (i : Bool) : ℝ := if i then 9/100 else 1/4

theorem forecast (v : Bool × Bool → ℝ) (b : Bool × Bool) :
    (decision task v b).2 = fun j =>
      if j then (if b.1 then 1/10 else 1/2) else (if b.2 then 1 else 0) := by
  funext j
  change mean (belief b) feature j = _
  rcases b with ⟨i,y⟩
  cases i <;> cases y <;> cases j <;>
    norm_num [mean, FEP.VariationalDuality.expectation, belief, FiniteLaw.pointMass,
      FiniteLaw.product, hidden, Fintype.sum_prod_type, Fintype.sum_bool, feature]

theorem covariance_cost (b : Bool × Bool) :
    (∑ i, ∑ j, task.weight i j * cov (task.chart.belief b) task.feature i j) =
      variance b.1 := by
  change (∑ i, ∑ j, diagonal (fun _ => 1) i j * cov (belief b) feature i j) = _
  rcases b with ⟨i,y⟩
  cases i <;> cases y <;>
    norm_num [diagonal, cov, mean, FEP.VariationalDuality.expectation, belief,
      FiniteLaw.pointMass, FiniteLaw.product, hidden, Fintype.sum_prod_type,
      Fintype.sum_bool, feature, variance]

def intensity (v : Bool × Bool → ℝ) (b : Bool × Bool) : ℝ := (decision task v b).1

theorem intensity_formula (v : Bool × Bool → ℝ) (b : Bool × Bool) :
    intensity v b =
      min 1 (max 0 (1/2 - (Q (base task) v b true - Q (base task) v b false))) := by
  change min 1 (max 0 (1/2 - (Q (base task) v b true - Q (base task) v b false) /
    (2*(1/2)))) = _
  norm_num

theorem myopic (b : Bool × Bool) : intensity 0 b = 1/2 := by
  rw [intensity_formula, mode_backup, mode_backup]
  norm_num

def trial (k : ℝ) (b : Bool × Bool) : ℝ := k + variance b.1

theorem mode_trial (k : ℝ) (b : Bool × Bool) (i : Bool) :
    Q (base task) (trial k) b i = 9/10 * (k + variance i) := by
  rw [mode_backup]
  unfold trial
  ring

theorem mode_gap (k : ℝ) (b : Bool × Bool) :
    Q (base task) (trial k) b true - Q (base task) (trial k) b false = -(18/125) := by
  rw [mode_trial, mode_trial]
  simp only [variance, ite_true, Bool.false_eq_true, ite_false]
  ring

theorem trial_intensity (k : ℝ) (b : Bool × Bool) : intensity (trial k) b = 161/250 := by
  rw [intensity_formula, mode_gap]
  norm_num

def T : (Bool × Bool → ℝ) → Bool × Bool → ℝ := bellman (joint task) (attained task)

theorem backup_formula (v : Bool × Bool → ℝ) (b : Bool × Bool) :
    T v b = price (Q (base task) v b false) (Q (base task) v b true)
      (1/2) (1/2) (intensity v b) + variance b.1 := by
  have hp := only_minimum (base task) task.cost task.reference task.cost_pos v b
    (select (gate task) (attains (base task) task.cost task.reference task.cost_pos) v b)
    (bellman_le _ _ _ _)
  rw [T, reduced_backup, covariance_cost]
  unfold bellman
  rw [hp, gate, reduce]
  rfl

theorem one_stage : T 0 = trial 0 := by
  funext b
  rw [backup_formula, mode_backup, mode_backup, myopic]
  norm_num [price, FEP.Intervention.mix, trial]

theorem trial_backup (k : ℝ) :
    T (trial k) = trial (9/10*k + 17829/125000) := by
  funext b
  rw [backup_formula, mode_trial, mode_trial, trial_intensity]
  simp only [price, FEP.Intervention.mix, trial, variance, ite_true, Bool.false_eq_true, ite_false]
  ring

/-- The optimal cost for one or more stages with zero terminal cost. -/
theorem finite_value (n : ℕ) :
    T^[n+1] 0 = trial (17829/12500 * (1 - (9/10)^n)) := by
  induction n with
  | zero => simpa using one_stage
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, trial_backup, pow_succ]
    congr 1
    ring

/-- The final stage uses the myopic intensity. Every earlier stage already
has the infinite-horizon intensity, even though the value still changes. -/
theorem multistage (n : ℕ) (b : Bool × Bool) :
    intensity (T^[n+1] 0) b = 161/250 := by
  rw [finite_value, trial_intensity]

theorem value_formula : value task = trial (17829/12500) := by
  symm
  apply FEPComposed.DiscountedControl.unique (joint task) (attained task)
  change T _ = _
  rw [trial_backup]
  norm_num

theorem optimal_intensity (b : Bool × Bool) :
    ((stationary (joint task) (attained task) b).1 : ℝ) = 161/250 := by
  rw [stationary_decision, value_formula]
  exact trial_intensity _ b

theorem policy_optimal (b : Bool × Bool) :
    Tendsto (fun n ↦ rollout (joint task) (feedback (decision task (value task))) 0 n [] b)
      atTop (𝓝 (17829/12500 + variance b.1)) := by
  convert achieves task b using 1
  rw [value_formula]
  rfl

/-- Keep the optimal two-coordinate forecast while setting a constant gate. -/
def held (u : Intensity) (b : Bool × Bool) : Action Bool :=
  (u, mean (task.chart.belief b) task.feature)

/-- Squared displacement from the interior optimum gives the exact penalty. -/
theorem held_backup (u : Intensity) (k : ℝ) (b : Bool × Bool) :
    Q (joint task) (trial k) b (held u b) =
      T (trial k) b + 1/2 * ((u : ℝ) - 161/250)^2 := by
  rw [separate, gate, reduce, risk_decomposition, covariance_cost, trial_backup,
    mode_trial, mode_trial]
  simp only [held, sub_self, quad, Pi.zero_apply, mul_zero, sum_const_zero, add_zero]
  change price _ _ (1/2) (1/2) u + variance b.1 = _
  simp only [trial, price, FEP.Intervention.mix, variance, ite_true,
    Bool.false_eq_true, ite_false]
  ring

theorem myopic_action : decision task 0 = held (project (1/2)) := by
  funext b
  apply Prod.ext
  · apply Subtype.ext
    change intensity 0 b = min 1 (max 0 (1/2))
    rw [myopic]
    norm_num
  · rfl

theorem first_step_regret (b : Bool × Bool) :
    Q (joint task) (value task) b (decision task 0 b) - value task b = 162/15625 := by
  rw [myopic_action, value_formula, held_backup, trial_backup]
  norm_num [trial, project]

/-- Under this reset model the per-step displacement penalty sums exactly
over the infinite horizon, even though forecast loss depends on the mode. -/
theorem held_regret (u : Intensity) (b : Bool × Bool) :
    Tendsto (fun n ↦ rollout (joint task) (feedback (held u)) 0 n [] b)
      atTop (𝓝 (value task b + 5 * ((u : ℝ) - 161/250)^2)) := by
  let v := trial (17829/12500 + 5 * ((u : ℝ) - 161/250)^2)
  have hv (x : Bool × Bool) : Q (joint task) v x (held u x) = v x := by
    unfold v
    rw [held_backup, trial_backup]
    unfold trial
    ring
  have ht (n : ℕ) (h) (x : Bool × Bool) :
      rollout (joint task) (feedback (held u)) v n h x = v x := by
    induction n generalizing h x with
    | zero => rfl
    | succ n ih =>
      rw [rollout]
      simp only [feedback, ih]
      exact hv x
  apply remove_terminal _ _ v
  have he : value task b + 5 * ((u : ℝ) - 161/250)^2 = v b := by
    rw [value_formula]
    unfold v trial
    ring
  simp only [ht, he]
  exact tendsto_const_nhds

/-- Repeating the myopic decision costs ten times the one-step regret. -/
theorem myopic_regret (b : Bool × Bool) :
    Tendsto (fun n ↦ rollout (joint task) (feedback (decision task 0)) 0 n [] b)
      atTop (𝓝 (value task b + 324/3125)) := by
  rw [myopic_action]
  have h := held_regret (project (1/2)) b
  norm_num [project] at h ⊢
  exact h

end

end FilterActions.Examples.HiddenSeries
