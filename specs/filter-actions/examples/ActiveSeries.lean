import FepSketches.composed

/-!
# A two-state consumer of the public active-series interface

Rows are indexed by the current state and columns by the executed mode.
A perfect sensor identifies the next state. Pure mode selection and a
priced continuous intervention share the same generative model.
-/

namespace FilterActions.Examples.ActiveSeries

open FEP FEP.ControlledMarkov FEP.ActiveInference FEP.FiniteInformation
open FEPComposed.ActiveSeries FEPComposed.DiscountedControl FEPComposed.DiscountedEFE
open FEPComposed.ContinuousGate FEPComposed.VectorControl Filter
open scoped Topology

noncomputable section

def hit : Bool → Bool → ℝ
  | false, false => 1/10
  | false, true => 19/20
  | true, false => 2/5
  | true, true => 3/5

def transition (a : Bool) : FiniteKernel Bool Bool where
  mass b y := if y then hit b a else 1 - hit b a
  nonneg b y := by cases a <;> cases b <;> cases y <;> norm_num [hit]
  sum_one b := by simp

def fair : FiniteLaw Bool where
  mass _ := 1/2
  nonneg _ := by norm_num
  sum_one := by norm_num [Fintype.sum_bool]

def chart : Chart Bool Bool Bool Bool :=
  observed transition fair fair (by intro b; norm_num [fair])
    (by intro a b y; cases a <;> cases b <;> cases y <;> norm_num [transition, hit])

/-- Two one-hot coordinates with unequal squared-error weights. -/
def feature (s i : Bool) : ℝ := if s = i then 1 else 0

def weight (i : Bool) : ℝ := if i then 2 else 1

def task : Task Bool Bool Bool Bool where
  chart := chart
  feature := feature
  weight := diagonal weight
  positive := diagonal_positive weight (by intro i; cases i <;> norm_num [weight])
  reference _ := 1/2
  cost := 1/2
  cost_pos := by norm_num
  discount := 9/10
  nonneg := by norm_num
  lt_one := by norm_num

def act (v : Bool → ℝ) (b : Bool) : Action Bool := decision task v b

def intensity (v : Bool → ℝ) (b : Bool) : ℝ := (act v b).1

def V : Bool → ℝ := value task

def T : (Bool → ℝ) → Bool → ℝ := bellman (joint task) (attained task)

theorem forecast (v : Bool → ℝ) (b : Bool) : (act v b).2 = feature b := by
  funext i
  change mean (FiniteLaw.pointMass b) feature i = _
  simp [mean, FEP.VariationalDuality.expectation, FiniteLaw.pointMass]

theorem policy_optimal (b : Bool) :
    Tendsto (fun n ↦ rollout (joint task) (feedback (act V)) 0 n [] b) atTop (𝓝 (V b)) :=
  achieves task b

theorem intensity_error (v : Bool → ℝ) (b : Bool) :
    |intensity v b - intensity V b| ≤ 18 * dist v (T v) := by
  apply (certified_intensity task v b).trans
  change (9/10:ℝ) * (dist v (T v) / (1 - 9/10)) / (1/2) ≤ _
  exact le_of_eq (by ring)

theorem certify_above_half (v : Bool → ℝ) (b : Bool)
    (h : 1/2 + 18 * dist v (T v) < intensity v b) :
    1/2 < intensity V b := by
  linarith only [h, (abs_le.mp (intensity_error v b)).2]

theorem pure_limit (b : Bool) :
    Tendsto (fun n ↦ sophisticatedEFEValue (finite (base task)) n (some b)) atTop
      (𝓝 (optimalValue (base task) (finite_attained _) b)) :=
  sophisticated_limit chart task.discount task.nonneg task.lt_one b

def score (p : ℝ) : ℝ := Real.log 2 - Real.binEntropy p

theorem observed_row (b a : Bool) :
    (base task).observation b a = (transition a).row b := by
  change FiniteKernel.identity.predictive ((transition a).predictive (FiniteLaw.pointMass b)) = _
  rw [FiniteKernel.predictive_identity]
  apply FiniteLaw.ext_mass
  funext y
  simp [FiniteKernel.predictive_mass, FiniteLaw.pointMass, FiniteKernel.row]

theorem stage_formula (b a : Bool) : (base task).stage b a = score (hit b a) := by
  have he := risk_form chart task.discount task.nonneg task.lt_one b a
  have ha : ambiguity (withInitialState chart.world (chart.belief b)) a = 0 := by
    have h (s : Bool) : entropy ((FiniteKernel.identity : FiniteKernel Bool Bool).row s) = 0 := by
      cases s <;> simp [entropy, FiniteKernel.row, FiniteKernel.identity, FiniteKernel.deterministic]
    change conditionalEntropy _ (FiniteKernel.identity : FiniteKernel Bool Bool) = _
    simp [conditionalEntropy, h]
  rw [ha, add_zero] at he
  change (base task).stage b a = finiteKL ((base task).observation b a) fair at he
  rw [he, observed_row, finiteKL_eq_crossEntropy_sub_entropy _ _ (by intro y; norm_num [fair])]
  simp only [score, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, crossEntropy, entropy,
    Fintype.sum_bool, FiniteKernel.row, transition, fair, ite_true, Bool.false_eq_true,
    ite_false, one_div, Real.log_inv]
  ring

theorem mode_formula (v : Bool → ℝ) (b a : Bool) :
    Q (base task) v b a = score (hit b a) +
      9/10 * (v false + hit b a * (v true - v false)) := by
  rw [Q, backup, stage_formula, observed_row, Fintype.sum_bool]
  change _ + (9/10:ℝ) * (hit b a * v true + (1 - hit b a) * v false) = _
  ring

theorem score_symmetry (t : ℝ) : score (1-t) = score t := by simp [score]

theorem score_high : score (19/20) = score (1/20) := by
  rw [show (19:ℝ)/20 = 1 - 1/20 by norm_num, score_symmetry]

theorem score_three_fifths : score (3/5) = score (2/5) := by
  rw [show (3:ℝ)/5 = 1 - 2/5 by norm_num, score_symmetry]

theorem immediate_gap : score (1/10) < score (1/20) :=
  sub_lt_sub_left (Real.binEntropy_strictMonoOn (by norm_num : (1/20:ℝ) ∈ Set.Icc 0 2⁻¹)
    (by norm_num : (1/10:ℝ) ∈ Set.Icc 0 2⁻¹) (by norm_num)) _

/-- The exact entropy margin reduces to an integer inequality. -/
theorem entropy_margin :
    2 * (score (1/20) - score (1/10)) + 1/20 < score (1/10) - score (2/5) := by
  have h := Real.log_lt_log (by positivity : 0 < 2 * (19:ℝ)^19)
    (by norm_num : 2 * (19:ℝ)^19 < 2^6 * 3^48)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at h
  have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  have h20 : Real.log 20 = 2 * Real.log 2 + Real.log 5 := by
    rw [show (20:ℝ) = 2^2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
  have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10:ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9:ℝ) = 3^2 by norm_num, Real.log_pow]
    norm_num
  simp only [score, Real.binEntropy, Real.log_inv, show (1:ℝ)-1/20 = 19/20 by norm_num,
    show (1:ℝ)-1/10 = 9/10 by norm_num, show (1:ℝ)-2/5 = 3/5 by norm_num]
  simp only [Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (20:ℝ) ≠ 0),
    Real.log_div (by norm_num : (19:ℝ) ≠ 0) (by norm_num : (20:ℝ) ≠ 0),
    Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (10:ℝ) ≠ 0),
    Real.log_div (by norm_num : (9:ℝ) ≠ 0) (by norm_num : (10:ℝ) ≠ 0),
    Real.log_div (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (5:ℝ) ≠ 0),
    Real.log_div (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (5:ℝ) ≠ 0),
    Real.log_one]
  norm_num at h
  linarith only [h, hl, h20, h10, h9]

def quote (v : Bool → ℝ) (b : Bool) (u : Intensity) : ℝ :=
  price (Q (base task) v b false) (Q (base task) v b true) (1/2) (1/2) u

theorem quote_eq (v : Bool → ℝ) (b : Bool) (u : Intensity) :
    Q (joint task) v b (u, feature b) = quote v b u := by
  have hz : FEPComposed.VectorControl.risk (FiniteLaw.pointMass b) feature
      (diagonal weight) (feature b) = 0 := by
    simp [FEPComposed.VectorControl.risk, FEP.VariationalDuality.expectation,
      FiniteLaw.pointMass, quad]
  rw [separate]
  change Q (control (base task) (1/2) (fun _ ↦ 1/2)) v b u +
    FEPComposed.VectorControl.risk (FiniteLaw.pointMass b) feature (diagonal weight) (feature b) = _
  rw [reduce, hz, add_zero]
  rfl

theorem backup_formula (v : Bool → ℝ) (b : Bool) :
    T v b = quote v b (act v b).1 := by
  have hs := unique_decision task v b (select (joint task) (attained task) v b)
    (bellman_le _ _ _ _)
  have he : decision task v b = ((act v b).1, feature b) :=
    Prod.ext rfl (forecast v b)
  unfold T bellman
  rw [hs, he, quote_eq]

theorem lower (v : Bool → ℝ) (b : Bool) :
    min (Q (base task) v b false) (Q (base task) v b true) ≤ T v b := by
  rw [min_le_iff, backup_formula]
  unfold quote price FEP.Intervention.mix
  let u := (act v b).1
  have hx := sq_nonneg ((u:ℝ) - 1/2)
  rcases le_total (Q (base task) v b false) (Q (base task) v b true) with h | h
  · left
    linarith only [hx, mul_le_mul_of_nonneg_left h u.property.1]
  · right
    linarith only [hx, mul_le_mul_of_nonneg_left h (sub_nonneg.mpr u.property.2)]

theorem upper (v : Bool → ℝ) (b : Bool) :
    T v b ≤ (Q (base task) v b false + Q (base task) v b true) / 2 := by
  let half : Intensity := ⟨1/2, by norm_num⟩
  apply (bellman_le (joint task) (attained task) v b (half, feature b)).trans
  rw [quote_eq]
  unfold quote price FEP.Intervention.mix half
  exact le_of_eq (by ring)

theorem gap (v : Bool → ℝ)
    (lo : min (Q (base task) v false false) (Q (base task) v false true) ≤ v false)
    (hi : v true ≤ (Q (base task) v true false + Q (base task) v true true) / 2) :
    ∀ b, Q (base task) v b true + 1/160 < Q (base task) v b false := by
  rw [min_le_iff] at lo
  intro b
  cases b <;> simp only [mode_formula, hit, score_high, score_three_fifths] at lo hi ⊢ <;>
    rcases lo with h | h <;> linarith only [hi, h, immediate_gap, entropy_margin]

theorem infinite_gap (b : Bool) :
    Q (base task) V b true + 1/160 < Q (base task) V b false := by
  have hv : T V = V := fixed (joint task) (attained task)
  exact gap V ((lower V false).trans_eq (congrFun hv false))
    ((congrFun hv true).symm.trans_le (upper V true)) b

/-- The optimal stationary mode never depends on tie breaking. -/
theorem pure_mode (b : Bool) :
    stationary (base task) (finite_attained _) b = true := by
  let M := base task
  let H := finite_attained M
  let v := optimalValue M H
  have he : v false = Q M v false (stationary M H false) := stationary_eq M H false
  have hl : min (Q M v false false) (Q M v false true) ≤ v false := by
    rw [he]
    cases stationary M H false
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hu : v true ≤ (Q M v true false + Q M v true true) / 2 := by
    linarith only [optimal_le M H true false, optimal_le M H true true]
  have h := gap v hl hu b
  have hb : Q M v b (stationary M H b) ≤ Q M v b true :=
    bellman_le M H v b true
  change stationary M H b = true
  cases e : stationary M H b with
  | true => rfl
  | false =>
    rw [e] at hb
    change Q M v b true + 1/160 < Q M v b false at h
    linarith only [h, hb]

def pure : (Bool → ℝ) → Bool → ℝ := bellman (base task) (finite_attained _)

/-- Both decision problems can use a fair mixture as an upper bound.
For the pure problem at least one mode costs no more than this average. -/
def Bracket (F : (Bool → ℝ) → Bool → ℝ) : Prop :=
  ∀ v b, min (Q (base task) v b false) (Q (base task) v b true) ≤ F v b ∧
    F v b ≤ (Q (base task) v b false + Q (base task) v b true) / 2

theorem joint_bracket : Bracket T := fun v b ↦ ⟨lower v b, upper v b⟩

theorem pure_bracket : Bracket pure := by
  intro v b
  constructor
  · unfold pure bellman
    cases select (base task) (finite_attained _) v b
    · exact min_le_left _ _
    · exact min_le_right _ _
  · unfold pure
    linarith only [bellman_le (base task) (finite_attained _) v b false,
      bellman_le (base task) (finite_attained _) v b true]

/-- A forward invariant bound on the difference of the two continuation
costs, shared by the pure and continuously priced recursions. -/
def Range (v : Bool → ℝ) : Prop :=
  0 ≤ v false - v true ∧ v false - v true ≤ 3/2 * (score (1/10) - score (2/5))

theorem range_step {F : (Bool → ℝ) → Bool → ℝ} (h : Bracket F) (v : Bool → ℝ)
    (hv : Range v) :
    Range (F v) ∧ ∀ b, Q (base task) (F v) b true + 1/320 < Q (base task) (F v) b false := by
  obtain ⟨l, u⟩ := h v false
  obtain ⟨l', u'⟩ := h v true
  simp only [min_le_iff, mode_formula, hit, score_high, score_three_fifths] at l u l' u'
  constructor
  · constructor
    · rcases l with hl | hl <;>
        linarith only [hl, u', hv.1, hv.2, immediate_gap, entropy_margin]
    · rcases l' with hl | hl <;>
        linarith only [hl, u, hv.1, hv.2, immediate_gap, entropy_margin]
  · intro b
    cases b <;> simp only [mode_formula, hit, score_high, score_three_fifths] <;>
      rcases l with hl | hl <;>
        linarith only [hl, u', hv.1, hv.2, immediate_gap, entropy_margin]

theorem iterate_range {F : (Bool → ℝ) → Bool → ℝ} (h : Bracket F) (n : ℕ) :
    Range (F^[n] 0) := by
  induction n with
  | zero =>
    change 0 ≤ (0:ℝ) - 0 ∧ (0:ℝ) - 0 ≤ _
    constructor <;> linarith only [immediate_gap, entropy_margin]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (range_step h _ ih).1

/-- All horizons with at least two decisions prefer intervention. -/
theorem finite_gap {F : (Bool → ℝ) → Bool → ℝ} (h : Bracket F) (n : ℕ) (b : Bool) :
    Q (base task) (F^[n+1] 0) b true + 1/320 < Q (base task) (F^[n+1] 0) b false := by
  rw [Function.iterate_succ_apply']
  exact (range_step h _ (iterate_range h n)).2 b

theorem intensity_formula (v : Bool → ℝ) (b : Bool) :
    intensity v b = min 1 (max 0
      (1/2 + (Q (base task) v b false - Q (base task) v b true))) := by
  change min 1 (max 0 ((1/2:ℝ) - (Q (base task) v b true - Q (base task) v b false) /
    (2 * (1/2)))) = _
  congr 2
  ring

theorem first_gap :
    Q (base task) 0 false false < Q (base task) 0 false true := by
  simpa [mode_formula, hit, score_high] using immediate_gap

theorem reversal :
    intensity 0 false < 1/2 ∧
    (∀ n : ℕ, ∀ b, 1/2 + 1/320 < intensity (T^[n+1] 0) b) ∧
    (∀ b, 1/2 + 1/160 < intensity V b) := by
  simp only [intensity_formula]
  refine ⟨?_, ?_, ?_⟩
  · exact (min_le_right _ _).trans_lt
      (max_lt (by norm_num) (by linarith only [first_gap]))
  · intro n b
    exact lt_min (by norm_num) ((show _ < (1/2:ℝ) + _
      by linarith only [finite_gap joint_bracket n b]).trans_le (le_max_right _ _))
  · intro b
    exact lt_min (by norm_num) ((show _ < (1/2:ℝ) + _
      by linarith only [infinite_gap b]).trans_le (le_max_right _ _))

/-- The existing sophisticated selector takes the number of *future*
steps as its argument. Zero therefore means a single decision. -/
theorem sophisticated_reversal :
    sophisticatedEFEAction (finite (base task)) 0 (some false) = false ∧
    ∀ n : ℕ, ∀ b, sophisticatedEFEAction (finite (base task)) (n+1) (some b) = true := by
  constructor
  · have h := sophisticatedEFEAction_le (finite (base task)) 0 (some false) false
    rw [expected_branch, expected_branch, finite_transfer, Function.iterate_zero_apply] at h
    cases he : sophisticatedEFEAction (finite (base task)) 0 (some false) with
    | false => rfl
    | true => rw [he] at h; exact (first_gap.not_ge h).elim
  · intro n b
    have h := sophisticatedEFEAction_le (finite (base task)) (n+1) (some b) true
    rw [expected_branch, expected_branch, finite_transfer] at h
    cases he : sophisticatedEFEAction (finite (base task)) (n+1) (some b) with
    | false =>
      rw [he] at h
      change Q (base task) (pure^[n+1] 0) b false ≤ Q (base task) (pure^[n+1] 0) b true at h
      linarith only [finite_gap pure_bracket n b, h]
    | true => rfl

theorem initial_bound {F : (Bool → ℝ) → Bool → ℝ} (h : Bracket F) :
    dist 0 (F 0) ≤ 1 := by
  apply (dist_pi_le_iff zero_le_one).mpr
  intro b
  have he (a : Bool) : 0 ≤ Q (base task) 0 b a ∧ Q (base task) 0 b a ≤ 1 := by
    have hs : hit b a ∈ Set.Icc (0:ℝ) 1 := by cases b <;> cases a <;> norm_num [hit]
    simp only [mode_formula, Pi.zero_apply, sub_zero, mul_zero, add_zero, score]
    exact ⟨sub_nonneg.mpr Real.binEntropy_le_log_two, by
      linarith only [Real.binEntropy_nonneg hs.1 hs.2,
        Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]⟩
  have hl := (le_min (he false).1 (he true).1).trans (h 0 b).1
  rw [Real.dist_eq, Pi.zero_apply, zero_sub, abs_neg, abs_of_nonneg hl]
  linarith only [(h 0 b).2, (he false).2, (he true).2]

/-- A common conservative cutoff for the two different Bellman operators. -/
theorem residual_small {A Y : Type*} [Fintype Y] (M : Model Bool A Y) (H : Attained M)
    (hd : M.discount = 9/10) (h : Bracket (bellman M H)) (n : ℕ) (hn : 90 ≤ n) :
    let v := (bellman M H)^[n] 0
    18 * dist v (bellman M H v) < 1/320 := by
  have hg := (contraction M H).toLipschitzWith.dist_iterate_succ_le_geometric 0 n
  rw [Function.iterate_succ_apply'] at hg
  change _ ≤ dist 0 (bellman M H 0) * M.discount ^ n at hg
  have h₁ := hg.trans (mul_le_mul_of_nonneg_right (initial_bound h) (pow_nonneg M.nonneg n))
  rw [one_mul, hd] at h₁
  have hpow : (9/10:ℝ)^n ≤ (9/10:ℝ)^(90:ℕ) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have h₂ := h₁.trans hpow
  apply lt_of_le_of_lt (b := 18 * (9/10:ℝ)^(90:ℕ))
  · exact mul_le_mul_of_nonneg_left h₂ (by norm_num)
  · norm_num

/-- The finite trial values pass the residual test itself, independently
of the direct proof of optimality for the limiting policy. -/
theorem joint_certificate (n : ℕ) (hn : 90 ≤ n) (b : Bool) :
    let v := T^[n] 0
    1/2 + 18 * dist v (T v) < intensity v b := by
  have hs := residual_small (joint task) (attained task) rfl joint_bracket n hn
  apply (add_lt_add_right hs (1/2)).trans
  cases n with
  | zero => omega
  | succ n => exact reversal.2.1 n b

theorem mode_certificate (n : ℕ) (hn : 90 ≤ n) (b : Bool) :
    let v := pure^[n] 0
    18 * dist v (pure v) < Q (base task) v b false - Q (base task) v b true := by
  have hs := residual_small (base task) (finite_attained _) rfl pure_bracket n hn
  apply hs.trans
  cases n with
  | zero => omega
  | succ n => exact lt_sub_iff_add_lt'.mpr (finite_gap pure_bracket n b)

/-- The pure recursion has an explicit value. In both states the optimal
mode is true, so only a pair of linear equations remains. -/
theorem pure_value (b : Bool) :
    optimalValue (base task) (finite_attained _) b =
      10 * score (2/5) + (if b then 720/263 else 920/263) * (score (1/20) - score (2/5)) := by
  have l := stationary_eq (base task) (finite_attained _) false
  have r := stationary_eq (base task) (finite_attained _) true
  simp only [pure_mode, mode_formula, hit, score_high, score_three_fifths] at l r
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> linarith only [l, r]

theorem sophisticated_closed_limit (b : Bool) :
    Tendsto (fun n ↦ sophisticatedEFEValue (finite (base task)) n (some b)) atTop
      (𝓝 (10 * score (2/5) +
        (if b then 720/263 else 920/263) * (score (1/20) - score (2/5)))) := by
  rw [← pure_value]
  exact pure_limit b

/-- Every policy starting with the myopic intensity in state false either
diverges to positive infinity or incurs a strictly positive excess loss.
Later decisions may use the entire preceding observation history. -/
theorem myopic_loss (π : Policy Bool (Action Bool) (Bool × Bool))
    (h : ((π [] false).1 : ℝ) = intensity 0 false) :
    Tendsto (fun n ↦ rollout (joint task) π 0 n [] false) atTop atTop ∨
      ∃ r : ℝ, V false + 1/51200 < r ∧
        Tendsto (fun n ↦ rollout (joint task) π 0 n [] false) atTop (𝓝 r) := by
  rcases competitor task π false with hd | ⟨r, hr, ht⟩
  · exact Or.inl hd
  have he : ((π [] false).1 : ℝ) - intensity V false < -(1/160) := by
    linarith only [h, reversal.1, reversal.2.2 false]
  have hs : 1/51200 < (1/2:ℝ) * (((π [] false).1 : ℝ) - intensity V false)^2 := by
    nlinarith only [he, sq_nonneg (((π [] false).1 : ℝ) - intensity V false + 1/160)]
  have hn := quad_nonneg task.weight task.positive ((π [] false).2 - (decision task V false).2)
  change V false + 1/2 * (((π [] false).1 : ℝ) - intensity V false)^2 +
    quad task.weight ((π [] false).2 - (decision task V false).2) ≤ r at hr
  exact Or.inr ⟨r, by linarith only [hs, hn, hr], ht⟩

end

end FilterActions.Examples.ActiveSeries
