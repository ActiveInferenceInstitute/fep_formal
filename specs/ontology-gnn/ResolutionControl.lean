module
public import FepSketches.state_resolution
public import FepSketches.compositions.average_control

@[expose] public section

/-!
# State resolution and adaptive average-cost decisions

The controller can have infinitely many actions and beliefs. Each action
specifies a finite experiment and a policy in that experiment. Coarsening
changes the estimated stage objective only. The continuation uses the
original report law and belief dynamics. The residual certificates use
bounded trial functions. The final section assumes an exact Bellman bias.
-/

namespace FEPComposed.ResolutionControl

open FEP FEP.ActiveInference FEP.FiniteInformation FEP.StateResolution
open FEPComposed.AverageControl Filter
open FEPComposed.DiscountedControl (Model Policy)
open scoped Topology

noncomputable section

variable {B U Y P S O Z : Type*} [Fintype Y] [Fintype P] [Fintype S]
  [Fintype O] [Fintype Z] {M : Model B U Y}

/-- An action-specific finite forecast and a stochastic grouping. The fee
is evaluated at full resolution, e.g. a cost of changing inventory. -/
structure Forecast (M : Model B U Y) (P S O Z : Type*) [Fintype P]
    [Fintype S] [Fintype O] [Fintype Z] where
  experiment : B → U → GenerativeModel P S O
  choice : B → U → P
  grouping : B → U → FiniteKernel S Z
  fallback : B → U → Z → FiniteLaw S
  fee : B → U → ℝ
  supported : ∀ b a y, 0 < predictedOutcome (experiment b a) (choice b a) y →
    0 < (experiment b a).preferences y
  exact_stage : ∀ b a, M.stage b a =
    fee b a + expectedFreeEnergy (experiment b a) (choice b a)

variable (D : Forecast M P S O Z)

/-- The continuation is common to the exact and pooled action comparisons. -/
def score (v : B → ℝ) (b : B) (a : U) : ℝ :=
  D.fee b a + pooled (D.experiment b a) (D.choice b a) (D.grouping b a)
    (D.fallback b a) + expect M v b a

/-- Residual uncertainty of the predicted state given its cell. -/
def uncertainty (b : B) (a : U) : ℝ :=
  let r := predictedState (D.experiment b a) (D.choice b a)
  entropy r - mutualInformation ((D.grouping b a).joint r)

theorem score_interval (v : B → ℝ) (b : B) (a : U) :
    step M v b a ≤ score D v b a ∧
    score D v b a ≤ step M v b a + uncertainty D b a := by
  have bounds := pooled_bounds (D.experiment b a) (D.choice b a) (D.grouping b a)
    (D.fallback b a) (D.supported b a)
  unfold score step uncertainty
  rw [D.exact_stage]
  constructor <;> linarith only [bounds.1, bounds.2]

/-! ## Trial functions without an optimality equation

The upper test concerns the proposed controller. A lower test must cover
every competing action, including actions never visited by the controller.
The trial function, endpoints and policy may change between certificates.
-/

/-- Strict separation certifies a fine one-step comparison at this trial
function. It says nothing by itself about long-run optimality. -/
theorem strict_step (v : B → ℝ) (b : B) (a u : U)
    (sep : score D v b a < score D v b u - uncertainty D b u) :
    step M v b a < step M v b u := by
  linarith only [(score_interval D v b a).1, (score_interval D v b u).2, sep]

/-- A residual interval tested on pooled scores alone. No compactness,
attainment, stationary selector or exact Bellman bias is required. -/
structure Band (π : Policy B U Y) where
  trial : B → ℝ
  left : ℝ
  right : ℝ
  lo : ℝ
  hi : ℝ
  bounds : ∀ b, trial b ∈ Set.Icc left right
  floor : ∀ b a, lo + trial b ≤ score D trial b a - uncertainty D b a
  ceiling : ∀ h b, score D trial b (π h b) ≤ hi + trial b

section Certificates

variable {D} {π σ : Policy B U Y}

/-- Keep the initial trial value on both sides. It cancels when the
policies start at the same belief. -/
theorem band_totals (C : Band D π) (other : Policy B U Y) (n : ℕ) (b : B) :
    n*C.lo + C.trial b - C.right ≤ total M other n b ∧
    total M π n b ≤ n*C.hi + C.trial b - C.left := by
  constructor
  · apply lower M C.lo C.right C.trial (fun x ↦ (C.bounds x).2) _ other
    intro x a
    linarith only [C.floor x a, (score_interval D C.trial x a).2]
  · apply upper M C.hi C.left C.trial (fun x ↦ (C.bounds x).1) π
    exact fun h x ↦ (score_interval D C.trial x (π h x)).1.trans (C.ceiling h x)

/-- One trial span suffices, even against history-dependent rivals. -/
theorem band_regret (C : Band D π) (other : Policy B U Y) (n : ℕ) (b : B) :
    total M π n b - total M other n b ≤
      n*(C.hi - C.lo) + (C.right - C.left) := by
  obtain ⟨lo, hi⟩ := band_totals C other n b
  rw [mul_sub]
  linarith only [lo, hi]

/-- The same threshold works for every initial belief and rival. -/
theorem eventual_band (C : Band D π) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ b,
      (∀ other, C.lo - δ < average M other b n) ∧ average M π b n < C.hi + δ := by
  have low := (affine_limit C.lo (C.left - C.right)).eventually
    (lt_mem_nhds (sub_lt_self C.lo hδ))
  have high := (affine_limit C.hi (C.right - C.left)).eventually
    (gt_mem_nhds (lt_add_of_pos_right C.hi hδ))
  filter_upwards [low, high] with n hn hm
  intro b
  constructor
  · intro other
    apply lt_of_lt_of_le hn
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    linarith only [(C.bounds b).1, (band_totals C other n b).1]
  · apply lt_of_le_of_lt _ hm
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    linarith only [(C.bounds b).2, (band_totals C π n b).2]

/-- Even certificates for different policies with unrelated trial functions
must overlap. An actual initial belief rules out vacuous certificates. -/
theorem bands_overlap (C : Band D π) (E : Band D σ) (b : B) : C.lo ≤ E.hi := by
  by_contra! h
  have hδ : 0 < (C.lo - E.hi) / 2 := by linarith
  obtain ⟨n, h₁, h₂⟩ := ((eventual_band C hδ).and (eventual_band E hδ)).exists
  linarith only [(h₁ b).1 σ, (h₂ b).2]

end Certificates

/-- Supremum of certified lower endpoints. Use with a certificate and an
initial belief so the supremum has a nonempty, bounded domain. -/
def certifiedGain : ℝ :=
  sSup {r | ∃ (π : Policy B U Y) (C : Band D π), C.lo = r}

/-- Finite-horizon optimum in average units. The infimum can be unattained. -/
def horizonValue (M : Model B U Y) (b : B) (n : ℕ) : ℝ :=
  sInf (Set.range fun π : Policy B U Y ↦ average M π b n)

section Limits

variable {D} {π : Policy B U Y}

theorem gain_bracket (C : Band D π) (b : B) :
    C.lo ≤ certifiedGain D ∧ certifiedGain D ≤ C.hi := by
  let s := {r | ∃ (σ : Policy B U Y) (E : Band D σ), E.lo = r}
  have mem : C.lo ∈ s := ⟨π, C, rfl⟩
  have bound : ∀ r ∈ s, r ≤ C.hi := by
    rintro _ ⟨_, E, rfl⟩
    exact bands_overlap E C b
  exact ⟨le_csSup ⟨C.hi, bound⟩ mem, csSup_le ⟨_, mem⟩ bound⟩

/-- A single narrow band simultaneously controls the horizon infimum
and its witness policy for all sufficiently large horizons. -/
theorem band_accuracy (C : Band D π) {ε : ℝ} (width : C.hi - C.lo < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ b,
      certifiedGain D - ε ≤ horizonValue M b n ∧
      (∀ other, horizonValue M b n ≤ average M other b n) ∧
      average M π b n < certifiedGain D + ε := by
  filter_upwards [eventual_band C (sub_pos.mpr width)] with n hn
  intro b
  obtain ⟨lo, hi⟩ := hn b
  obtain ⟨gl, gh⟩ := gain_bracket C b
  have bound : ∀ r ∈ Set.range (fun σ : Policy B U Y ↦ average M σ b n),
      certifiedGain D - ε ≤ r := by
    rintro _ ⟨σ, rfl⟩
    linarith only [lo σ, gh]
  exact ⟨le_csInf ⟨_, π, rfl⟩ bound,
    fun σ ↦ csInf_le ⟨_, bound⟩ ⟨σ, rfl⟩, by linarith only [hi, gl]⟩

/-- Arbitrarily narrow certificates give uniform convergence of the
horizon values, even when no fixed policy witnesses all accuracies. -/
theorem uniform_value (D : Forecast M P S O Z)
    (narrow : ∀ ε : ℝ, 0 < ε → ∃ (π : Policy B U Y) (C : Band D π), C.hi - C.lo < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ b, |horizonValue M b n - certifiedGain D| < ε := by
  obtain ⟨π, C, width⟩ := narrow (ε/2) (half_pos hε)
  filter_upwards [band_accuracy C width] with n hn
  intro b
  obtain ⟨lo, bound, hi⟩ := hn b
  exact abs_lt.mpr ⟨by linarith only [lo, hε], by linarith only [bound π, hi, hε]⟩

/-- The certified gain is the greatest lower bound of all eventual
uniform upper targets. Each target uses one policy for every sufficiently
large horizon, with no requirement to attain the boundary itself. -/
theorem gain_isGLB (D : Forecast M P S O Z) (start : B)
    (narrow : ∀ ε : ℝ, 0 < ε → ∃ (π : Policy B U Y) (C : Band D π), C.hi - C.lo < ε) :
    IsGLB {r : ℝ | ∃ π : Policy B U Y, ∀ᶠ n : ℕ in atTop,
      ∀ b, average M π b n < r} (certifiedGain D) := by
  constructor
  · rintro r ⟨σ, below⟩
    by_contra! h
    obtain ⟨π, C, width⟩ := narrow _ (sub_pos.mpr h)
    obtain ⟨n, hx, hy⟩ := ((band_accuracy C width).and below).exists
    obtain ⟨lo, bound, _⟩ := hx start
    linarith only [lo, bound σ, hy start]
  · intro r hr
    by_contra! h
    obtain ⟨π, C, width⟩ := narrow _ (half_pos (sub_pos.mpr h))
    have target : r ≤ certifiedGain D + (r - certifiedGain D) / 2 := by
      apply hr
      refine ⟨π, ?_⟩
      filter_upwards [band_accuracy C width] with n hn
      exact fun b ↦ (hn b).2.2
    linarith

/-- For a fixed policy, narrowing certificates imply convergence of its own
expected average. The spans need not be uniformly bounded across trials. -/
theorem policy_gain (D : Forecast M P S O Z) (π : Policy B U Y)
    (narrow : ∀ ε : ℝ, 0 < ε → ∃ C : Band D π, C.hi - C.lo < ε) (b : B) :
    Tendsto (average M π b) atTop (𝓝 (certifiedGain D)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨C, width⟩ := narrow (ε/2) (half_pos hε)
  filter_upwards [band_accuracy C width] with n hn
  obtain ⟨lo, bound, hi⟩ := hn b
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith only [lo, bound π, hε], by linarith only [hi, hε]⟩

end Limits

/-! ## A continuous action set with no minimizing selector

With one belief and one report, actions on the open positive ray pay
their own value. The fee offsets the fixed singleton experiment. Every
constant positive action loses asymptotically to a decreasing sequence.
-/

abbrev Payment := {x : ℝ // 0 < x}

def certain : FiniteLaw Unit := ⟨fun _ ↦ 1, by simp, by simp⟩

def certainKernel : FiniteKernel Unit Unit := ⟨fun _ _ ↦ 1, by simp, by simp⟩

def cashModel : Model Unit Payment Unit where
  observation := fun _ _ ↦ certain
  update := fun _ _ _ ↦ ()
  stage := fun _ a ↦ a.val
  discount := 0
  nonneg := le_rfl
  lt_one := zero_lt_one

def cashExperiment : GenerativeModel Unit Unit Unit :=
  ⟨certain, fun _ ↦ certainKernel, certainKernel, certain, certain⟩

def cashForecast : Forecast cashModel Unit Unit Unit Unit where
  experiment := fun _ _ ↦ cashExperiment
  choice := fun _ _ ↦ ()
  grouping := fun _ _ ↦ certainKernel
  fallback := fun _ _ _ ↦ certain
  fee := fun _ a ↦ a.val - expectedFreeEnergy cashExperiment ()
  supported := by simp [cashExperiment, certain]
  exact_stage := by simp [cashModel]

/-- Constant positive payments give explicit bands with left endpoint zero. -/
def cashBand (a : Payment) : Band cashForecast (fun _ _ ↦ a) := by
  have exactScore (b : Unit) (a : Payment) :
      score cashForecast 0 b a = a.val ∧ uncertainty cashForecast b a ≤ 0 := by
    have hun : uncertainty cashForecast b a ≤ 0 := by
      unfold uncertainty
      dsimp only
      apply sub_nonpos.mpr
      apply le_trans _ (mutualInformation_nonneg _)
      exact (entropy_le_log_card _).trans (by simp)
    obtain ⟨lo, hi⟩ := score_interval cashForecast 0 b a
    have he : step cashModel 0 b a = a.val := by simp [step, expect, cashModel]
    exact ⟨by linarith only [lo, hi, hun, he], hun⟩
  refine ⟨0, 0, 0, 0, a.val, ?_, ?_, ?_⟩
  · simp
  · intro b u
    obtain ⟨eq, neg⟩ := exactScore b u
    simp only [Pi.zero_apply, add_zero]
    linarith only [u.property, eq, neg]
  · intro h b
    simpa only [Pi.zero_apply, add_zero] using (exactScore b a).1.le

theorem cash_narrow (ε : ℝ) (hε : 0 < ε) :
    ∃ (π : Policy Unit Payment Unit) (C : Band cashForecast π), C.hi - C.lo < ε := by
  refine ⟨_, cashBand ⟨ε/2, half_pos hε⟩, ?_⟩
  change ε/2 - 0 < ε
  linarith

theorem cash_gain : certifiedGain cashForecast = 0 := by
  apply le_antisymm
  · by_contra! h
    have hi := (gain_bracket (cashBand ⟨_, half_pos h⟩) ()).2
    change certifiedGain cashForecast ≤ certifiedGain cashForecast / 2 at hi
    linarith
  · exact (gain_bracket (cashBand ⟨1, zero_lt_one⟩) ()).1

/-- The best average is an infimum, even at a fixed horizon. -/
theorem cash_value (n : ℕ) : horizonValue cashModel () n = 0 := by
  have lowerBound : ∀ r ∈ Set.range (fun π : Policy Unit Payment Unit ↦
      average cashModel π () n), 0 ≤ r := by
    rintro _ ⟨π, rfl⟩
    apply div_nonneg _ (Nat.cast_nonneg n)
    have h := (band_totals (cashBand ⟨1, zero_lt_one⟩) π n ()).1
    simpa [cashBand] using h
  apply le_antisymm
  · by_contra! h
    let a : Payment := ⟨_, half_pos h⟩
    let π : Policy Unit Payment Unit := fun _ _ ↦ a
    have le : horizonValue cashModel () n ≤ average cashModel π () n :=
      csInf_le ⟨0, lowerBound⟩ ⟨π, rfl⟩
    have high : total cashModel π n () ≤ n*a.val := by
      simpa [cashBand, π] using (band_totals (cashBand a) π n ()).2
    have upperBound : average cashModel π () n ≤ a.val := by
      cases n with
      | zero => simp [average, a.property.le]
      | succ n =>
        apply (div_le_iff₀ (by positivity : 0 < ((n+1 : ℕ) : ℝ))).2
        rwa [mul_comm]
    exact (not_le_of_gt (half_lt_self h)) (le.trans upperBound)
  · exact le_csInf ⟨_, fun _ _ ↦ (⟨1, zero_lt_one⟩ : Payment), rfl⟩ lowerBound

/-- Every finite, positive horizon has strictly positive cost for every policy. -/
theorem cash_unattained (π : Policy Unit Payment Unit) (n : ℕ) :
    horizonValue cashModel () (n+1) < average cashModel π () (n+1) := by
  rw [cash_value]
  apply div_pos _ (by positivity)
  suffices ∀ h, 0 < bill cashModel cashModel.stage π 0 (n+1) h () from this []
  induction n with
  | zero =>
    intro h
    simpa [bill, cashModel] using (π h ()).property
  | succ n ih =>
    intro h
    rw [bill]
    simp only [Fintype.sum_unique, cashModel, certain, one_mul]
    exact add_pos (π h ()).property (ih _)

/-- A stationary feedback on the one-point belief space pays its
strictly positive action at every positive horizon. -/
theorem cash_stationary (f : Unit → Payment) (n : ℕ) :
    average cashModel (FEPComposed.DiscountedControl.feedback f) () (n+1) =
      (f ()).val := by
  have cost (k : ℕ) (h : List (Unit × Payment × Unit)) :
      bill cashModel cashModel.stage (FEPComposed.DiscountedControl.feedback f)
        0 k h () = k * (f ()).val := by
    induction k generalizing h with
    | zero => simp [bill]
    | succ k ih =>
      rw [bill]
      simp only [Fintype.sum_unique, cashModel, certain, one_mul,
        FEPComposed.DiscountedControl.feedback, Nat.cast_succ] at ih ⊢
      rw [ih]
      ring
  rw [average, total, cost]
  exact (div_eq_iff (by positivity : ((n+1 : ℕ) : ℝ) ≠ 0)).mpr (mul_comm _ _)

/-- The ACOE cannot be solved by any real gain and feedback. -/
theorem cash_no_solution (g : ℝ) (v : Unit → ℝ) (f : Unit → Payment) :
    ¬ Solution cashModel g v f := by
  intro sol
  let u : Payment := ⟨(f ()).val / 2, half_pos (f ()).property⟩
  have h := (sol.achieves ()).trans_le (sol.optimal () u)
  simp [step, expect, cashModel, certain, u] at h
  exact (not_le_of_gt (half_lt_self (f ()).property)) h

/-- A single history policy, valid for every horizon, pays a geometric tail. -/
def halving : Policy Unit Payment Unit :=
  fun h _ ↦ ⟨(1/2 : ℝ)^(h.length + 1), by positivity⟩

theorem halving_bill (n : ℕ) (h : List (Unit × Payment × Unit)) :
    bill cashModel cashModel.stage halving 0 n h () ≤ (1/2 : ℝ)^h.length := by
  induction n generalizing h with
  | zero => simp [bill]
  | succ n ih =>
    have tail := ih (h ++ [((), halving h (), ())])
    rw [bill]
    simp only [Fintype.sum_unique, cashModel, certain, one_mul, List.length_append,
      List.length_cons, List.length_nil, Nat.zero_add] at tail ⊢
    apply le_trans (add_le_add le_rfl tail)
    simp only [halving, pow_succ]
    linarith

/-- A vanishing payment schedule attains the average despite nonattainment
at each finite positive horizon. -/
theorem halving_optimal :
    Tendsto (average cashModel halving ()) atTop (𝓝 (certifiedGain cashForecast)) := by
  rw [cash_gain]
  apply limit_of_bounds cashModel 0 0 1 halving ()
  · intro n
    simpa using lower cashModel 0 0 0 (by simp)
      (fun b a ↦ by simpa [step, expect, cashModel] using a.property.le) halving n ()
  · intro n
    simpa [total] using halving_bill n []

variable {g : ℝ} {v : B → ℝ} {f : B → U} (sol : Solution M g v f)

include sol

/-- Only the benchmark action needs a precision guarantee. -/
theorem adaptive_gap (b : B) (a : U) (ε : ℝ)
    (approx : score D v b a ≤ score D v b (f b) + ε) :
    0 ≤ gap M g v b a ∧ gap M g v b a ≤ uncertainty D b (f b) + ε := by
  refine ⟨sub_nonneg.mpr (sol.optimal b a), ?_⟩
  unfold gap
  linarith only [(score_interval D v b a).1, (score_interval D v b (f b)).2,
    sol.achieves b, approx]

/-- A strict fine margin certifies exact action agreement, including
against competitors with a different grouping. -/
theorem strict_choice (b : B) (a : U) (ε : ℝ)
    (approx : score D v b a ≤ score D v b (f b) + ε)
    (margin : ∀ u, u ≠ f b → uncertainty D b (f b) + ε < gap M g v b u) :
    a = f b := by
  by_contra h
  exact (not_lt_of_ge (adaptive_gap D sol b a ε approx).2) (margin a h)

variable (π : Policy B U Y) (ε : B → ℝ)
  (approx : ∀ h b, score D v b (π h b) ≤ score D v b (f b) + ε b)

include approx

/-- The expected precision budget follows the actual policy, even off the
optimal path. The bound compares against every history-dependent rival. -/
theorem finite_regret (C : ℝ) (hv : ∀ b, |v b| ≤ C)
    (other : Policy B U Y) (n : ℕ) (b : B) :
    total M π n b - total M other n b ≤
      bill M (fun x _ ↦ uncertainty D x (f x) + ε x) π 0 n [] b + 2*C := by
  have hi := bill_mono M M.stage M.stage π (fun _ ↦ -C) v
    (fun _ _ ↦ le_rfl) (fun x ↦ (abs_le.mp (hv x)).1) n [] b
  rw [bill_shift, telescope M g v] at hi
  have bud := bill_mono M (gap M g v) (fun x _ ↦ uncertainty D x (f x) + ε x)
    π 0 0 (fun h x ↦ (adaptive_gap D sol x (π h x) (ε x) (approx h x)).2)
    (fun _ ↦ le_rfl) n [] b
  have lo := lower M g C v (fun x ↦ (abs_le.mp (hv x)).2) sol.optimal other n b
  unfold total at *
  linarith only [lo, hi, bud]

/-- Mistakes at rare beliefs may persist. Vanishing expected budget per
step suffices for convergence of the actual expected average cost. -/
theorem sublinear_budget (b : B)
    (small : Tendsto (fun n : ℕ ↦
      bill M (fun x _ ↦ uncertainty D x (f x) + ε x) π 0 n [] b / n)
        atTop (𝓝 0)) :
    Tendsto (average M π b) atTop (𝓝 g) := by
  obtain ⟨C,hC⟩ := sol.bounded
  have upperLimit := (optimal_average sol b).add
    (small.add (tendsto_const_div_atTop_nhds_zero_nat (2*C)))
  rw [zero_add, add_zero] at upperLimit
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (affine_limit g (v b - C)) upperLimit
  · intro n
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    rw [← add_sub_assoc]
    exact lower M g C v (fun x ↦ (abs_le.mp (hC x)).2) sol.optimal π n b
  intro n
  simp only [average, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  linarith only [finite_regret D sol π ε approx C hC
    (FEPComposed.DiscountedControl.feedback f) n b]

end
end FEPComposed.ResolutionControl
