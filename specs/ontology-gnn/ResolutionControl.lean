module
public import FepSketches.state_resolution
public import FepSketches.compositions.average_control

@[expose] public section

/-!
# State resolution and adaptive average-cost decisions

The controller can have infinitely many actions and beliefs. Each action
specifies a finite experiment and a policy in that experiment. Coarsening
changes the estimated stage objective only. The continuation uses the
original report law and belief dynamics. The Bellman bias is supplied.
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
