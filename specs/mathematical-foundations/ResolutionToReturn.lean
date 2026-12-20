import DiscountedControl
import ObservationLimit
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Designing observation resolution for a discounted loss target

The scalar results characterize a sufficient certificate. The final
comparison theorems connect planning at each history to finite execution.
A planner may adapt its partition and its model to the reported history.
-/

namespace FEP.ResolutionToReturn
noncomputable section

open Filter
open scoped Topology

variable {β c x y τ s d : ℝ}

/-- The untruncated rational bound, with argument x on the log-odds scale. -/
def estimate (β c x : ℝ) : ℝ :=
  β * (Real.exp x - 1 + 2*c) / (Real.exp x - 1 + 2*(1-β))

/-- Closed-form bound on normalized discounted discrepancy. -/
def certificate (β c x : ℝ) : ℝ := min β (estimate β c x)

private theorem denom_pos (hβ : β < 1) (hx : 0 ≤ x) :
    0 < Real.exp x - 1 + 2*(1-β) := by
  linarith [Real.one_le_exp_iff.mpr hx]

theorem certificate_range (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hc : 0 ≤ c) (hx : 0 ≤ x) :
    certificate β c x ∈ Set.Icc (0 : ℝ) β :=
  ⟨le_min hβ.1 (div_nonneg (mul_nonneg hβ.1 (by
    linarith [Real.one_le_exp_iff.mpr hx])) (denom_pos hβ.2 hx).le), min_le_left _ _⟩

theorem at_zero (β c : ℝ) : certificate β c 0 = min β (β * c / (1 - β)) := by
  simp only [certificate, estimate, Real.exp_zero, sub_self, zero_add]
  rw [mul_left_comm, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

theorem saturated (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hc : 1 - β ≤ c) (hx : 0 ≤ x) :
    certificate β c x = β := by
  apply min_eq_left
  rw [estimate, le_div_iff₀ (denom_pos hβ.2 hx)]
  exact mul_le_mul_of_nonneg_left (by linarith) hβ.1

theorem unsaturated (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hc : c ≤ 1 - β) (hx : 0 ≤ x) :
    certificate β c x = estimate β c x := by
  apply min_eq_right
  rw [estimate, div_le_iff₀ (denom_pos hβ.2 hx)]
  exact mul_le_mul_of_nonneg_left (by linarith) hβ.1

theorem order_iff (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hc : c < 1 - β)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    certificate β c x ≤ certificate β c y ↔ x ≤ y := by
  have hb : β ∈ Set.Ico (0 : ℝ) 1 := ⟨hβ.1.le,hβ.2⟩
  have hp := mul_pos hβ.1 (sub_pos.mpr hc)
  rw [unsaturated hb hc.le hx, unsaturated hb hc.le hy, estimate, estimate,
    div_le_div_iff₀ (denom_pos hβ.2 hx) (denom_pos hβ.2 hy)]
  constructor
  · intro h
    apply Real.exp_le_exp.mp
    apply le_of_mul_le_mul_left _ hp
    linarith only [h]
  · intro h
    linarith only [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) hp.le]

/-- A target below the trivial cap has an exact additive budget test. -/
theorem budget_iff (hβ : β < 1) (ht : τ < β) (hx : 0 ≤ x) :
    certificate β c x ≤ τ ↔
      β*c + (β-τ)*(Real.exp x - 1)/2 ≤ τ*(1-β) := by
  rw [certificate, min_le_iff, or_iff_right ht.not_ge, estimate,
    div_le_iff₀ (denom_pos hβ hx)]
  constructor <;> intro h <;> linarith

/-- Largest permitted log-scale error in the feasible region. -/
def logBudget (β c τ : ℝ) : ℝ := Real.log (1 + 2*(τ*(1-β) - β*c)/(β-τ))

theorem feasible_iff (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (ht : τ < β) :
    (∃ x : ℝ, 0 ≤ x ∧ certificate β c x ≤ τ) ↔ c ≤ τ*(1-β)/β := by
  rw [le_div_iff₀ hβ.1]
  constructor
  · rintro ⟨x,hx,h⟩
    rw [budget_iff hβ.2 ht hx] at h
    linarith only [h, mul_nonneg (sub_nonneg.mpr ht.le)
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hx))]
  · intro h
    refine ⟨0, le_rfl, (budget_iff hβ.2 ht le_rfl).mpr ?_⟩
    simpa [mul_comm] using h

theorem inverse_iff (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (ht : τ < β) (hx : 0 ≤ x) :
    certificate β c x ≤ τ ↔ c ≤ τ*(1-β)/β ∧ x ≤ logBudget β c τ := by
  by_cases hc : c ≤ τ*(1-β)/β
  · have hw := (le_div_iff₀ hβ.1).mp hc
    have hp : 0 < 1 + 2*(τ*(1-β) - β*c)/(β-τ) :=
      add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg
        (mul_nonneg (by norm_num) (by linarith)) (sub_nonneg.mpr ht.le))
    rw [and_iff_right hc, logBudget, Real.le_log_iff_exp_le hp,
      ← sub_le_iff_le_add', le_div_iff₀ (sub_pos.mpr ht), budget_iff hβ.2 ht hx]
    constructor <;> intro h <;> linarith
  · have hn : ¬certificate β c x ≤ τ :=
      fun h => hc ((feasible_iff hβ ht).mp ⟨x,hx,h⟩)
    simp [hc, hn]

theorem at_budget (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (ht : τ < β)
    (hc : c ≤ τ*(1-β)/β) :
    0 ≤ logBudget β c τ ∧ certificate β c (logBudget β c τ) = τ := by
  have hw := (le_div_iff₀ hβ.1).mp hc
  have hp : 1 ≤ 1 + 2*(τ*(1-β) - β*c)/(β-τ) :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num) (by linarith))
      (sub_nonneg.mpr ht.le))
  have hn : 0 ≤ logBudget β c τ := Real.log_nonneg hp
  have he : (Real.exp (logBudget β c τ) - 1)*(β-τ) = 2*(τ*(1-β)-β*c) := by
    rw [logBudget, Real.exp_log (zero_lt_one.trans_le hp), add_sub_cancel_left,
      div_mul_cancel₀ _ (sub_pos.mpr ht).ne']
  refine ⟨hn, ?_⟩
  rw [certificate, show estimate β c (logBudget β c τ) = τ from ?_, min_eq_right ht.le]
  rw [estimate, div_eq_iff (denom_pos hβ.2 hn).ne']
  linarith only [he]

theorem mesh_iff (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (ht : τ < β) (hs : 0 < s) (hd : 0 ≤ d) :
    certificate β c (s*d) ≤ τ ↔ c ≤ τ*(1-β)/β ∧ d ≤ logBudget β c τ / s := by
  rw [inverse_iff hβ ht (mul_nonneg hs.le hd), le_div_iff₀ hs, mul_comm d s]

theorem zero_slope_iff (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (ht : τ < β) (d : ℝ) :
    certificate β c (0*d) ≤ τ ↔ c ≤ τ*(1-β)/β := by
  rw [zero_mul, budget_iff hβ.2 ht le_rfl, le_div_iff₀ hβ.1]
  simp [mul_comm]

theorem boundary_iff (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (ht : τ < β) (hx : 0 ≤ x) :
    certificate β (τ*(1-β)/β) x ≤ τ ↔ x = 0 := by
  rw [inverse_iff hβ ht hx, and_iff_right le_rfl, logBudget,
    mul_div_cancel₀ _ hβ.1.ne']
  simp [hx, le_antisymm_iff]

/-- At the critical scale the horizon penalty has an exact profile. -/
theorem critical_scaling (hβ : β ∈ Set.Ico (0 : ℝ) 1) {κ : ℝ} (hκ : 0 ≤ κ) (η : ℝ) :
    certificate β (η * (1-β)) (Real.log (1 + 2*κ*(1-β))) =
      β * min 1 ((κ+η)/(1+κ)) := by
  have hp := sub_pos.mpr hβ.2
  have hr : 0 < 1 + 2*κ*(1-β) := by positivity
  rw [certificate, estimate, Real.exp_log hr, mul_min_of_nonneg _ _ hβ.1, mul_one]
  congr 1
  rw [show 1 + 2*κ*(1-β) - 1 + 2*(1-β) = 2*(1-β)*(1+κ) by ring]
  field_simp
  ring

/-- Optimal global Lipschitz constant of the certificate in the log-scale error. -/
def rate (β c : ℝ) : ℝ := max 0 (β*(1-β-c) / (2*(1-β)^2))

private def speed (β c x : ℝ) : ℝ :=
  2*β*(1-β-c)*Real.exp x / (Real.exp x - 1 + 2*(1-β))^2

private theorem has_speed (hβ : β < 1) (hx : 0 ≤ x) :
    HasDerivAt (estimate β c) (speed β c x) x := by
  have h := (Real.hasDerivAt_exp x).sub_const 1
  convert ((h.add_const (2*c)).const_mul β).div
    (h.add_const (2*(1-β))) (denom_pos hβ hx).ne' using 1
  · rfl
  unfold speed
  ring

private theorem speed_le (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hc : c ≤ 1-β) (hx : 0 ≤ x) :
    ‖speed β c x‖ ≤ rate β c := by
  have hb := hβ.1
  have hd := sub_pos.mpr hβ.2
  have ht := sub_nonneg.mpr hc
  have hp := denom_pos hβ.2 hx
  have hx' := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hx)
  rw [Real.norm_eq_abs, speed, abs_of_nonneg (by positivity)]
  refine le_trans ?_ (le_max_right _ _)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h : 4*(1-β)^2*Real.exp x ≤ (Real.exp x - 1 + 2*(1-β))^2 := by
    linarith only [sq_nonneg (Real.exp x - 1),
      mul_nonneg (mul_nonneg hb hd.le) hx']
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hb ht)]

theorem certificate_lipschitz (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |certificate β c x - certificate β c y| ≤ rate β c * |x-y| := by
  rcases le_total c (1-β) with hc|hc
  · rw [unsaturated hβ hc hx, unsaturated hβ hc hy, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
    exact (convex_Ici (𝕜 := ℝ) (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := speed β c) (fun _ h => (has_speed hβ.2 h).hasDerivWithinAt)
      (fun _ h => speed_le hβ hc h) hy hx
  · rw [saturated hβ hc hx, saturated hβ hc hy, sub_self, abs_zero]
    exact mul_nonneg (le_max_left _ _) (abs_nonneg _)

theorem optimal_rate_iff (hβ : β ∈ Set.Ico (0 : ℝ) 1) :
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      |certificate β c x - certificate β c y| ≤ s * |x-y|) ↔ rate β c ≤ s := by
  constructor
  · intro h
    have hs : 0 ≤ s := by
      simpa using (abs_nonneg _).trans (h 1 0 zero_le_one le_rfl)
    refine max_le hs ?_
    rcases le_total c (1-β) with hc|hc
    · have hp : speed β c 0 = β*(1-β-c) / (2*(1-β)^2) := by
        simp only [speed, Real.exp_zero, sub_self, zero_add, mul_one]
        have ht := sub_pos.mpr hβ.2
        field_simp
      rw [← hp]
      refine le_of_tendsto (has_speed hβ.2 le_rfl).tendsto_slope_zero_right ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      rw [zero_add, smul_eq_mul, inv_mul_le_iff₀ ht']
      have hu := (le_abs_self _).trans (h t 0 ht'.le le_rfl)
      rw [unsaturated hβ hc ht'.le, unsaturated hβ hc le_rfl,
        sub_zero, abs_of_pos ht', mul_comm s] at hu
      exact hu
    · exact (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hβ.1 (sub_nonpos.mpr hc)) (by positivity)).trans hs
  · intro h x y hx hy
    exact (certificate_lipschitz hβ hx hy).trans (mul_le_mul_of_nonneg_right h (abs_nonneg _))

theorem linear_bound (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hx : 0 ≤ x) :
    certificate β c x ≤ min β (β*c/(1-β)) + rate β c * x := by
  have h := (le_abs_self _).trans (certificate_lipschitz (c := c) hβ hx le_rfl)
  rw [sub_zero, abs_of_nonneg hx, at_zero] at h
  linarith

/-- Total error relative to the remaining discount mass. -/
def scaledError (β c x : ℝ) : ℝ := (c + x/2) / (1-β)

theorem two_sided (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hc : 0 ≤ c) (hx : 0 ≤ x) :
    let a := scaledError β c x
    β*a/(1+a) ≤ certificate β c x ∧ certificate β c x ≤ β*a := by
  intro a
  have hb := hβ.1
  have hd := sub_pos.mpr hβ.2
  have hn : 0 ≤ a := by unfold a scaledError; positivity
  have hs : a * (1-β) = c + x/2 := div_mul_cancel₀ _ hd.ne'
  obtain ⟨h₀,h₁⟩ := certificate_range hβ hc hx
  constructor
  · rw [div_le_iff₀ (by positivity)]
    rcases h₁.eq_or_lt with h|h
    · rw [h]
      linarith
    have hm := (budget_iff hβ.2 h hx).mp le_rfl
    have hf : 0 ≤ (β - certificate β c x) * (Real.exp x - 1 - x) :=
      mul_nonneg (sub_nonneg.mpr h.le) (by linarith only [Real.add_one_le_exp x])
    apply le_of_mul_le_mul_right _ hd
    linarith only [hm, hf, mul_nonneg h₀ hc,
      congrArg (β * ·) hs, congrArg (certificate β c x * ·) hs]
  · have hr : rate β c ≤ β / (2*(1-β)) := by
      refine max_le (by positivity) ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_nonneg (mul_nonneg hb hc) hd.le]
    refine (linear_bound hβ hx).trans ((add_le_add (min_le_right _ _)
      (mul_le_mul_of_nonneg_right hr hx)).trans_eq ?_)
    unfold a scaledError
    field_simp

/-- The closed-form guarantee vanishes at long horizons exactly when the
combined error divided by 1 - β vanishes. -/
theorem vanishing_iff {b e u : ℕ → ℝ} (hb : ∀ n, b n ∈ Set.Ico (0 : ℝ) 1)
    (he : ∀ n, 0 ≤ e n) (hu : ∀ n, 0 ≤ u n) (h : Tendsto b atTop (𝓝 1)) :
    Tendsto (fun n => certificate (b n) (e n) (u n)) atTop (𝓝 0) ↔
      Tendsto (fun n => scaledError (b n) (e n) (u n)) atTop (𝓝 0) := by
  let a := fun n => scaledError (b n) (e n) (u n)
  let f := fun n => certificate (b n) (e n) (u n)
  have ha (n : ℕ) : 0 ≤ a n :=
    div_nonneg (add_nonneg (he n) (div_nonneg (hu n) (by norm_num)))
      (sub_nonneg.mpr (hb n).2.le)
  constructor
  · intro hf
    have hlim : Tendsto (fun n => 4 * f n) atTop (𝓝 0) := by
      simpa [f] using hf.const_mul 4
    refine squeeze_zero' (Eventually.of_forall ha) ?_ hlim
    filter_upwards [h.eventually_const_le (show (1:ℝ)/2 < 1 by norm_num),
      hf.eventually_le_const (show (0:ℝ) < 1/4 by norm_num)] with n hn hm
    have hp : 0 < 1 + a n := add_pos_of_pos_of_nonneg zero_lt_one (ha n)
    have hlow : b n * a n ≤ f n * (1 + a n) :=
      (div_le_iff₀ hp).mp (two_sided (hb n) (he n) (hu n)).1
    change a n ≤ 4 * f n
    change f n ≤ 1/4 at hm
    linarith only [hlow, mul_le_mul_of_nonneg_right hn (ha n),
      mul_le_mul_of_nonneg_right hm (ha n)]
  · intro hu'
    refine squeeze_zero (fun n => (certificate_range (hb n) (he n) (hu n)).1)
      (fun n => (two_sided (hb n) (he n) (hu n)).2) ?_
    simpa using h.mul hu'

theorem certificate_eq (hβ : β < 1) (hx : 0 ≤ x) :
    let ρ := 2 / (Real.exp x + 1)
    certificate β c x = min β (β * (1 - ρ + ρ * c) / (1 - β * ρ)) := by
  intro ρ
  have hp : 0 < Real.exp x + 1 := by positivity
  have he := denom_pos hβ hx
  have hr : 0 < 1 - β * ρ := by
    rw [sub_pos, show ρ = 2 / (Real.exp x + 1) from rfl, ← mul_div_assoc, div_lt_iff₀ hp]
    linarith only [he]
  rw [certificate, estimate]
  congr 1
  rw [div_eq_div_iff he.ne' hr.ne']
  unfold ρ
  field_simp
  ring

/-! ## Planning and execution -/

open MeasureTheory ObservationLimit MixtureRecovery AdaptiveRecovery PolicyStability
  DiscountedControl Replanning ControlledMarkov

variable {Ω I A X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [Fintype I] [Fintype A] [Fintype X] {γ u v : ℝ}

def agreement (γ u v : ℝ) := 2 / (Real.exp (|γ| * (u + 2*v)) + 1)

theorem agreement_range (hu : 0 ≤ u) (hv : 0 ≤ v) :
    agreement γ u v ∈ Set.Icc (0 : ℝ) 1 := by
  have hh := Real.one_le_exp_iff.mpr (mul_nonneg (abs_nonneg γ)
    (show 0 ≤ u + 2*v by linarith))
  unfold agreement
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

theorem overlap_from_cells (D : Cells μ I) (M : Model μ A X)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : Osc D M.preference u)
    (hk : ∀ z, Osc D (M.likelihood z) v) :
    agreement γ u v ≤ overlap (posterior M γ (score M))
      (posterior M γ (adjustedScore D M)) := by
  let p := posterior M γ (score M)
  let q := posterior M γ (adjustedScore D M)
  let r := Real.exp (|γ| * (u + 2*v))
  have hr : 1 ≤ r := Real.one_le_exp_iff.mpr
    (mul_nonneg (abs_nonneg γ) (by linarith))
  have hp (j : A) : 0 < p j ↔ 0 < M.prior j := boltzmannPosterior_pos_iff _ _ _
  have hq (j : A) : 0 < q j ↔ 0 < M.prior j := boltzmannPosterior_pos_iff _ _ _
  have ratio (a b : A) : p a * q b ≤ r^2 * (q a * p b) := by
    by_cases ha : 0 < p a
    case neg =>
      rw [le_antisymm (not_lt.mp ha) (p.nonneg a), zero_mul]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (q.nonneg a) (p.nonneg b))
    by_cases hb : 0 < q b
    case neg =>
      rw [le_antisymm (not_lt.mp hb) (q.nonneg b), mul_zero]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (q.nonneg a) (p.nonneg b))
    have hqa := (hq a).mpr ((hp a).mp ha)
    have hpb := (hp b).mpr ((hq b).mp hb)
    have H : -(|γ| * (2 * (u + 2*v))) ≤ Real.log (q a / q b) - Real.log (p a / p b) :=
      (abs_le.mp (odds_error D M γ a b ((hp a).mp ha) ((hq b).mp hb) h hk)).1
    rw [Real.log_div hqa.ne' hb.ne', Real.log_div ha.ne' hpb.ne'] at H
    unfold r
    rw [sq, ← Real.exp_add, ← Real.log_le_log_iff (mul_pos ha hb)
          (mul_pos (Real.exp_pos _) (mul_pos hqa hpb)), Real.log_mul ha.ne' hb.ne',
          Real.log_mul (Real.exp_pos _).ne' (mul_pos hqa hpb).ne', Real.log_exp,
          Real.log_mul hqa.ne' hpb.ne']
    linarith only [H]
  have hh := le_trans (le_abs_self _) (mixture_bound p q r hr ratio (excess p q)
    (fun a => by unfold excess; split <;> simp))
  rw [excess_eq] at hh
  change 2 / (r + 1) ≤ overlap p q
  rw [div_le_iff₀ (by linarith)]
  rw [le_div_iff₀ (by linarith)] at hh
  linarith only [hh]

variable {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]

/-- Continuous planner. Action priors can have zeros. -/
def exactPolicy (γ : ℝ) (M : History A Y → Model μ A X) (t : History A Y) :=
  posterior (M t) γ (score (M t))

variable {J : History A Y → Type*} [∀ t, Fintype (J t)]

/-- Histogram planner with cell-volume adjustment and an adaptive alphabet. -/
def histogramPolicy (γ : ℝ) (D : ∀ t, Cells μ (J t))
    (M : History A Y → Model μ A X) (t : History A Y) :=
  posterior (M t) γ (adjustedScore (D t) (M t))

/-- Only histories reached along common actions and positive nominal reports
need the planning and matched-charge estimates. -/
theorem regional_bound (D : ∀ t, Cells μ (J t)) (M : History A Y → Model μ A X)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (T : A → FiniteKernel S S) (K : A → FiniteKernel S Y) (G : A → FiniteKernel Y Z)
    (hc : 0 ≤ c) (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (R : History A Y → FiniteLaw S → Prop)
    (h : ∀ t p, R t p → Osc (D t) (M t).preference u)
    (hk : ∀ t p, R t p → ∀ z, Osc (D t) ((M t).likelihood z) v)
    (matched : ∀ t p, R t p →
      ∑ a, min (exactPolicy γ M t a) (histogramPolicy γ D M t a) *
        charge ((T a).predictive p) (K a) (G a) ≤
        overlap (exactPolicy γ M t) (histogramPolicy γ D M t) * c)
    (closed : ∀ t p, R t p → ∀ a y,
      0 < min (exactPolicy γ M t a) (histogramPolicy γ D M t a) →
      let q := (T a).predictive p
      0 < (K a).predictive q y → R ((a,y)::t) (PolicyTrees.sensedBelief q (K a) y q))
    (loss : ℕ → History A Y → S → ℝ)
    (hl : ∀ n t x, loss n t x ∈ Set.Icc (0 : ℝ) 1)
    (t : History A Y) (p : FiniteLaw S) (hr : R t p) :
    (1 - β) * |gap T K G (exactPolicy γ M) (histogramPolicy γ D M) loss t p β| ≤
      certificate β c (|γ| * (u + 2*v)) := by
  have hx : 0 ≤ |γ| * (u + 2*v) := by positivity
  rw [certificate_eq hβ.2 hx]
  refine uniform_discounted_bound T K G _ _ loss t p hl ?_ hr hβ (agreement_range hu hv) hc
  exact ⟨fun j w r => overlap_from_cells (D j) (M j) hu hv (h j w r) (hk j w r),
    matched, closed⟩

/-- A fixed partition and uniform charge bound on all actions and nominal laws. -/
theorem resolution_to_return (D : Cells μ I) (M : History A Y → Model μ A X)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : ∀ t, Osc D (M t).preference u)
    (hk : ∀ t z, Osc D ((M t).likelihood z) v)
    (T : A → FiniteKernel S S) (K : A → FiniteKernel S Y) (G : A → FiniteKernel Y Z)
    (hc : 0 ≤ c) (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (he : ∀ (a : A) (p : FiniteLaw S), charge ((T a).predictive p) (K a) (G a) ≤ c)
    (loss : ℕ → History A Y → S → ℝ)
    (hl : ∀ n t x, loss n t x ∈ Set.Icc (0 : ℝ) 1)
    (t : History A Y) (p : FiniteLaw S) :
    (1 - β) * |gap T K G (exactPolicy γ M) (histogramPolicy γ (fun _ => D) M) loss t p β| ≤
      certificate β c (|γ| * (u + 2*v)) := by
  refine regional_bound (fun _ => D) M hu hv T K G hc hβ (fun _ _ => True)
    (fun j _ _ => h j) (fun j _ _ => hk j) ?_ (by intros; trivial) loss hl t p trivial
  intro j w _
  rw [overlap, Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (he a w)
    (le_min ((exactPolicy γ M j).nonneg a) ((histogramPolicy γ (fun _ => D) M j).nonneg a))

open scoped NNReal
variable [PseudoMetricSpace Ω] {L B : ℝ≥0}

theorem mesh_to_return (D : Cells μ I) (M : History A Y → Model μ A X)
    (hd : 0 ≤ d) (mesh : Mesh D d)
    (hq : ∀ t, LipschitzWith L (fun w => Real.log ((M t).preference.f w)))
    (hk : ∀ t z, LipschitzWith B (fun w => Real.log (((M t).likelihood z).f w)))
    (T : A → FiniteKernel S S) (K : A → FiniteKernel S Y) (G : A → FiniteKernel Y Z)
    (hc : 0 ≤ c) (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (he : ∀ (a : A) (p : FiniteLaw S), charge ((T a).predictive p) (K a) (G a) ≤ c)
    (loss : ℕ → History A Y → S → ℝ)
    (hl : ∀ n t x, loss n t x ∈ Set.Icc (0 : ℝ) 1)
    (t : History A Y) (p : FiniteLaw S) :
    (1 - β) * |gap T K G (exactPolicy γ M) (histogramPolicy γ (fun _ => D) M) loss t p β| ≤
      certificate β c (|γ| * ((L : ℝ) + 2*B) * d) := by
  rw [mul_assoc, add_mul, mul_assoc (2 : ℝ)]
  exact resolution_to_return D M (mul_nonneg L.coe_nonneg hd) (mul_nonneg B.coe_nonneg hd)
    (fun j => osc_of_mesh D _ mesh (hq j)) (fun j z => osc_of_mesh D _ mesh (hk j z))
    T K G hc hβ he loss hl t p

/-- A feasible design controls actual losses. The log budget
form avoids dividing by a possibly zero precision. -/
theorem mesh_target (D : Cells μ I) (M : History A Y → Model μ A X)
    (hd : 0 ≤ d) (mesh : Mesh D d)
    (hq : ∀ t, LipschitzWith L (fun w => Real.log ((M t).preference.f w)))
    (hk : ∀ t z, LipschitzWith B (fun w => Real.log (((M t).likelihood z).f w)))
    (T : A → FiniteKernel S S) (K : A → FiniteKernel S Y) (G : A → FiniteKernel Y Z)
    (hc : 0 ≤ c) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (he : ∀ (a : A) (p : FiniteLaw S), charge ((T a).predictive p) (K a) (G a) ≤ c)
    (loss : ℕ → History A Y → S → ℝ)
    (hl : ∀ n t x, loss n t x ∈ Set.Icc (0 : ℝ) 1)
    (t : History A Y) (p : FiniteLaw S) (ht : τ < β)
    (hc' : c ≤ τ*(1-β)/β) (hd' : |γ| * ((L : ℝ) + 2*B) * d ≤ logBudget β c τ) :
    (1 - β) * |gap T K G (exactPolicy γ M) (histogramPolicy γ (fun _ => D) M) loss t p β| ≤ τ :=
  (mesh_to_return D M hd mesh hq hk T K G hc ⟨hβ.1.le,hβ.2⟩ he loss hl t p).trans
    ((inverse_iff hβ ht (by positivity)).mpr ⟨hc',hd'⟩)

/-- The histogram alphabet, precision, discount and execution garbling may
vary along the sequence. No nesting or limit of the discounts is required. -/
theorem mesh_limit {W : ℕ → Type*} [∀ n, Fintype (W n)]
    (D : ∀ n, Cells μ (W n)) (M : History A Y → Model μ A X)
    {δ b e g : ℕ → ℝ} (hd : ∀ n, 0 ≤ δ n) (mesh : ∀ n, Mesh (D n) (δ n))
    (hq : ∀ t, LipschitzWith L (fun w => Real.log ((M t).preference.f w)))
    (hk : ∀ t z, LipschitzWith B (fun w => Real.log (((M t).likelihood z).f w)))
    (T : A → FiniteKernel S S) (K : A → FiniteKernel S Y) (G : ℕ → A → FiniteKernel Y Z)
    (hc : ∀ n, 0 ≤ e n) (hb : ∀ n, b n ∈ Set.Ico (0 : ℝ) 1)
    (he : ∀ n (a : A) (p : FiniteLaw S), charge ((T a).predictive p) (K a) (G n a) ≤ e n)
    (loss : ℕ → History A Y → S → ℝ)
    (hl : ∀ n t x, loss n t x ∈ Set.Icc (0 : ℝ) 1)
    (t : History A Y) (p : FiniteLaw S)
    (hs : Tendsto (fun n => scaledError (b n) (e n) (|g n| * ((L : ℝ) + 2*B) * δ n))
      atTop (𝓝 0)) :
    Tendsto (fun n => (1-b n) * gap T K (G n) (exactPolicy (g n) M)
      (histogramPolicy (g n) (fun _ => D n) M) loss t p (b n)) atTop (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hs
  have hx := mul_nonneg (mul_nonneg (abs_nonneg (g n))
    (show 0 ≤ (L : ℝ) + 2 * B by positivity)) (hd n)
  have hn := sub_nonneg.mpr (hb n).2.le
  rw [sub_zero, Real.norm_eq_abs, abs_mul, abs_of_nonneg hn]
  refine (mesh_to_return (D n) M (hd n) (mesh n) hq hk T K (G n) (hc n) (hb n)
    (he n) loss hl t p).trans ((two_sided (hb n) (hc n) hx).2.trans ?_)
  exact mul_le_of_le_one_left
    (div_nonneg (add_nonneg (hc n) (div_nonneg hx (by norm_num))) hn) (hb n).2.le

end
end FEP.ResolutionToReturn
