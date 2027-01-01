module
public import FepSketches.compositions.portfolio_control
public import FepSketches.compositions.portfolio_calibration

@[expose] public section

/-!
# From fitted conditional means to costs of deploying feedback

The two signal classes are supplied by the analyst. Interpolation is a
model for the expected move at a posterior mass. It does not identify a
latent state from the lag of an observed series. The robustness result
charges both model errors and the terminal effect of carried inventory.
-/

namespace FEPComposed.PortfolioTransfer

open FEPComposed.PortfolioControl FEPComposed.PortfolioCalibration
open FEPComposed.AverageControl
open FEPComposed.DiscountedControl (feedback Policy)
open Finset Filter
open scoped NNReal

noncomputable section

variable {I T : Type} [Fintype T] [Nonempty T]

def refit (t : Terms I) (u d : I → ℝ) : Terms I := {t with up := u, down := d}

def train (t : Terms I) (g : T → Bool) (X : T → I → ℝ) : Terms I :=
  refit t (fun i ↦ fit g (fun s ↦ X s i) true) (fun i ↦ fit g (fun s ↦ X s i) false)

theorem mixture_gap (x a b q : ℝ) :
    x*(a-q)^2+(1-x)*(b-q)^2 = (x*a+(1-x)*b-q)^2+x*(1-x)*(a-b)^2 := by
  ring

variable [Fintype I] (t : Terms I)

theorem projected (g : T → Bool) (X : T → I → ℝ) (q : I → ℝ) (x : ℝ) :
    project q (forecast (train t g X) x) =
      x * fit g (fun s ↦ project q (X s)) true +
      (1-x) * fit g (fun s ↦ project q (X s)) false := by
  rw [fit_project, fit_project]
  simp only [project, forecast, train, refit, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem projected_score (g : T → Bool) (X : T → I → ℝ) (q : I → ℝ) (a : Bool → ℝ) :
    grouped g (fun s ↦ project q (X s))
      (fun j ↦ project q (forecast (train t g X) (if j then 1 else 0))) ≤
    grouped g (fun s ↦ project q (X s)) a := by
  have h : (fun j : Bool ↦ project q (forecast (train t g X) (if j then 1 else 0))) =
      fit g (fun s ↦ project q (X s)) := by
    funext j
    cases j <;> simp [projected]
  rw [h]
  exact group_optimal _ _ _

theorem projected_dispersion (g : T → Bool) (X : T → I → ℝ) (q : I → ℝ) (x z : ℝ) :
    let f := fit g (fun s ↦ project q (X s))
    x * (f true - z)^2 + (1-x) * (f false - z)^2 =
      (project q (forecast (train t g X) x) - z)^2 + x*(1-x)*(f true-f false)^2 := by
  rw [projected]
  exact mixture_gap _ _ _ _

/-- A uniform bound on the difference between two stage costs transfers to
their optimal average costs. The report law and the inventory update agree. -/
theorem shift (r : Terms I) (ε : ℝ)
    (h : ∀ s a, (base t).stage s a - (base r).stage s a ≤ ε) :
    value t - value r ≤ ε := by
  obtain ⟨v,_,_,_,H⟩ := solved t
  obtain ⟨C,hC⟩ := H.bounded
  obtain ⟨_,k,_,_,G⟩ := solved r
  have hc : ∀ s a, value t - ε + v s ≤ step (base r) v s a := by
    intro s a
    have ht := H.optimal s a
    rw [step] at ht ⊢
    have he : expect (base t) v s a = expect (base r) v s a := rfl
    linarith only [ht, he, h s a]
  rw [sub_le_comm]
  apply le_of_tendsto_of_tendsto' (affine_limit _ (v (start I) - C))
    (optimal_average G (start I))
  intro n
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  rw [← add_sub_assoc]
  exact lower (base r) _ C v (fun s ↦ (abs_le.mp (hC s)).2) hc (feedback k) n (start I)

theorem stability (r : Terms I) (ε : ℝ)
    (h : ∀ s a, |(base t).stage s a - (base r).stage s a| ≤ ε) :
    |value t - value r| ≤ ε := by
  rw [abs_sub_le_iff]
  exact ⟨shift t r ε (fun s a ↦ (abs_sub_le_iff.mp (h s a)).1),
    shift r t ε (fun s a ↦ (abs_sub_le_iff.mp (h s a)).2)⟩

def error (u d : I → ℝ) : ℝ :=
  t.weight * ∑ i, max |t.up i - u i| |t.down i - d i|

theorem mixture_bound (x a b : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |x*a+(1-x)*b| ≤ max |a| |b| := by
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg hx.1, abs_mul, abs_of_nonneg (sub_nonneg.mpr hx.2)]
  have ha := mul_le_mul_of_nonneg_left (le_max_left |a| |b|) hx.1
  have hb := mul_le_mul_of_nonneg_left (le_max_right |a| |b|) (sub_nonneg.mpr hx.2)
  linarith only [ha,hb]

variable (u d : I → ℝ)

theorem stage_error (s : State I) (a : Action I) :
    |(base t).stage s a - (base (refit t u d)).stage s a| ≤ error t u d := by
  simp only [base, cost, penalty, forecast, refit, error]
  rw [add_sub_add_left_eq_sub, ← mul_sub, sub_sub_sub_cancel_left, abs_mul,
    abs_of_nonneg t.weight.coe_nonneg, abs_sub_comm, ← sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ t.weight.coe_nonneg
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [← mul_sub, add_sub_add_comm, ← mul_sub, ← mul_sub, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (position_bound a.2 i)).trans
    (mixture_bound _ _ _ ((BeliefPOMDP.law s.1).mass_mem_Icc true))

theorem value_error : |value t - value (refit t u d)| ≤ error t u d :=
  stability t (refit t u d) _ (stage_error t u d)

/-- The same feedback trained on t competes at every horizon with all
history policies after the emissions are refitted. Neither the comparator
nor the initial state needs to be chosen in advance. -/
theorem deployment :
    ∃ (k : State I → Action I) (C : ℝ), ∀ u' d' : I → ℝ, ∀ p : Impact I,
      ∀ π : Policy (State I) (Action I) Bool, ∀ n : ℕ, ∀ s : State I,
      total (joint (refit t u' d') p) (feedback k) n s -
        total (joint (refit t u' d') p) π n s ≤
          2*n*error t u' d' + C + cap t p := by
  obtain ⟨v,k,_,_,H⟩ := solved t
  obtain ⟨B,hB⟩ := H.bounded
  refine ⟨k,2*B,?_⟩
  intro m l p π n s
  let r := refit t m l
  have hs (b : State I) (a : Action I) :
      |step (base t) v b a - step (base r) v b a| ≤ error t m l := by
    have he : expect (base t) v b a = expect (base r) v b a := rfl
    rw [step,step,he,add_sub_add_right_eq_sub]
    exact stage_error t m l b a
  have lo := lower (base r) (value t - error t m l) B v
    (fun b ↦ (abs_le.mp (hB b)).2) (fun b a ↦ by
      linarith only [H.optimal b a, (abs_le.mp (hs b a)).2]) π n s
  have hi := upper (base r) (value t + error t m l) (-B) v
    (fun b ↦ (abs_le.mp (hB b)).1) (feedback k) (fun _ b ↦ by
      change step (base r) v b (k b) ≤ _
      linarith only [H.achieves b, (abs_le.mp (hs b (k b))).1]) n s
  have hp := PotentialControl.regret_span (base r) (fun b ↦ reserve r p b.2)
    (fun b ↦ reserve_range r p b.2) (feedback k) π n s
  change total (joint r p) _ n s - total (joint r p) π n s ≤ _ + cap r p
  unfold joint
  linarith only [lo,hi,(abs_le.mp hp).2]

end

end FEPComposed.PortfolioTransfer
