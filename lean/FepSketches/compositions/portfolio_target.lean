module
public import FepSketches.compositions.portfolio_choice
public import FepSketches.compositions.portfolio_control

@[expose] public section

/-!
# An explicit policy when the conditional mean does not vary

A compact static problem with fees switched off supplies the target.
Rebalance to it once and keep it. Both proportional and quadratic costs
are paid on the first move. They may be arbitrarily large without changing
the limiting gain. With proportional costs alone, the triangle inequality
also proves the stronger bias equation for this immediate rebalance.
-/

namespace FEPComposed.PortfolioTarget

open FEP FEPComposed.PortfolioControl FEPComposed.PortfolioImpact
open FEPComposed.PortfolioChoice FEPComposed.AverageControl
open FEPComposed.NonlinearAverage (plant gain)
open FEPComposed.NonlinearSensor (myopic)
open FEPComposed.DiscountedControl (feedback Policy)
open Finset hiding expect
open Filter
open scoped Topology NNReal

noncomputable section

variable {I : Type} [Fintype I] (t : Terms I)

def holding (q : Holdings I) := penalty t (pos q) - ∑ i, pos q i * t.up i

def target (q : Holdings I) : Prop := ∀ r, holding t q ≤ holding t r

theorem objectives (s : State I) (a : Action I) :
    cost t (mass s) (pos s.2) (pos a.2) =
      objective t.risk t.riskLoad t.fee t.slip (forecast t (mass s)) (pos s.2) (pos a.2) := rfl

theorem frictionless (q : Holdings I) :
    objective t.risk t.riskLoad 0 0 t.up 0 (pos q) = holding t q := by
  simp [holding, objective, penalty, friction]

theorem target_exists : ∃ q, target t q := by
  obtain ⟨x,hx⟩ := exists_box t.risk t.riskLoad 0 0 t.up 0 (fun _ ↦ -1) (fun _ ↦ 1)
    (fun _ ↦ by norm_num)
  let q : Holdings I := fun i ↦ ⟨x i, hx.1.1 i, hx.1.2 i⟩
  refine ⟨q, fun r ↦ ?_⟩
  rw [← frictionless, ← frictionless]
  exact minimum t.risk t.riskLoad 0 0 t.up 0 hx (pos r)
    ⟨fun i ↦ (r i).property.1, fun i ↦ (r i).property.2⟩

def policy (q : Holdings I) (s : State I) : Action I := (myopic s.1, q)

def charge (s : State I) (q : Holdings I) :=
  (t.weight : ℝ) * friction t.fee t.slip (pos s.2) (pos q)

theorem charge_nonneg (s : State I) (q : Holdings I) : 0 ≤ charge t s q :=
  mul_nonneg t.weight.coe_nonneg (friction_nonneg _ _ _ _)

theorem charge_triangle (hz : t.slip = 0) (s : State I) (a : Action I)
    (y : Bool) (q : Holdings I) :
    charge t s q ≤ charge t s a.2 + charge t ((base t).update s a y) q := by
  simp only [charge, base, hz, friction, Pi.zero_apply, NNReal.coe_zero, zero_mul, add_zero]
  rw [← mul_add, ← sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ t.weight.coe_nonneg
  apply sum_le_sum
  intro i _
  rw [← mul_add, add_comm |pos a.2 i - pos s.2 i|]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (t.fee i).coe_nonneg

def rent (q : Holdings I) := gain + t.weight * holding t q

def bias (v : NonlinearFeedback.State → ℝ) (q : Holdings I) (s : State I) :=
  v s.1 + charge t s q

variable (h : t.down = t.up)

include h in
theorem stage (s : State I) (a : Action I) :
    (base t).stage s a = plant.stage s.1 a.1 + t.weight * holding t a.2 +
      charge t s a.2 := by
  have hf : forecast t (mass s) = t.up := by
    funext i
    unfold forecast
    rw [h]
    ring
  simp only [base, cost, hf, holding, charge]
  ring

include h in
theorem step_eq (v : NonlinearFeedback.State → ℝ) (q : Holdings I) (s : State I)
    (a : Action I) :
    step (base t) (bias t v q) s a = step plant v s.1 a.1 + t.weight * holding t a.2 +
      charge t s a.2 + charge t (s.1, a.2) q := by
  rw [step, stage t h, step, expect, expect]
  simp only [base, bias, charge, mul_add, sum_add_distrib, ← sum_mul, FiniteLaw.sum_one, one_mul]
  ring

variable {q : Holdings I} (hq : target t q)
    {v : C(NonlinearFeedback.State, ℝ)} (H : SensorLimit.Bias v)

include h H in
theorem achieves (q : Holdings I) (s : State I) :
    step (base t) (bias t v q) s (policy q s) = rent t q + bias t v q s := by
  rw [step_eq t h]
  simp only [policy, H.equation.achieves, bias, rent, charge, friction_self, mul_zero]
  ring

include h hq H in
theorem floor (s : State I) (a : Action I) :
    rent t q + v s.1 ≤ step (base t) (fun b ↦ v b.1) s a := by
  rw [step, stage t h]
  change _ ≤ _ + expect plant v s.1 a.1
  have hs := H.equation.optimal s.1 a.1
  rw [step] at hs
  unfold rent
  linarith only [hs, mul_le_mul_of_nonneg_left (hq a.2) t.weight.coe_nonneg,
    charge_nonneg t s a.2]

include h hq H in
theorem finite (π : Policy (State I) (Action I) Bool) (n : ℕ) (s : State I) :
    n * rent t q + v s.1 - 1/85 ≤ total (base t) π n s ∧
    total (base t) (feedback (policy q)) n s ≤ n * rent t q + v s.1 + charge t s q := by
  constructor
  · exact lower (base t) _ _ _ (fun b ↦ (SensorLimit.bias_le H b.1).trans
      (NonlinearAverage.potential_bounds b.1).2) (floor t h hq H) π n s
  rw [add_assoc, ← sub_zero (n * rent t q + _)]
  exact upper (base t) _ 0 (bias t v q)
    (fun b ↦ add_nonneg (SensorLimit.bias_nonneg H _) (charge_nonneg t b q))
    (feedback (policy q)) (fun _ b ↦ (achieves t h H q b).le) n s

include h hq in
theorem average_target (p : Impact I) (s : State I) :
    Tendsto (average (joint t p) (feedback (policy q)) s) atTop (𝓝 (rent t q)) := by
  obtain ⟨v,H⟩ := SensorLimit.bias_exists
  apply (PotentialControl.average_iff (base t) (fun b ↦ reserve t p b.2)
    (C := cap t p) (fun b ↦ by
      rw [abs_of_nonneg (reserve_range t p b.2).1]
      exact (reserve_range t p b.2).2) _ _ _).mpr
  apply limit_of_bounds _ _ (v s.1 - 1/85) (v s.1 + charge t s q)
  · intro n
    rw [← add_sub_assoc]
    exact (finite t h hq H (feedback (policy q)) n s).1
  intro n
  rw [← add_assoc]
  exact (finite t h hq H (feedback (policy q)) n s).2

include h hq in
theorem value_eq : value t = rent t q := by
  obtain ⟨v,H⟩ := SensorLimit.bias_exists
  obtain ⟨_,k,_,_,S⟩ := solved t
  refine le_antisymm ?_ ?_
  · let p : Impact I := ⟨0,0⟩
    obtain ⟨f,hf⟩ := common_feedback t
    obtain ⟨_,G⟩ := hf p
    exact gain_le_limit G _ (start I) _ (average_target t h hq p _)
  apply le_of_tendsto_of_tendsto' (affine_limit _ (v (start I).1 - 1/85))
    (optimal_average S (start I))
  intro n
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  rw [← add_sub_assoc]
  exact (finite t h hq H (feedback k) n _).1

include h hq H in
theorem bias_solution (hz : t.slip = 0) :
    Solution (base t) (rent t q) (bias t v q) (policy q) := by
  refine ⟨?_, ?_, achieves t h H q⟩
  · have hc : Continuous (bias t v q) := by
      have hv := v.continuous.comp (continuous_fst (Y := Holdings I))
      have hd : Continuous (fun s : State I ↦ charge t s q) := by
        unfold charge
        apply continuous_const.mul
        apply continuous_finsetSum
        intro i _
        have ho : Continuous (fun s : State I ↦ pos s.2 i) :=
          continuous_subtypeVal.comp ((continuous_apply i).comp continuous_snd)
        exact (continuous_const.mul (continuous_const.sub ho).abs).add
          (continuous_const.mul ((continuous_const.sub ho).pow 2))
      exact hv.add hd
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact ⟨C, fun b ↦ by rw [← Real.norm_eq_abs]; exact hC b (Set.mem_univ _)⟩
  intro s a
  have ht : charge t s q ≤ charge t s a.2 + charge t (s.1,a.2) q :=
    charge_triangle t hz s a true q
  rw [step_eq t h, rent, bias]
  linarith only [H.equation.optimal s.1 a.1, ht,
    mul_le_mul_of_nonneg_left (hq a.2) t.weight.coe_nonneg]

end

end FEPComposed.PortfolioTarget
