module
public import FepSketches.compositions.average_control
public import FepSketches.compositions.compact_control
public import FepSketches.compositions.discounted_efe

@[expose] public section

/-!
# Relating discounted and average costs

Two distinct mechanisms link the objectives. A bounded continuous bias
on the original process gives a rate for the normalized discounted value.
An observed independent restart instead changes the physical process and
makes a single discounted solution give an exact average-cost equation.
-/

namespace FEPComposed.GainBounds

open FEP FEPComposed.AverageControl FEPComposed.CompactControl
open Filter Finset
open scoped Topology

noncomputable section

variable {B U Y : Type*} [Fintype Y] (M : DiscountedControl.Model B U Y)

theorem expect_bound (h : B → ℝ) (C : ℝ) (hc : ∀ b, |h b| ≤ C) (b : B) (a : U) :
    |expect M h b a| ≤ C := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ y, M.observation b a y * C := by
      apply sum_le_sum
      intro y _
      rw [abs_mul, abs_of_nonneg ((M.observation b a).nonneg y)]
      exact mul_le_mul_of_nonneg_left (hc _) ((M.observation b a).nonneg y)
    _ = C := by rw [← sum_mul, FiniteLaw.sum_one, one_mul]

/-- A reset is itself a report and never terminates the process. -/
def restart (origin : B) : DiscountedControl.Model B U (Option Y) where
  observation b a := DiscountedEFE.survive M (M.observation b a)
  update b a y := y.elim origin (M.update b a)
  stage := M.stage
  discount := M.discount
  nonneg := M.nonneg
  lt_one := M.lt_one

theorem restart_step (origin : B) (v : B → ℝ) (b : B) (a : U) :
    step (restart M origin) v b a =
      (1 - M.discount) * v origin + DiscountedControl.Q M v b a := by
  unfold step AverageControl.expect DiscountedControl.Q DiscountedControl.backup
  rw [Fintype.sum_option]
  simp only [restart, DiscountedEFE.survive, Option.elim, mul_assoc, ← mul_sum]
  ring

variable [TopologicalSpace B] [CompactSpace B] [TopologicalSpace U]
  [CompactSpace U] [Nonempty U] (R : Regular M)

theorem restart_solution (origin : B) :
    Solution (restart M origin) ((1 - M.discount)*value M R origin)
      (value M R) (stationary M R) := by
  refine ⟨⟨‖value M R‖, fun b ↦ ?_⟩, ?_, ?_⟩
  · simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (value M R) b
  · intro b a
    rw [restart_step]
    exact add_le_add le_rfl (optimal_le M R b a)
  intro b
  rw [restart_step, ← stationary_eq]

theorem restart_limit (origin b : B) :
    Tendsto (average (restart M origin) (DiscountedControl.feedback (stationary M R)) b)
      atTop (𝓝 ((1 - M.discount)*value M R origin)) :=
  optimal_average (restart_solution M R origin) b

theorem restart_optimal (origin b : B) (r : ℝ) (hr : r < (1 - M.discount)*value M R origin) :
    ∀ᶠ n : ℕ in atTop, ∀ π : DiscountedControl.Policy B U (Option Y),
      r < average (restart M origin) π b n :=
  all_histories (restart_solution M R origin) b r hr

/-- The unmodified system. Lift a continuous relative value by the
infinite discounted sum of the average cost. -/
def liftBias (g : ℝ) (h : C(B, ℝ)) : C(B, ℝ) :=
  ⟨fun b ↦ h b + g / (1 - M.discount), h.continuous.add continuous_const⟩

omit [CompactSpace B] [TopologicalSpace U] [CompactSpace U] [Nonempty U] in
theorem defect (g : ℝ) (h : C(B, ℝ)) (b : B) (a : U) :
    DiscountedControl.Q M (liftBias M g h) b a - liftBias M g h b =
      gap M g h b a - (1-M.discount)*expect M h b a := by
  simp only [gap, step, AverageControl.expect, DiscountedControl.Q, DiscountedControl.backup, liftBias,
    ContinuousMap.coe_mk, mul_add, sum_add_distrib, ← sum_mul, FiniteLaw.sum_one]
  have h0 := sub_pos.mpr M.lt_one
  field_simp
  ring

theorem bias_residual (g : ℝ) (h : C(B, ℝ)) (f : B → U) (S : Solution M g h f) :
    dist (liftBias M g h) (bellman M R (liftBias M g h)) ≤ (1-M.discount)*‖h‖ := by
  have hp := sub_pos.mpr M.lt_one
  apply (ContinuousMap.dist_le (mul_nonneg hp.le (norm_nonneg h))).mpr
  intro b
  let w := liftBias M g h
  have k (a : U) : |(1-M.discount)*expect M h b a| ≤ (1-M.discount)*‖h‖ := by
    rw [abs_mul, abs_of_pos hp]
    apply mul_le_mul_of_nonneg_left _ hp.le
    exact expect_bound M h ‖h‖ (fun z ↦ by
      simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm h z) b a
  rw [Real.dist_eq, abs_sub_le_iff]
  constructor
  · rw [bellman_eq]
    let a := select M R w b
    have hg : 0 ≤ gap M g h b a := sub_nonneg.mpr (S.optimal b a)
    linarith only [hg, (abs_le.mp (k a)).2, defect M g h b a]
  have hg : gap M g h b (f b) = 0 := sub_eq_zero.mpr (S.achieves b)
  linarith only [hg, bellman_le M R w b (f b), (abs_le.mp (k (f b))).1, defect M g h b (f b)]

theorem bias_error (g : ℝ) (h : C(B, ℝ)) (f : B → U) (S : Solution M g h f) :
    dist (liftBias M g h) (value M R) ≤ ‖h‖ := by
  apply (residual_bound M R _).trans
  rw [div_le_iff₀ (sub_pos.mpr M.lt_one), mul_comm ‖h‖]
  exact bias_residual M R g h f S

/-- A uniform quantitative Abelian bound, valid at every starting state. -/
theorem gain_error (g : ℝ) (h : C(B, ℝ)) (f : B → U) (S : Solution M g h f) (b : B) :
    |(1-M.discount)*value M R b - g| ≤ 2*(1-M.discount)*‖h‖ := by
  have hd := (ContinuousMap.dist_apply_le_dist b).trans (bias_error M R g h f S)
  have h0 := sub_pos.mpr M.lt_one
  have hb : |h b| ≤ ‖h‖ := by
    simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm h b
  rw [Real.dist_eq, abs_le] at hd
  change -‖h‖ ≤ h b + g / (1-M.discount) - value M R b ∧
    h b + g / (1-M.discount) - value M R b ≤ ‖h‖ at hd
  have hl := mul_le_mul_of_nonneg_left hd.1 h0.le
  have hu := mul_le_mul_of_nonneg_left hd.2 h0.le
  rw [mul_sub, mul_add, mul_div_cancel₀ _ h0.ne'] at hl hu
  rw [abs_le]
  constructor <;> linarith only [hl, hu,
    mul_le_mul_of_nonneg_left (abs_le.mp hb).1 h0.le,
    mul_le_mul_of_nonneg_left (abs_le.mp hb).2 h0.le]

end

end FEPComposed.GainBounds
