import PolicyDistortion

/-!
# Bounding the response of a policy mixture

A finite proof of the sharp Hilbert to total variation inequality for
unit-interval tests, applied to the policy distortion identity. The
exponential form avoids introducing hyperbolic functions.
-/

open FEP.ActiveInference FEP.PolicyDistortion ObservationLoss

namespace FEP.PolicyStability
noncomputable section

variable {A X Y Z : Type*} [Fintype A] [Fintype X] [Fintype Y] [Fintype Z]

def average (p : FiniteLaw A) (f : A → ℝ) : ℝ := ∑ a, p a * f a

/-- A pairwise ratio constraint descends through every randomized binary test. -/
theorem compress (p q : FiniteLaw A) (c : ℝ) (h : ∀ a b, p a * q b ≤ c * (q a * p b))
    (f : A → ℝ) (hf : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1) :
    average p f * (1 - average q f) ≤ c * (average q f * (1 - average p f)) := by
  have expand (r s : FiniteLaw A) : average r f * (1 - average s f) =
      ∑ a, ∑ b, r a * s b * (f a * (1 - f b)) := by
    have hc : 1 - average s f = ∑ b, s b * (1 - f b) := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, s.sum_one, average]
    rw [hc, average, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring
  rw [expand, expand, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  rw [← mul_assoc c]
  exact mul_le_mul_of_nonneg_right (h a b) (mul_nonneg (hf a).1 (sub_nonneg.mpr (hf b).2))

/-- The slack includes a nonnegative multiple of the squared distance
from the segment of complementary Bernoulli parameters. -/
theorem binary_bound {x y r : ℝ} (hr : 1 ≤ r) (hx : x ≤ 1) (hy : 0 ≤ y)
    (hc : x * (1 - y) ≤ r ^ 2 * (y * (1 - x))) : x - y ≤ (r - 1) / (r + 1) := by
  have H : (1 + (x - y)) ^ 2 ≤ (r * (1 - (x - y))) ^ 2 := by
    have h := mul_nonneg (show 0 ≤ r ^ 2 - 1 by nlinarith) (sq_nonneg (x+y-1))
    linarith only [h, hc]
  have le : 1 + (x - y) ≤ r * (1 - (x - y)) := by
    have h := mul_nonneg (show 0 ≤ r by linarith) (show 0 ≤ 1 - (x - y) by linarith)
    nlinarith only [h, H]
  rw [le_div_iff₀ (show 0 < r + 1 by linarith)]
  linarith only [le]

/-- No division by a mass, so zero-probability policies are harmless. -/
theorem mixture_bound (p q : FiniteLaw A) (r : ℝ) (hr : 1 ≤ r)
    (h : ∀ a b, p a * q b ≤ r ^ 2 * (q a * p b))
    (f : A → ℝ) (hf : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1) :
    |average p f - average q f| ≤ (r - 1) / (r + 1) := by
  have upper (s : FiniteLaw A) : average s f ≤ 1 :=
    (Finset.sum_le_sum (s := Finset.univ) fun a _ =>
      mul_le_of_le_one_right (s.nonneg a) (hf a).2).trans s.sum_one.le
  have lower (s : FiniteLaw A) : 0 ≤ average s f :=
    Finset.sum_nonneg fun a _ => mul_nonneg (s.nonneg a) (hf a).1
  have rev : ∀ a b, q a * p b ≤ r ^ 2 * (p a * q b) := by
    intro a b
    rw [mul_comm (q a), mul_comm (p a)]
    exact h b a
  rw [abs_sub_le_iff]
  exact ⟨binary_bound hr (upper p) (lower q) (compress p q _ h f hf),
    binary_bound hr (upper q) (lower p) (compress q p _ rev f hf)⟩

variable (M : GenerativeModel A X Y) (G : FiniteKernel Y Z) (γ : ℝ)
  (h : FullSupport M) (k : FullSupport (report M G))

/-- A bound on scaled distortion differences on the prior support
controls the change in every bounded policy average. -/
theorem policy_bound (d : ℝ) (hd : 0 ≤ d)
    (osc : ∀ a b, 0 < M.policyPrior a → 0 < M.policyPrior b →
      γ * (distortion M G a - distortion M G b) ≤ d)
    (f : A → ℝ) (hf : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1) :
    |average (policyPosterior γ M h) f - average (policyPosterior γ (report M G) k) f| ≤
      (Real.exp (d / 2) - 1) / (Real.exp (d / 2) + 1) := by
  let p := policyPosterior γ M h
  let q := policyPosterior γ (report M G) k
  refine mixture_bound p q _ (Real.one_le_exp_iff.mpr (by linarith)) ?_ f hf
  intro a b
  by_cases ha : 0 < p a
  case neg =>
    rw [le_antisymm (not_lt.mp ha) (p.nonneg a), zero_mul]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (q.nonneg a) (p.nonneg b))
  by_cases hb : 0 < q b
  case neg =>
    rw [le_antisymm (not_lt.mp hb) (q.nonneg b), mul_zero]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (q.nonneg a) (p.nonneg b))
  have ha' := (posterior_pos_iff M γ h a).mp ha
  have hb' : 0 < M.policyPrior b := (posterior_pos_iff _ γ k b).mp hb
  have hqa : 0 < q a := (posterior_pos_iff _ γ k a).mpr ha'
  have hpb : 0 < p b := (posterior_pos_iff M γ h b).mpr hb'
  have H : Real.log (q a / q b) = Real.log (p a / p b) -
      γ * (distortion M G a - distortion M G b) := log_odds_change M G γ h k a b ha' hb'
  rw [Real.log_div hqa.ne' hb.ne', Real.log_div ha.ne' hpb.ne'] at H
  rw [sq, ← Real.exp_add, add_halves]
  rw [← Real.log_le_log_iff (mul_pos ha hb) (mul_pos (Real.exp_pos _) (mul_pos hqa hpb)),
    Real.log_mul ha.ne' hb.ne', Real.log_mul (Real.exp_pos _).ne' (mul_pos hqa hpb).ne',
    Real.log_exp, Real.log_mul hqa.ne' hpb.ne']
  linarith only [H, osc a b ha' hb']

end
end FEP.PolicyStability
