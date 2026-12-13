import FepSketches.compositions.smooth_reference_kernel

/-!
# Global flow and explicit Euler stability for a Gaussian recognition mean

Fix the filter, prior and observation. Only the recognition mean varies.
Time here indexes optimization. The local line in SmoothReferenceKernel
evaluated at h is one explicit Euler step, not the solution curve.
-/

open Filter
open scoped Topology
open FEPComposed.GaussianFilter FEPComposed.SmoothReferenceKernel

namespace GaussianFlow
noncomputable section

variable (M : ScalarGaussianFilterModel) (p : ScalarGaussianBelief) (y m : ℝ)

/-- Excess variational free energy above the evidence surprisal. -/
def gap : ℝ :=
  gaussianVariationalFreeEnergy M p y m - evidenceSurprisal M p y

theorem gap_formula :
    gap M p y m =
      (m - posteriorMean M p y) ^ 2 / (2 * (posteriorVariance M p : ℝ)) := by
  rw [gap, gaussianVariationalFreeEnergy_eq_meanSquare_add_surprisal, add_sub_cancel_right]

/-- Update the gradient at the current mean at every time. -/
def flow (t : ℝ) : ℝ :=
  posteriorMean M p y + Real.exp (-t) * (m - posteriorMean M p y)

theorem initial : flow M p y m 0 = m := by simp [flow]

theorem restart (s t : ℝ) :
    flow M p y (flow M p y m s) t = flow M p y m (s + t) := by
  simp only [flow, neg_add, Real.exp_add]
  ring

theorem solves (t : ℝ) :
    HasDerivAt (flow M p y m)
      (-meanNaturalGradient M p y (flow M p y m t)) t := by
  rw [meanNaturalGradient_eq_displacement]
  unfold flow
  simpa [neg_mul, mul_neg] using
    (((hasDerivAt_neg t).exp.mul_const (m - posteriorMean M p y)).const_add
      (posteriorMean M p y))

/-- The integrating factor identifies every solution defined on the real line. -/
theorem unique (u : ℝ → ℝ) (hu : u 0 = m)
    (h : ∀ t, HasDerivAt u (-meanNaturalGradient M p y (u t)) t) :
    u = flow M p y m := by
  let a := posteriorMean M p y
  have hzero (t : ℝ) :
      HasDerivAt (fun s => Real.exp s * (u s - a)) 0 t := by
    have hd := (Real.hasDerivAt_exp t).mul ((h t).sub_const a)
    rw [meanNaturalGradient_eq_displacement] at hd
    convert hd using 1
    dsimp [a]
    ring
  funext t
  have hi := is_const_of_deriv_eq_zero
    (fun s => (hzero s).differentiableAt) (fun s => (hzero s).deriv) t 0
  simp only [hu, Real.exp_zero, one_mul] at hi
  change u t = a + Real.exp (-t) * (m - a)
  rw [Real.exp_neg, ← hi, inv_mul_cancel_left₀ (Real.exp_pos t).ne']
  ring

theorem mean_limit :
    Tendsto (flow M p y m) atTop (𝓝 (posteriorMean M p y)) := by
  unfold flow
  simpa using
    (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const
      (m - posteriorMean M p y)).const_add (posteriorMean M p y)

theorem gap_decay (t : ℝ) :
    gap M p y (flow M p y m t) = Real.exp (-2 * t) * gap M p y m := by
  rw [gap_formula, gap_formula, flow, show -2 * t = -t + -t by ring, Real.exp_add]
  ring

theorem gap_limit : Tendsto (fun t => gap M p y (flow M p y m t)) atTop (𝓝 0) := by
  simp only [gap_formula]
  simpa using (((mean_limit M p y m).sub_const (posteriorMean M p y)).pow 2).div_const
    (2 * (posteriorVariance M p : ℝ))

theorem euler_gap (h : ℝ) :
    gap M p y (naturalGradientFlow M p y m h) = (1 - h) ^ 2 * gap M p y m := by
  rw [gap_formula, gap_formula, naturalGradientFlow, meanNaturalGradient_eq_displacement]
  ring

/-- Sharp strict descent, including the case of an already exact initial mean. -/
theorem euler_decreases_iff (h : ℝ) :
    gap M p y (naturalGradientFlow M p y m h) < gap M p y m ↔
      m ≠ posteriorMean M p y ∧ 0 < h ∧ h < 2 := by
  rw [euler_gap]
  by_cases heq : m = posteriorMean M p y
  · simp [heq, gap_formula]
  have hg : 0 < gap M p y m := by
    rw [gap_formula]
    have hv : 0 < (posteriorVariance M p : ℝ) := by
      exact_mod_cast posteriorVariance_pos M p
    exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr heq)) (by positivity)
  have hlt := mul_lt_mul_iff_left₀ hg (b := (1 - h) ^ 2) (c := 1)
  rw [one_mul] at hlt
  rw [and_iff_right heq, hlt]
  constructor
  · intro hh
    constructor <;> nlinarith [sq_nonneg h, sq_nonneg (h - 2)]
  · rintro ⟨h0, h2⟩
    nlinarith [mul_pos h0 (sub_pos.mpr h2)]

theorem euler_exact :
    naturalGradientFlow M p y m 1 = posteriorMean M p y := by
  rw [naturalGradientFlow, meanNaturalGradient_eq_displacement]
  ring

theorem euler_reflect :
    naturalGradientFlow M p y m 2 = 2 * posteriorMean M p y - m := by
  rw [naturalGradientFlow, meanNaturalGradient_eq_displacement]
  ring

theorem euler_boundary :
    gap M p y (naturalGradientFlow M p y m 2) = gap M p y m := by
  rw [euler_gap]
  norm_num

theorem euler_triple :
    gap M p y (naturalGradientFlow M p y m 3) = 4 * gap M p y m := by
  rw [euler_gap]
  norm_num

end
end GaussianFlow

#print axioms GaussianFlow.gap_formula
#print axioms GaussianFlow.initial
#print axioms GaussianFlow.restart
#print axioms GaussianFlow.solves
#print axioms GaussianFlow.unique
#print axioms GaussianFlow.mean_limit
#print axioms GaussianFlow.gap_decay
#print axioms GaussianFlow.gap_limit
#print axioms GaussianFlow.euler_gap
#print axioms GaussianFlow.euler_decreases_iff
#print axioms GaussianFlow.euler_exact
#print axioms GaussianFlow.euler_reflect
#print axioms GaussianFlow.euler_boundary
#print axioms GaussianFlow.euler_triple
