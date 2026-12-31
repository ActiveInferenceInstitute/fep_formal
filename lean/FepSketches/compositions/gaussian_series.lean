module
public import FepSketches.linear_gaussian_semigroup
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

/-!
# Multivariate Gaussian prediction and continuous decisions on irregular grids

Each interval selects a symmetric-precision linear Gaussian kernel and a
nonnegative duration. The initial covariance may be singular. Terminal
decisions are vectors evaluated against the composed law by squared error.
-/

namespace FEPComposed.GaussianSeries

open FEP.LinearGaussianSemigroup Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal MatrixOrder NNReal ProbabilityTheory

noncomputable section

structure Frame (I : Type*) where
  dynamics : LinearGaussianParameters I
  elapsed : ℝ≥0

structure Belief (I : Type*) where
  mean : State I
  cov : Matrix I I ℝ
  psd : cov.PosSemidef

variable {I : Type*} [Fintype I] [DecidableEq I]

def law (q : Belief I) : Measure (State I) := multivariateGaussian q.mean q.cov

instance law_isProbability (q : Belief I) : IsProbabilityMeasure (law q) := by
  unfold law
  infer_instance

def step (q : Belief I) (f : Frame I) : Belief I where
  mean := f.dynamics.transitionMean f.elapsed q.mean
  cov := f.dynamics.evolution f.elapsed * q.cov * (f.dynamics.evolution f.elapsed)ᵀ +
    f.dynamics.transitionCovariance f.elapsed
  psd := by
    apply Matrix.PosSemidef.add _ (f.dynamics.transitionCovariance_posSemidef f.elapsed)
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      q.psd.mul_mul_conjTranspose_same (f.dynamics.evolution f.elapsed)

/-- Parameter propagation in chronological order. -/
def predict (q : Belief I) (fs : List (Frame I)) : Belief I := fs.foldl step q

/-- The corresponding native kernel, constructed independently of the prior. -/
def kernel : List (Frame I) → Kernel (State I) (State I)
  | [] => Kernel.id
  | f :: fs => kernel fs ∘ₖ f.dynamics.transition f.elapsed

instance kernel_isMarkov (fs : List (Frame I)) : IsMarkovKernel (kernel fs) := by
  induction fs with
  | nil => rw [kernel]; infer_instance
  | cons f fs ih => rw [kernel]; infer_instance

theorem kernel_law (q : Belief I) (fs : List (Frame I)) :
    kernel fs ∘ₘ law q = law (predict q fs) := by
  induction fs generalizing q with
  | nil => exact Measure.id_comp
  | cons f fs ih =>
    have hs : f.dynamics.transition f.elapsed ∘ₘ law q = law (step q f) :=
      f.dynamics.transition_comp_multivariateGaussian f.elapsed q.mean q.cov q.psd
    rw [kernel, ← Measure.comp_assoc, hs]
    exact ih (step q f)

theorem kernel_append (fs gs : List (Frame I)) :
    kernel (fs ++ gs) = kernel gs ∘ₖ kernel fs := by
  induction fs with
  | nil => simp [kernel]
  | cons f fs ih => rw [List.cons_append, kernel, ih, kernel, Kernel.comp_assoc]

/-- With fixed parameters, only the elapsed time matters. -/
theorem homogeneous (model : LinearGaussianParameters I) (ts : List ℝ≥0) :
    kernel (ts.map fun t ↦ ⟨model, t⟩) = model.transition ts.sum := by
  induction ts with
  | nil => exact model.transition_zero.symm
  | cons t ts ih =>
    rw [List.map_cons, kernel, ih, List.sum_cons, model.transition_add]

theorem coordinate_mean (q : Belief I) (i : I) :
    ∫ x, x i ∂law q = q.mean i := by
  unfold law
  rw [← EuclideanSpace.coe_proj, ContinuousLinearMap.integral_comp_id_comm,
    integral_id_multivariateGaussian]
  · rfl
  · exact IsGaussian.integrable_id

theorem coordinate_L2 (q : Belief I) (i : I) :
    MemLp (fun x : State I ↦ x i) 2 (law q) := by
  unfold law
  exact IsGaussian.memLp_dual _ (EuclideanSpace.proj i) 2 (by simp)

theorem coordinate_error (q : Belief I) (i : I) (a : ℝ) :
    ∫ x, (x i - a)^2 ∂law q = q.cov i i + (q.mean i - a)^2 := by
  have he := coordinate_L2 q i
  have hd : MemLp (fun x : State I ↦ x i - a) 2 (law q) :=
    he.sub (memLp_const a)
  have hv := variance_eq_sub hd
  rw [variance_sub_const he.aestronglyMeasurable,
    integral_sub (he.integrable one_le_two) (integrable_const a),
    coordinate_mean, integral_const] at hv
  have hv' : Var[fun x ↦ x i; law q] = q.cov i i :=
    variance_eval_multivariateGaussian q.psd i
  rw [hv', probReal_univ, one_smul] at hv
  exact (eq_add_of_sub_eq hv.symm)

/-- The risk is a Bochner integral against the native composition. -/
def risk (q : Belief I) (fs : List (Frame I)) (a : State I) : ℝ :=
  ∫ x, ‖x - a‖^2 ∂(kernel fs ∘ₘ law q)

theorem risk_formula (q : Belief I) (fs : List (Frame I)) (a : State I) :
    risk q fs a = (predict q fs).cov.trace + ‖(predict q fs).mean - a‖^2 := by
  rw [risk, kernel_law]
  have hint (i : I) : Integrable (fun x : State I ↦ (x i - a i)^2) (law (predict q fs)) :=
    ((coordinate_L2 (predict q fs) i).sub (memLp_const (a i))).integrable_sq
  simp only [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, Matrix.trace, Matrix.diag_apply]
  rw [integral_finsetSum _ (fun i _ ↦ hint i), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ coordinate_error _ i _

theorem regret (q : Belief I) (fs : List (Frame I)) (a : State I) :
    risk q fs a - risk q fs (predict q fs).mean = ‖(predict q fs).mean - a‖^2 := by
  simp [risk_formula]

theorem strict_optimal (q : Belief I) (fs : List (Frame I)) (a : State I)
    (ha : a ≠ (predict q fs).mean) :
    risk q fs (predict q fs).mean < risk q fs a := by
  rw [← sub_pos, regret]
  exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ha.symm))

/-- A point initial condition belongs to the admissible PSD family. -/
def point (x : State I) : Belief I := ⟨x, 0, Matrix.PosSemidef.zero⟩

theorem point_law (x : State I) : law (point x) = Measure.dirac x := by
  simp [law, point, multivariateGaussian]

theorem row_law (fs : List (Frame I)) (x : State I) :
    kernel fs x = law (predict (point x) fs) := by
  rw [← kernel_law, point_law, Measure.dirac_bind (kernel fs).measurable]

/-- Transport of centered states. The latest matrix acts on the left. -/
def response : List (Frame I) → Matrix I I ℝ
  | [] => 1
  | f :: fs => response fs * f.dynamics.evolution f.elapsed

theorem mean_displacement (q r : Belief I) (fs : List (Frame I)) :
    (predict q fs).mean - (predict r fs).mean =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (response fs) (q.mean - r.mean) := by
  induction fs generalizing q r with
  | nil => simp [response, predict]
  | cons f fs ih =>
    change (predict (step q f) fs).mean - (predict (step r f) fs).mean = _
    rw [ih, response]
    simp only [step, LinearGaussianParameters.transitionMean, map_sub, map_add, map_mul,
      mul_apply_eq_comp]
    abel

theorem centered_row_mean (q : Belief I) (fs : List (Frame I)) (x : State I) (j : I) :
    ∫ z, (z j - (predict q fs).mean j) ∂kernel fs x =
      ∑ k, response fs j k * (x k - q.mean k) := by
  rw [row_law, integral_sub ((coordinate_L2 _ j).integrable one_le_two)
    (integrable_const _), coordinate_mean, integral_const, probReal_univ, one_smul]
  exact congrArg (fun u : State I ↦ u j) (mean_displacement (point x) q fs)

/-- Mean of a coordinate pulled back along either marginal projection. -/
theorem projected_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Ω → State I} {q : Belief I} (hg : MeasurePreserving g μ (law q)) (i : I) :
    ∫ z, g z i ∂μ = q.mean i := by
  have h := coordinate_mean q i
  rw [← hg.map_eq, integral_map hg.aemeasurable (by fun_prop)] at h
  exact h

/-- Initial centered second moments, including off-diagonal entries. -/
theorem centered_moment (q : Belief I) (i j : I) :
    (∫ x, (x i - q.mean i) * (x j - q.mean j) ∂law q) = q.cov i j := by
  have h : cov[fun x ↦ x i, fun x ↦ x j; law q] = q.cov i j :=
    covariance_eval_multivariateGaussian q.psd i j
  rwa [ProbabilityTheory.covariance, coordinate_mean, coordinate_mean] at h

theorem centered_L2 (q : Belief I) (i : I) :
    MemLp (fun x : State I ↦ x i - q.mean i) 2 (law q) :=
  (coordinate_L2 q i).sub (memLp_const _)

theorem transported_moment (q : Belief I) (A : Matrix I I ℝ) (i j : I) :
    (∫ x, (x i - q.mean i) * (∑ k, A j k * (x k - q.mean k)) ∂law q) =
      (q.cov * Aᵀ) i j := by
  have hi (k : I) : Integrable
      (fun x ↦ (x i - q.mean i) * (x k - q.mean k) * A j k) (law q) :=
    ((centered_L2 q i).integrable_mul (centered_L2 q k)).mul_const _
  simp_rw [Finset.mul_sum, ← mul_assoc, mul_right_comm _ (A j _) _]
  rw [integral_finsetSum _ (fun k _ ↦ hi k), Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_mul_const, centered_moment, Matrix.transpose_apply]

/-- The actual joint law couples the initial draw to the last state via
the entire chronological kernel. Its lag covariance uses the transpose
of the ordered evolution product, including for noncommuting slices. -/
theorem lag_covariance (q : Belief I) (fs : List (Frame I)) (i j : I) :
    cov[fun z ↦ z.1 i, fun z ↦ z.2 j; law q ⊗ₘ kernel fs] =
      (q.cov * (response fs)ᵀ) i j := by
  have hl : MeasurePreserving Prod.fst (law q ⊗ₘ kernel fs) (law q) :=
    ⟨measurable_fst, Measure.fst_compProd _ _⟩
  have hr : MeasurePreserving Prod.snd (law q ⊗ₘ kernel fs) (law (predict q fs)) :=
    ⟨measurable_snd, (Measure.snd_compProd _ _).trans (kernel_law q fs)⟩
  have hi : Integrable (fun z ↦
      (z.1 i - q.mean i) * (z.2 j - (predict q fs).mean j)) (law q ⊗ₘ kernel fs) :=
    ((centered_L2 q i).comp_measurePreserving hl).integrable_mul
      ((centered_L2 (predict q fs) j).comp_measurePreserving hr)
  rw [ProbabilityTheory.covariance, projected_mean hl i, projected_mean hr j,
    Measure.integral_compProd hi]
  simp_rw [integral_const_mul, centered_row_mean q fs]
  exact transported_moment q (response fs) i j

/-- Changing the initial covariance cancels all common innovation terms. -/
theorem covariance_displacement (q r : Belief I) (fs : List (Frame I)) :
    (predict q fs).cov - (predict r fs).cov =
      response fs * (q.cov - r.cov) * (response fs)ᵀ := by
  induction fs generalizing q r with
  | nil => simp [response, predict]
  | cons f fs ih =>
    change (predict (step q f) fs).cov - (predict (step r f) fs).cov = _
    rw [ih, response, Matrix.transpose_mul]
    simp only [step, add_sub_add_right_eq_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

/-- The value of observing the initial state exactly before choosing a
terminal forecast. This compares two optimized expected losses. -/
theorem observation_gain (q : Belief I) (fs : List (Frame I)) :
    risk q fs (predict q fs).mean -
      (∫ x, risk (point x) fs (predict (point x) fs).mean ∂law q) =
      (response fs * q.cov * (response fs)ᵀ).trace := by
  have h (x : State I) : risk (point x) fs (predict (point x) fs).mean =
      (predict q fs).cov.trace - (response fs * q.cov * (response fs)ᵀ).trace := by
    have e := congrArg Matrix.trace (covariance_displacement q (point x) fs)
    simp only [point, sub_zero, Matrix.trace_sub] at e
    simp only [risk_formula, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    unfold point
    linarith only [e]
  simp_rw [h]
  simp [risk_formula]

end

end FEPComposed.GaussianSeries
