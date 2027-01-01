module
public import FepSketches.compositions.vector_control

@[expose] public section

/-!
# Empirical return projections and squared forecast calibration

The finite nonempty sample has equal mass on each observation. All
covariances use the population divisor, including for a singleton sample.
The identities allow arbitrary signed holdings and correlated returns.
They concern empirical scores and require no sampling assumptions.
-/

namespace FEPComposed.PortfolioCalibration

open FEP FEP.DecisionRisk FEP.VariationalDuality Finset

noncomputable section

variable {T I J : Type*} [Fintype T] [Nonempty T]

def avg (x : T → ℝ) := expectation FiniteLaw.uniform x

def mean (X : T → I → ℝ) := VectorControl.mean FiniteLaw.uniform X

def cov (X : T → I → ℝ) := VectorControl.cov FiniteLaw.uniform X

def variance (x : T → ℝ) := avg (fun t ↦ (x t - avg x)^2)

def score (x : T → ℝ) (a : ℝ) := avg (fun t ↦ (a - x t)^2)

theorem avg_sum (x : T → ℝ) : avg x = (∑ t, x t) / Fintype.card T := by
  simp only [avg, expectation, FiniteLaw.uniform, ← Finset.mul_sum, div_eq_mul_inv]
  exact mul_comm _ _

theorem mean_sum (X : T → I → ℝ) (i : I) :
    mean X i = (∑ t, X t i) / Fintype.card T :=
  avg_sum (fun t ↦ X t i)

theorem cov_sum (X : T → I → ℝ) (i j : I) :
    cov X i j = (∑ t, (X t i - mean X i) * (X t j - mean X j)) / Fintype.card T :=
  avg_sum (fun t ↦ (X t i - mean X i) * (X t j - mean X j))

theorem cov_symm (X : T → I → ℝ) (i j : I) : cov X i j = cov X j i := by
  rw [cov_sum, cov_sum]
  exact congrArg (fun x : ℝ ↦ x / Fintype.card T) (sum_congr rfl fun _ _ ↦ mul_comm _ _)

theorem avg_nonneg (x : T → ℝ) (h : ∀ t, 0 ≤ x t) : 0 ≤ avg x :=
  sum_nonneg fun t _ ↦ mul_nonneg (FiniteLaw.uniform.nonneg t) (h t)

theorem avg_zero (x : T → ℝ) (h : ∀ t, 0 ≤ x t) :
    avg x = 0 ↔ ∀ t, x t = 0 := by
  rw [avg_sum, div_eq_zero_iff]
  have hp : (Fintype.card T : ℝ) ≠ 0 := by positivity
  simp only [hp, or_false, sum_eq_zero_iff_of_nonneg (fun t _ ↦ h t), mem_univ, forall_const]

theorem variance_nonneg (x : T → ℝ) : 0 ≤ variance x :=
  avg_nonneg _ (fun _ ↦ sq_nonneg _)

theorem variance_zero (x : T → ℝ) : variance x = 0 ↔ ∀ t, x t = avg x := by
  rw [variance, avg_zero _ (fun _ ↦ sq_nonneg _)]
  simp only [sq_eq_zero_iff, sub_eq_zero]

theorem decomposition (x : T → ℝ) (a : ℝ) :
    score x a = variance x + (a - avg x)^2 := by
  simpa only [score, variance, avg, sq, VectorControl.mean, VectorControl.cov] using
    VectorControl.centered_shift FiniteLaw.uniform (fun t (_ : Unit) ↦ x t) (fun _ ↦ a) () ()

theorem optimal (x : T → ℝ) (a : ℝ) : score x (avg x) ≤ score x a := by
  rw [decomposition, decomposition, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem unique (x : T → ℝ) (a : ℝ) : score x a = score x (avg x) ↔ a = avg x := by
  rw [decomposition, decomposition, sub_self, zero_pow (by decide : 2 ≠ 0), add_right_inj,
    sq_eq_zero_iff, sub_eq_zero]

theorem score_regret (x : T → ℝ) (a : ℝ) :
    score x a - score x (avg x) = (a - avg x)^2 := by
  rw [decomposition, decomposition]
  ring

/-- The binary Brier convention charges the squared error of the
probability assigned to the positive outcome. -/
def bit (y : T → Bool) (t : T) : ℝ := if y t then 1 else 0

theorem frequency (y : T → Bool) : avg (bit y) ∈ Set.Icc (0:ℝ) 1 := by
  have hl (t : T) : 0 ≤ bit y t := by unfold bit; split <;> norm_num
  refine ⟨avg_nonneg _ hl, ?_⟩
  calc
    _ ≤ ∑ t, (FiniteLaw.uniform : FiniteLaw T) t * 1 := by
      apply sum_le_sum
      intro t _
      apply mul_le_mul_of_nonneg_left _ (FiniteLaw.uniform.nonneg t)
      unfold bit
      split <;> norm_num
    _ = 1 := by simp only [mul_one, FiniteLaw.sum_one]

theorem brier (y : T → Bool) (a : ℝ) :
    score (bit y) a = avg (bit y) * (1 - avg (bit y)) + (a - avg (bit y))^2 := by
  have he : score (bit y) 0 = avg (bit y) := by
    apply congrArg avg
    funext t
    unfold bit
    split <;> norm_num
  rw [decomposition] at he ⊢
  linarith only [he]

variable [Fintype I]

def project (q x : I → ℝ) := ∑ i, q i * x i

theorem mean_project (X : T → I → ℝ) (q : I → ℝ) :
    avg (fun t ↦ project q (X t)) = project q (mean X) := by
  simp only [avg, project, VectorControl.expectation_sum, VectorControl.expectation_scale,
    mean, VectorControl.mean]

/-- The covariance between two portfolios uses every cross-asset entry. -/
theorem cov_project (X : T → I → ℝ) (q p : I → ℝ) :
    avg (fun t ↦ (project q (X t) - project q (mean X)) *
      (project p (X t) - project p (mean X))) =
        ∑ i, ∑ j, q i * p j * cov X i j := by
  simp only [avg, project, ← sum_sub_distrib, ← mul_sub, sum_mul, mul_sum,
    VectorControl.expectation_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [cov, VectorControl.cov, ← VectorControl.expectation_scale]
  apply congrArg (expectation FiniteLaw.uniform)
  funext t
  unfold mean
  ring

theorem variance_project (X : T → I → ℝ) (q : I → ℝ) :
    variance (fun t ↦ project q (X t)) = VectorControl.quad (cov X) q := by
  rw [variance, mean_project]
  simp_rw [sq]
  rw [cov_project, VectorControl.quad]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem covariance_psd (X : T → I → ℝ) (q : I → ℝ) :
    0 ≤ VectorControl.quad (cov X) q := by
  rw [← variance_project]
  exact variance_nonneg _

theorem zero_risk_iff (X : T → I → ℝ) (q : I → ℝ) :
    VectorControl.quad (cov X) q = 0 ↔ ∀ t, project q (X t) = project q (mean X) := by
  rw [← variance_project, variance_zero, mean_project]

theorem forecast_score (X : T → I → ℝ) (q m : I → ℝ) :
    score (fun t ↦ project q (X t)) (project q m) =
      VectorControl.quad (cov X) q + (project q m - project q (mean X))^2 := by
  rw [decomposition, variance_project, mean_project]

/-- Opposite sides of a paired study share the same observation index.
The equal-weight pooled optimum and the group-specific optima differ
by one quarter of the squared difference in group means. -/
theorem paired_gain (x y : T → ℝ) :
    let pooled := (avg x + avg y)/2
    (score x pooled + score y pooled)/2 -
      (score x (avg x) + score y (avg y))/2 = (avg x - avg y)^2 / 4 := by
  dsimp only
  rw [decomposition, decomposition, decomposition, decomposition]
  ring

variable [Fintype J] [DecidableEq J]

/-- Conditioning a uniform sample on its label averages the observations
in the corresponding group. Empty groups get the pooled fallback. -/
def fit (g : T → J) (x : T → ℝ) (j : J) :=
  expectation (VectorControl.post FiniteLaw.uniform (FiniteKernel.deterministic g) j) x

def grouped (g : T → J) (x : T → ℝ) (a : J → ℝ) :=
  avg (fun t ↦ (a (g t) - x t)^2)

theorem regroup (g : T → J) (f : J → T → ℝ) :
    avg (fun t ↦ f (g t) t) =
      expectation ((FiniteKernel.deterministic g).predictive FiniteLaw.uniform)
        (fun j ↦ expectation (VectorControl.post FiniteLaw.uniform
          (FiniteKernel.deterministic g) j) (f j)) := by
  let p : FiniteLaw T := FiniteLaw.uniform
  let K := FiniteKernel.deterministic g
  have he (j : J) (t : T) :
      K.predictive p j * VectorControl.post p K j t = p t * K t j :=
    bayesReverse_joint p K (fun _ ↦ p) j t
  change expectation p (fun t ↦ f (g t) t) =
    expectation (K.predictive p) (fun j ↦ expectation (VectorControl.post p K j) (f j))
  simp only [expectation, mul_sum, ← mul_assoc, he]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  simp [K, FiniteKernel.deterministic]

theorem fit_weighted (g : T → J) (x : T → ℝ) (j : J) :
    (FiniteKernel.deterministic g).predictive FiniteLaw.uniform j * fit g x j =
      avg (fun t ↦ if g t = j then x t else 0) := by
  rw [fit, avg, expectation, expectation, mul_sum]
  apply sum_congr rfl
  intro t _
  rw [← mul_assoc]
  have he := bayesReverse_joint FiniteLaw.uniform (FiniteKernel.deterministic g)
    (fun _ ↦ FiniteLaw.uniform) j t
  change (FiniteKernel.deterministic g).predictive FiniteLaw.uniform j *
    VectorControl.post FiniteLaw.uniform (FiniteKernel.deterministic g) j t = _ at he
  rw [he]
  by_cases h : g t = j
  · simp [FiniteKernel.deterministic, h]
  simp [FiniteKernel.deterministic, h, Ne.symm h]

theorem fit_arithmetic (g : T → J) (x : T → ℝ) (j : J) (hj : ∃ t, g t = j) :
    fit g x j = (∑ t, if g t = j then x t else 0) /
      (∑ t, if g t = j then (1:ℝ) else 0) := by
  have hp : 0 < (∑ t, if g t = j then (1:ℝ) else 0) := by
    obtain ⟨t,ht⟩ := hj
    apply sum_pos' (fun i _ ↦ by split <;> norm_num)
    exact ⟨t,mem_univ _,by simp [ht]⟩
  have hm : (FiniteKernel.deterministic g).predictive FiniteLaw.uniform j =
      avg (fun t ↦ if g t = j then 1 else 0) := by
    rw [FiniteKernel.predictive_mass, avg, expectation]
    exact sum_congr rfl fun t _ ↦ by simp [FiniteKernel.deterministic, eq_comm]
  have he := fit_weighted g x j
  rw [hm, avg_sum, avg_sum, div_mul_eq_mul_div] at he
  have hc : (Fintype.card T : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hp.ne', mul_comm]
  exact (div_left_inj₀ hc).mp he

theorem fit_empty (g : T → J) (x : T → ℝ) (j : J) (hj : ∀ t, g t ≠ j) :
    fit g x j = avg x := by
  have he : (FiniteKernel.deterministic g).predictive FiniteLaw.uniform j = 0 := by
    rw [FiniteKernel.predictive_mass]
    exact sum_eq_zero fun t _ ↦ by simp [FiniteKernel.deterministic, Ne.symm (hj t)]
  have hn := not_lt_of_ge he.le
  simp only [fit, VectorControl.post, avg, expectation, FiniteKernel.row, bayesReverse,
    dite_eq_right hn]

theorem fit_project (g : T → J) (X : T → I → ℝ) (q : I → ℝ) (j : J) :
    fit g (fun t ↦ project q (X t)) j =
      project q (fun i ↦ fit g (fun t ↦ X t i) j) := by
  simp only [fit, project, VectorControl.expectation_sum, VectorControl.expectation_scale]

theorem group_identity (g : T → J) (x : T → ℝ) (a : J → ℝ) :
    grouped g x a = grouped g x (fit g x) +
      avg (fun t ↦ (a (g t) - fit g x (g t))^2) := by
  have he (j : J) :
      let p := VectorControl.post FiniteLaw.uniform (FiniteKernel.deterministic g) j
      expectation p (fun t ↦ (a j - x t)^2) =
        expectation p (fun t ↦ (fit g x j - x t)^2) +
          expectation p (fun _ ↦ (a j - fit g x j)^2) := by
    let p := VectorControl.post FiniteLaw.uniform (FiniteKernel.deterministic g) j
    have hc (v : ℝ) : expectation p (fun _ ↦ v) = v := by
      rw [expectation, ← sum_mul, p.sum_one, one_mul]
    have hd (v : ℝ) : expectation p (fun t ↦ (v - x t)^2) =
        expectation p (fun t ↦ (x t - fit g x j)^2) + (v - fit g x j)^2 := by
      simpa only [VectorControl.mean, VectorControl.cov, sq, fit, p] using
        VectorControl.centered_shift p (fun t (_ : Unit) ↦ x t) (fun _ ↦ v) () ()
    dsimp only
    rw [hc, hd (a j), hd (fit g x j), sub_self, zero_pow (by decide : 2 ≠ 0), add_zero]
  rw [grouped, grouped, regroup g (fun j t ↦ (a j - x t)^2),
    regroup g (fun j t ↦ (fit g x j - x t)^2),
    regroup g (fun j _ ↦ (a j - fit g x j)^2)]
  simp only [expectation]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [← mul_add]
  exact congrArg (_ * ·) (he j)

theorem group_optimal (g : T → J) (x : T → ℝ) (a : J → ℝ) :
    grouped g x (fit g x) ≤ grouped g x a := by
  rw [group_identity g x a]
  exact le_add_of_nonneg_right (avg_nonneg _ fun _ ↦ sq_nonneg _)

/-- Unused labels have no effect on empirical risk. -/
theorem group_unique (g : T → J) (x : T → ℝ) (a : J → ℝ) :
    grouped g x a = grouped g x (fit g x) ↔ ∀ t, a (g t) = fit g x (g t) := by
  rw [group_identity g x a, add_eq_left, avg_zero _ (fun _ ↦ sq_nonneg _)]
  simp only [sq_eq_zero_iff, sub_eq_zero]

theorem pooling (g : T → J) (x : T → ℝ) :
    variance x = grouped g x (fit g x) + avg (fun t ↦ (fit g x (g t) - avg x)^2) := by
  have h := group_identity g x (fun _ ↦ avg x)
  have hv : grouped g x (fun _ ↦ avg x) = variance x := by
    change score x (avg x) = _
    rw [decomposition]
    ring
  rw [hv] at h
  simpa only [sub_sq_comm (avg x)] using h

/-- Binary grouped scores split into pooled uncertainty, the reduction
from distinguishing groups, and squared calibration error. -/
theorem grouped_brier (g : T → J) (y : T → Bool) (a : J → ℝ) :
    grouped g (bit y) a =
      avg (bit y) * (1 - avg (bit y)) -
        avg (fun t ↦ (fit g (bit y) (g t) - avg (bit y))^2) +
        avg (fun t ↦ (a (g t) - fit g (bit y) (g t))^2) := by
  rw [group_identity g (bit y) a]
  have h := brier y (avg (bit y))
  rw [decomposition, pooling g] at h
  linarith only [h]

end

end FEPComposed.PortfolioCalibration
