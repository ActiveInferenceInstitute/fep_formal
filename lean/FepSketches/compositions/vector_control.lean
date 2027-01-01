module
public import FepSketches.temporal_inference
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Vector prediction, innovation and continuous decisions

The latent chain and observation alphabet are finite. Their observables and
the action vector have real coordinates. Covariances retain every pair of
coordinates. The action loss may couple them through a full quadratic form.
The reverse kernel assigns the prior at impossible outputs. Decisions at
those outputs need not be optimal for any other version of the posterior.
-/

namespace FEPComposed.VectorControl

open FEP FEP.DecisionRisk FEP.TemporalInference FEP.VariationalDuality Finset

noncomputable section

variable {S Y I J : Type*} [Fintype S] [Fintype Y]

def mean (p : FiniteLaw S) (X : S → I → ℝ) (i : I) : ℝ :=
  expectation p (fun s ↦ X s i)

def cov (p : FiniteLaw S) (X : S → I → ℝ) (i j : I) : ℝ :=
  expectation p (fun s ↦ (X s i - mean p X i) * (X s j - mean p X j))

def post (p : FiniteLaw S) (K : FiniteKernel S Y) (y : Y) : FiniteLaw S :=
  (bayesReverse p K (fun _ ↦ p)).row y

def estimate (p : FiniteLaw S) (K : FiniteKernel S Y) (X : S → I → ℝ) (y : Y) : I → ℝ :=
  mean (post p K y) X

theorem predict_expectation (p : FiniteLaw S) (K : FiniteKernel S Y) (f : Y → ℝ) :
    expectation (K.predictive p) f = expectation p (fun s ↦ expectation (K.row s) f) := by
  simp only [expectation, FiniteKernel.predictive_mass, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]
  rfl

theorem tower (p : FiniteLaw S) (K : FiniteKernel S Y) (f : S → ℝ) :
    expectation (K.predictive p) (fun y ↦ expectation (post p K y) f) = expectation p f := by
  unfold post
  rw [← predict_expectation, bayesReverse_recovers]

theorem mean_estimate (p : FiniteLaw S) (K : FiniteKernel S Y) (X : S → I → ℝ) :
    mean (K.predictive p) (estimate p K X) = mean p X :=
  funext fun i ↦ tower p K (fun s ↦ X s i)

/-- The bias decomposition works entry by entry, including off the diagonal. -/
theorem centered_shift (p : FiniteLaw S) (X : S → I → ℝ) (a : I → ℝ) (i j : I) :
    expectation p (fun s ↦ (a i - X s i) * (a j - X s j)) =
      cov p X i j + (a i - mean p X i) * (a j - mean p X j) := by
  have h (s : S) :
      p s * ((a i - X s i) * (a j - X s j)) =
      p s * ((X s i - mean p X i) * (X s j - mean p X j)) +
      p s * ((a i - mean p X i) * (a j - mean p X j)) -
      (p s * X s i - p s * mean p X i) * (a j - mean p X j) -
      (p s * X s j - p s * mean p X j) * (a i - mean p X i) := by ring
  unfold cov expectation
  simp_rw [h]
  rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul,
    sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, p.sum_one]
  unfold mean expectation
  ring

theorem translated_covariance (p : FiniteLaw S) (X : S → I → ℝ) (a : I → ℝ) (i j : I) :
    expectation p (fun s ↦ (X s i - a i) * (X s j - a j)) =
      cov p X i j + (mean p X i - a i) * (mean p X j - a j) := by
  simp_rw [← neg_sub (a i), ← neg_sub (a j), neg_mul_neg]
  exact centered_shift p X a i j

/-- Before a reading, the covariance is the sum of within-report
uncertainty and the covariance of the posterior mean innovations. -/
theorem total_covariance (p : FiniteLaw S) (K : FiniteKernel S Y) (X : S → I → ℝ)
    (i j : I) :
    cov p X i j = expectation (K.predictive p) (fun y ↦ cov (post p K y) X i j) +
      cov (K.predictive p) (estimate p K X) i j := by
  unfold cov
  rw [← tower p K, mean_estimate]
  simp_rw [translated_covariance _ X (mean p X)]
  simp only [estimate, expectation, mul_add, sum_add_distrib, cov]

/-- The predictive covariance includes the conditional transition noise.
No independent-coordinate assumption enters either term. -/
theorem transition_covariance (p : FiniteLaw S) (T : FiniteKernel S Y) (X : Y → I → ℝ)
    (i j : I) :
    cov (T.predictive p) X i j = expectation p (fun s ↦ cov (T.row s) X i j) +
      cov p (fun s ↦ mean (T.row s) X) i j := by
  let a := mean (T.predictive p) X
  have hm : mean p (fun s ↦ mean (T.row s) X) = a :=
    funext fun k ↦ (predict_expectation p T (fun u ↦ X u k)).symm
  unfold cov
  rw [predict_expectation, hm]
  change expectation p (fun s ↦ expectation (T.row s)
    (fun u ↦ (X u i - a i) * (X u j - a j))) = _
  simp_rw [translated_covariance _ X a]
  simp only [expectation, mul_add, sum_add_distrib, cov]

/-- Bridge the total reverse kernel to the existing normalized filter.
Positive evidence is required only for this realized reading. -/
theorem post_forward (p : FiniteLaw S) (T : FiniteKernel S S) (K : FiniteKernel S Y)
    (y : Y) (hy : 0 < forwardEvidence p T K y) :
    post (T.predictive p) K y = forwardFilter p T K y hy := by
  apply FiniteLaw.ext_mass
  funext s
  apply mul_left_cancel₀ hy.ne'
  exact (bayesReverse_joint (T.predictive p) K (fun _ ↦ T.predictive p) y s).trans
    ((forwardFilter_reconstruction p T K y hy s).symm.trans (mul_comm _ _))

/-- A vector innovation is the centered feature weighted by the likelihood
column, divided by its predictive probability. -/
theorem innovation (p : FiniteLaw S) (T : FiniteKernel S S) (K : FiniteKernel S Y)
    (X : S → I → ℝ) (y : Y) (hy : 0 < forwardEvidence p T K y) (i : I) :
    (mean (forwardFilter p T K y hy) X i - mean (T.predictive p) X i) *
      forwardEvidence p T K y =
    expectation (T.predictive p) (fun s ↦ K s y * (X s i - mean (T.predictive p) X i)) := by
  have e := forwardFilter_reconstruction p T K y hy
  rw [sub_mul]
  unfold mean expectation
  rw [sum_mul]
  simp_rw [mul_right_comm _ (X _ i) (forwardEvidence p T K y), e]
  simp only [forwardEvidence, forwardPrediction, FiniteKernel.predictive_mass,
    mul_sub, sum_sub_distrib, ← mul_assoc, ← sum_mul]
  ring

variable [Fintype I]

def quad (W : I → I → ℝ) (v : I → ℝ) : ℝ := ∑ i, ∑ j, W i j * (v i * v j)

def Positive (W : I → I → ℝ) : Prop := ∀ v : I → ℝ, v ≠ 0 → 0 < quad W v

def risk (p : FiniteLaw S) (X : S → I → ℝ) (W : I → I → ℝ) (a : I → ℝ) : ℝ :=
  expectation p (fun s ↦ quad W (a - X s))

def informedRisk (p : FiniteLaw S) (K : FiniteKernel S Y) (X : S → I → ℝ)
    (W : I → I → ℝ) : ℝ :=
  expectation (K.predictive p) (fun y ↦ risk (post p K y) X W (estimate p K X y))

theorem expectation_sum (p : FiniteLaw S) (f : S → I → ℝ) :
    expectation p (fun s ↦ ∑ i, f s i) = ∑ i, expectation p (fun s ↦ f s i) := by
  simp only [expectation, mul_sum]
  rw [sum_comm]

theorem expectation_scale (p : FiniteLaw S) (f : S → ℝ) (a : ℝ) :
    expectation p (fun s ↦ a * f s) = a * expectation p f := by
  simp only [expectation, mul_sum]
  exact sum_congr rfl fun s _ ↦ mul_left_comm _ _ _

theorem risk_decomposition (p : FiniteLaw S) (X : S → I → ℝ) (W : I → I → ℝ)
    (a : I → ℝ) :
    risk p X W a = (∑ i, ∑ j, W i j * cov p X i j) + quad W (a - mean p X) := by
  simp only [risk, quad, Pi.sub_apply, expectation_sum, expectation_scale, centered_shift,
    mul_add, sum_add_distrib]

theorem regret (p : FiniteLaw S) (X : S → I → ℝ) (W : I → I → ℝ) (a : I → ℝ) :
    risk p X W a - risk p X W (mean p X) = quad W (a - mean p X) := by
  rw [risk_decomposition, risk_decomposition, sub_self]
  simp [quad]

theorem quad_nonneg (W : I → I → ℝ) (hW : Positive W) (v : I → ℝ) : 0 ≤ quad W v := by
  by_cases h : v = 0
  · simp [h, quad]
  exact (hW v h).le

theorem minimum (p : FiniteLaw S) (X : S → I → ℝ) (W : I → I → ℝ) (hW : Positive W)
    (a : I → ℝ) : risk p X W (mean p X) ≤ risk p X W a := by
  rw [← sub_nonneg, regret]
  exact quad_nonneg W hW _

theorem unique (p : FiniteLaw S) (X : S → I → ℝ) (W : I → I → ℝ) (hW : Positive W)
    (a : I → ℝ) :
    risk p X W a = risk p X W (mean p X) ↔ a = mean p X := by
  constructor
  · intro he
    by_contra h
    have hh := hW _ (sub_ne_zero.mpr h)
    rw [← regret p X W a, he, sub_self] at hh
    exact (lt_irrefl _ hh)
  rintro rfl
  rfl

theorem information_value (p : FiniteLaw S) (K : FiniteKernel S Y) (X : S → I → ℝ)
    (W : I → I → ℝ) :
    risk p X W (mean p X) - informedRisk p K X W =
      expectation (K.predictive p) (fun y ↦ quad W (estimate p K X y - mean p X)) := by
  have e (y : Y) := regret (post p K y) X W (mean p X)
  have q (v w : I → ℝ) : quad W (v - w) = quad W (w - v) := by
    rw [← neg_sub v w]
    simp only [quad, Pi.neg_apply, neg_mul_neg]
  simp_rw [q (mean p X)] at e
  unfold informedRisk estimate
  simp_rw [← e]
  simp only [expectation, mul_sub, sum_sub_distrib]
  congr 1
  exact (tower p K (fun s ↦ quad W (mean p X - X s))).symm

/-- The information value contracts the full innovation covariance with
the loss matrix. Two channels can agree on each marginal variance and
still have different values when their cross-covariances differ. -/
theorem information_covariance (p : FiniteLaw S) (K : FiniteKernel S Y) (X : S → I → ℝ)
    (W : I → I → ℝ) :
    risk p X W (mean p X) - informedRisk p K X W =
      ∑ i, ∑ j, W i j * cov (K.predictive p) (estimate p K X) i j := by
  rw [information_value]
  simp only [quad, Pi.sub_apply, expectation_sum, expectation_scale, cov, mean_estimate]

/-- A reading is worth strictly more than zero exactly when a supported
report changes at least one optimal action coordinate. -/
theorem information_strict_iff (p : FiniteLaw S) (K : FiniteKernel S Y) (X : S → I → ℝ)
    (W : I → I → ℝ) (hW : Positive W) :
    informedRisk p K X W < risk p X W (mean p X) ↔
      ∃ y, 0 < K.predictive p y ∧ estimate p K X y ≠ mean p X := by
  rw [← sub_pos, information_value]
  have hn (y : Y) : 0 ≤ K.predictive p y * quad W (estimate p K X y - mean p X) :=
    mul_nonneg ((K.predictive p).nonneg y) (quad_nonneg W hW _)
  constructor
  · intro h
    by_contra! he
    apply h.ne'
    apply sum_eq_zero
    intro y _
    rcases ((K.predictive p).nonneg y).eq_or_lt with h | h
    · rw [← h, zero_mul]
    simp [he y h, quad]
  rintro ⟨y, hy, hd⟩
  exact (mul_pos hy (hW _ (sub_ne_zero.mpr hd))).trans_le
    (single_le_sum (fun z _ ↦ hn z) (mem_univ y))

theorem filtered_regret (p : FiniteLaw S) (T : FiniteKernel S S) (K : FiniteKernel S Y)
    (X : S → I → ℝ) (W : I → I → ℝ) (y : Y) (hy : 0 < forwardEvidence p T K y)
    (a : I → ℝ) :
    risk (forwardFilter p T K y hy) X W a -
      risk (forwardFilter p T K y hy) X W (estimate (T.predictive p) K X y) =
      quad W (a - estimate (T.predictive p) K X y) := by
  rw [estimate, post_forward p T K y hy, regret]

/-- A full rectangular linear readout. -/
def transform (A : J → I → ℝ) (v : I → ℝ) (i : J) : ℝ := ∑ j, A i j * v j

theorem forecast_mean (p : FiniteLaw S) (X : S → I → ℝ) (A : J → I → ℝ) (b : J → ℝ) :
    mean p (fun s ↦ b + transform A (X s)) = b + transform A (mean p X) := by
  funext i
  simp only [mean, Pi.add_apply, transform]
  rw [show ∀ f : S → ℝ, expectation p (fun s ↦ b i + f s) =
    b i + expectation p f from fun f ↦ by
      simp only [expectation, mul_add, sum_add_distrib, ← sum_mul, p.sum_one, one_mul]]
  simp only [expectation_sum, expectation_scale]

/-- Entrywise A Cov(X) Aᵀ, without a diagonal process assumption. -/
theorem forecast_covariance (p : FiniteLaw S) (X : S → I → ℝ) (A : J → I → ℝ)
    (b : J → ℝ) (i j : J) :
    cov p (fun s ↦ b + transform A (X s)) i j =
      ∑ k, ∑ l, A i k * A j l * cov p X k l := by
  rw [cov, forecast_mean]
  simp only [Pi.add_apply, add_sub_add_left_eq_sub, transform, ← sum_sub_distrib,
    ← mul_sub, sum_mul, mul_sum, expectation_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  rw [cov, ← expectation_scale]
  exact congrArg (expectation p) (funext fun s ↦ by ring)

/-- Prediction and conditioning in one identity: an affine conditional
drift moves the full covariance, transition noise adds uncertainty, and
the innovations subtract exactly what is learned in expectation. -/
theorem forecast_update (p : FiniteLaw S) (T : FiniteKernel S S) (K : FiniteKernel S Y)
    (X : S → I → ℝ) (A : I → I → ℝ) (b : I → ℝ)
    (drift : ∀ s, mean (T.row s) X = b + transform A (X s)) (i j : I) :
    expectation (K.predictive (T.predictive p)) (fun y ↦ cov (post (T.predictive p) K y) X i j) =
      expectation p (fun s ↦ cov (T.row s) X i j) +
      (∑ k, ∑ l, A i k * A j l * cov p X k l) -
      cov (K.predictive (T.predictive p)) (estimate (T.predictive p) K X) i j := by
  have eq := transition_covariance p T X i j
  simp_rw [drift] at eq
  rw [forecast_covariance, total_covariance _ K] at eq
  exact eq_sub_of_add_eq eq


/-- Conditional risk of an arbitrary report-dependent vector decision.
The joint formula lets the decision consume the actual observation. -/
theorem joint_regret (p : FiniteLaw S) (K : FiniteKernel S Y) (X : S → I → ℝ)
    (W : I → I → ℝ) (a : Y → I → ℝ) :
    expectation (K.joint p) (fun z ↦ quad W (a z.2 - X z.1)) - informedRisk p K X W =
      expectation (K.predictive p) (fun y ↦ quad W (a y - estimate p K X y)) := by
  have joint : expectation (K.joint p) (fun z ↦ quad W (a z.2 - X z.1)) =
      expectation (K.predictive p) (fun y ↦ risk (post p K y) X W (a y)) := by
    simp only [expectation, Fintype.sum_prod_type, FiniteKernel.joint, risk,
      post, FiniteKernel.row, mul_sum, ← mul_assoc, bayesReverse_joint]
    rw [sum_comm]
  rw [joint]
  unfold informedRisk estimate
  simp_rw [← regret (post p K _) X W]
  simp only [expectation, mul_sub, sum_sub_distrib]

theorem joint_minimum (p : FiniteLaw S) (K : FiniteKernel S Y) (X : S → I → ℝ)
    (W : I → I → ℝ) (hW : Positive W) (a : Y → I → ℝ) :
    informedRisk p K X W ≤
      expectation (K.joint p) (fun z ↦ quad W (a z.2 - X z.1)) := by
  rw [← sub_nonneg, joint_regret]
  exact sum_nonneg fun y _ ↦ mul_nonneg ((K.predictive p).nonneg y) (quad_nonneg W hW _)

/-- For positive weights, the posterior rule is forced on every occupied
report. Actions can be changed arbitrarily on zero-probability reports. -/
theorem joint_optimal_iff (p : FiniteLaw S) (K : FiniteKernel S Y) (X : S → I → ℝ)
    (W : I → I → ℝ) (hW : Positive W) (a : Y → I → ℝ) :
    expectation (K.joint p) (fun z ↦ quad W (a z.2 - X z.1)) = informedRisk p K X W ↔
      ∀ y, 0 < K.predictive p y → a y = estimate p K X y := by
  rw [← sub_eq_zero, joint_regret, expectation,
    sum_eq_zero_iff_of_nonneg (fun y _ ↦ mul_nonneg ((K.predictive p).nonneg y)
      (quad_nonneg W hW _))]
  constructor
  · intro h y hy
    by_contra hn
    exact (mul_pos hy (hW _ (sub_ne_zero.mpr hn))).ne' (h y (mem_univ y))
  intro h y _
  rcases ((K.predictive p).nonneg y).eq_or_lt with hy | hy
  · rw [← hy, zero_mul]
  simp [h y hy, quad]

/-- Separate squared errors with one weight per coordinate. -/
def diagonal [DecidableEq I] (w : I → ℝ) (i j : I) : ℝ := if i = j then w i else 0

theorem diagonal_quad [DecidableEq I] (w v : I → ℝ) :
    quad (diagonal w) v = ∑ i, w i * (v i)^2 := by
  simp [quad, diagonal, ite_mul, sq]

theorem diagonal_positive [DecidableEq I] (w : I → ℝ) (hw : ∀ i, 0 < w i) :
    Positive (diagonal w) := by
  intro v h
  rw [diagonal_quad]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact (mul_pos (hw i) (sq_pos_of_ne_zero hi)).trans_le
    (single_le_sum (fun j _ ↦ mul_nonneg (hw j).le (sq_nonneg _)) (mem_univ i))

/-- Adding a Gram matrix permits coupled losses with arbitrary real
loadings, including rank-deficient feature maps. -/
def coupled [DecidableEq I] [Fintype J] (w : I → ℝ) (A : J → I → ℝ) (i j : I) : ℝ :=
  diagonal w i j + ∑ k, A k i * A k j

theorem coupled_quad [DecidableEq I] [Fintype J] (w : I → ℝ) (A : J → I → ℝ) (v : I → ℝ) :
    quad (coupled w A) v = quad (diagonal w) v + ∑ k, (transform A v k)^2 := by
  simp only [quad, coupled, add_mul, sum_add_distrib, sum_mul]
  congr 1
  simp_rw [sum_comm (s := univ (α := I)) (t := univ (α := J))]
  apply sum_congr rfl
  intro k _
  simp only [transform, sq, sum_mul, mul_sum]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

theorem coupled_positive [DecidableEq I] [Fintype J] (w : I → ℝ) (A : J → I → ℝ)
    (hw : ∀ i, 0 < w i) : Positive (coupled w A) := by
  intro v hv
  rw [coupled_quad]
  exact add_pos_of_pos_of_nonneg (diagonal_positive w hw v hv)
    (sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Independent actuator limits permit coordinate projection for diagonal
weights. The same clipping rule is not assumed for coupled losses. -/
def clip (lo hi v : I → ℝ) (i : I) : ℝ := max (lo i) (min (hi i) (v i))

omit [Fintype I] in
theorem clip_mem (lo hi v : I → ℝ) (h : ∀ i, lo i ≤ hi i) (i : I) :
    clip lo hi v i ∈ Set.Icc (lo i) (hi i) :=
  ⟨le_max_left _ _, max_le (h i) (min_le_left _ _)⟩

theorem box_regret [DecidableEq I] (p : FiniteLaw S) (X : S → I → ℝ)
    (w lo hi a : I → ℝ) (hw : ∀ i, 0 < w i) (ha : ∀ i, a i ∈ Set.Icc (lo i) (hi i)) :
    let z := clip lo hi (mean p X)
    quad (diagonal w) (a - z) ≤ risk p X (diagonal w) a - risk p X (diagonal w) z := by
  intro z
  rw [risk_decomposition, risk_decomposition, add_sub_add_left_eq_sub,
    diagonal_quad, diagonal_quad, diagonal_quad, ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (hw i).le
  have orth : 0 ≤ (a i - z i) * (z i - mean p X i) := by
    rcases le_total (mean p X i) (lo i) with h | h
    · have hz : z i = lo i := max_eq_left ((min_le_right _ _).trans h)
      rw [hz]
      exact mul_nonneg (sub_nonneg.mpr (ha i).1) (sub_nonneg.mpr h)
    rcases le_total (mean p X i) (hi i) with k | k
    · have hz : z i = mean p X i := by simp only [z, clip, min_eq_right k, max_eq_right h]
      rw [hz, sub_self, mul_zero]
    · have hz : z i = hi i := by
        simp only [z, clip, min_eq_left k, max_eq_right ((ha i).1.trans (ha i).2)]
      rw [hz]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (ha i).2) (sub_nonpos.mpr k)
  simp only [Pi.sub_apply]
  linarith only [orth]

theorem box_strict [DecidableEq I] (p : FiniteLaw S) (X : S → I → ℝ)
    (w lo hi a : I → ℝ) (hw : ∀ i, 0 < w i) (ha : ∀ i, a i ∈ Set.Icc (lo i) (hi i))
    (h : a ≠ clip lo hi (mean p X)) :
    risk p X (diagonal w) (clip lo hi (mean p X)) < risk p X (diagonal w) a :=
  sub_pos.mp ((diagonal_positive w hw _ (sub_ne_zero.mpr h)).trans_le
    (box_regret p X w lo hi a hw ha))

end
end FEPComposed.VectorControl
