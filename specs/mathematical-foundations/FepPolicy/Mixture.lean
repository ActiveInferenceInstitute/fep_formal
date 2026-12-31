import FepSketches.variational_duality

/-!
# The order of mixing and scoring

Under a finite policy law p and outcome kernel K, the mean row risk against
a preference q minus the risk of the mixture is the mutual information
between policy and outcome. The only support condition is on predictions
that have positive mass. Both the policy and output marginals may have zeros.

All laws, kernels and information quantities use the finite FEP carriers.
Support is explicit wherever ordinary logarithmic KL is intended.
-/

open FEP FEP.FiniteInformation FEP.VariationalDuality Finset

namespace FEP.PolicyMixture

variable {A O : Type*} [Fintype A] [Fintype O]

/-- A reference needs positive mass only where the scored law puts mass. -/
theorem supported_score (p q : FiniteLaw O) (covers : ∀ y, 0 < p y → 0 < q y) :
    finiteKL p q = crossEntropy p q - entropy p := by
  exact finiteKL_eq_crossEntropy_sub_entropy_of_relativeSupport p q
    (fun y h => covers y (lt_of_le_of_ne (p.nonneg y) h.symm))

theorem information_gap (p : FiniteLaw A) (K : FiniteKernel A O) :
    mutualInformation (K.joint p) = entropy (K.predictive p) - conditionalEntropy p K := by
  have fst : (K.joint p).fstMarginal = p := by
    apply FiniteLaw.ext_mass
    funext a
    exact FiniteKernel.joint_fstMarginal_mass p K a
  rw [mutualInformation_eq_entropy_marginals_without_support, fst, entropy_joint_eq_add_conditional]
  change entropy p + entropy (K.predictive p) - _ = _
  ring

/-- Weighted Jensen-Shannon identity for arbitrary finite policy and observation
spaces. A zero-weight action may even put mass outside preference support. -/
theorem scoring_gap (p : FiniteLaw A) (K : FiniteKernel A O) (q : FiniteLaw O)
    (covers : ∀ y, 0 < K.predictive p y → 0 < q y) :
    (∑ a, p a * finiteKL (K.row a) q) - finiteKL (K.predictive p) q =
      mutualInformation (K.joint p) := by
  classical
  have rows (a : A) : p a * finiteKL (K.row a) q =
      p a * crossEntropy (K.row a) q - p a * entropy (K.row a) := by
    rcases (p.nonneg a).eq_or_lt with h | h
    · simp [← h]
    have ok : ∀ y, 0 < K.row a y → 0 < q y := by
      intro y hy
      apply covers
      exact lt_of_lt_of_le (mul_pos h hy) (single_le_sum (f := fun x => p x * K x y)
        (fun x _ => mul_nonneg (p.nonneg x) (K.nonneg x y)) (mem_univ a))
    rw [supported_score _ _ ok, mul_sub]
  have linear : (∑ a, p a * crossEntropy (K.row a) q) = crossEntropy (K.predictive p) q := by
    simp only [crossEntropy, FiniteKernel.predictive_mass, FiniteKernel.row]
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro y _
    rw [← sum_neg_distrib, sum_mul]
    exact sum_congr rfl fun a _ => by ring
  simp_rw [rows]
  rw [sum_sub_distrib, linear, supported_score _ _ covers, information_gap]
  unfold conditionalEntropy
  ring

theorem mixing_le (p : FiniteLaw A) (K : FiniteKernel A O) (q : FiniteLaw O)
    (covers : ∀ y, 0 < K.predictive p y → 0 < q y) :
    finiteKL (K.predictive p) q ≤ ∑ a, p a * finiteKL (K.row a) q := by
  rw [← sub_nonneg, scoring_gap p K q covers]
  exact mutualInformation_nonneg _

theorem equality_iff (p : FiniteLaw A) (K : FiniteKernel A O) (q : FiniteLaw O)
    (covers : ∀ y, 0 < K.predictive p y → 0 < q y) :
    (∑ a, p a * finiteKL (K.row a) q) = finiteKL (K.predictive p) q ↔
      K.joint p = (K.joint p).fstMarginal.product (K.joint p).sndMarginal := by
  rw [← sub_eq_zero, scoring_gap p K q covers, mutualInformation_eq_zero_iff]


/-- Active rows alone govern factorization. This avoids dividing by a
zero policy mass and puts no constraints on unused alternatives. -/
theorem factorization_iff_active_rows (p : FiniteLaw A) (K : FiniteKernel A O) :
    K.joint p = (K.joint p).fstMarginal.product (K.joint p).sndMarginal ↔
    ∀ a, 0 < p a → K.row a = K.predictive p := by
  have fst : (K.joint p).fstMarginal = p := by
    apply FiniteLaw.ext_mass
    funext a
    exact FiniteKernel.joint_fstMarginal_mass p K a
  rw [fst]
  constructor
  · intro h a ha
    apply FiniteLaw.ext_mass
    funext y
    exact mul_left_cancel₀ ha.ne' (congrArg (fun j : FiniteLaw (A × O) => j (a, y)) h)
  · intro h
    apply FiniteLaw.ext_mass
    funext ⟨a, y⟩
    change p a * K.row a y = p a * K.predictive p y
    rcases (p.nonneg a).eq_or_lt with hz | hp
    · rw [← hz, zero_mul, zero_mul]
    rw [h a hp]

/-- Exactly when every positive-weight policy is predictively identical,
mixing before scoring gives the same risk as averaging the row risks. -/
theorem no_gain_iff (p : FiniteLaw A) (K : FiniteKernel A O) (q : FiniteLaw O)
    (covers : ∀ y, 0 < K.predictive p y → 0 < q y) :
    (∑ a, p a * finiteKL (K.row a) q) = finiteKL (K.predictive p) q ↔
    ∀ a, 0 < p a → K.row a = K.predictive p :=
  (equality_iff p K q covers).trans (factorization_iff_active_rows p K)

/-- Exact excess expected row risk of any covering reference above the
predictive reference, including zero-mass observations. -/
theorem excess_risk (p : FiniteLaw A) (K : FiniteKernel A O) (q : FiniteLaw O)
    (covers : ∀ y, 0 < K.predictive p y → 0 < q y) :
    (∑ a, p a * finiteKL (K.row a) q) -
      (∑ a, p a * finiteKL (K.row a) (K.predictive p)) =
    finiteKL (K.predictive p) q := by
  have self := scoring_gap p K (K.predictive p) (fun _ h => h)
  rw [finiteKL_self, sub_zero] at self
  rw [self, ← scoring_gap p K q covers]
  ring

/-- The predictive reference attains the unique minimum in the
support-admissible domain. -/
theorem optimal_reference_iff (p : FiniteLaw A) (K : FiniteKernel A O) (q : FiniteLaw O)
    (covers : ∀ y, 0 < K.predictive p y → 0 < q y) :
    (∑ a, p a * finiteKL (K.row a) q) ≤
      (∑ a, p a * finiteKL (K.row a) (K.predictive p)) ↔ K.predictive p = q := by
  rw [← sub_nonpos, excess_risk p K q covers, ← finiteKL_eq_zero_iff]
  exact ⟨fun h => le_antisymm h (finiteKL_nonneg _ _), fun h => h.le⟩

end FEP.PolicyMixture
