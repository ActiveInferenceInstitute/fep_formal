import FepSketches.finite_information

/-!
# A finite certificate for generalized future costs

The row score drops constants common to every state.  A constant score
certifies global optimality. An interval enclosing every score gives an
additive error bound without assuming exact stationarity.
-/

namespace SensorOptimality
open FEP FEP.FiniteInformation
noncomputable section
variable {S O : Type*} [Fintype S] [Fintype O]

private theorem split_reference (b r z : FiniteLaw S)
    (hr : ∀ s, 0 < r s) (hz : ∀ s, 0 < z s) :
    finiteKL b r = finiteKL b z + ∑ s, b s * (Real.log (z s) - Real.log (r s)) := by
  rw [finiteKL_eq_crossEntropy_sub_entropy _ _ hr,
      finiteKL_eq_crossEntropy_sub_entropy _ _ hz]
  have h : crossEntropy b r - crossEntropy b z =
      ∑ s, b s * (Real.log (z s) - Real.log (r s)) := by
    rw [crossEntropy, crossEntropy, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    ring
  linarith

private theorem average (b : FiniteLaw S) (A : FiniteKernel S O) (f : O → ℝ) :
    ∑ o, A.predictive b o * f o = ∑ s, b s * ∑ o, A s o * f o := by
  simp_rw [FiniteKernel.predictive_mass, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

variable (r : FiniteLaw S) (A : FiniteKernel S O) (c : FiniteLaw O) (z : FiniteLaw S)

def future (b : FiniteLaw S) : ℝ :=
  finiteKL b r + finiteKL (A.predictive b) c + conditionalEntropy b A

def score (s : S) : ℝ :=
  Real.log (z s) - Real.log (r s) +
    (∑ o, A s o * (Real.log (A.predictive z o) - Real.log (c o))) + entropy (A.row s)

variable (hr : ∀ s, 0 < r s) (hc : ∀ o, 0 < c o)
  (hz : ∀ s, 0 < z s) (hout : ∀ o, 0 < A.predictive z o)

include hr hc hz hout

theorem decomposition (b : FiniteLaw S) :
    future r A c b = finiteKL b z + finiteKL (A.predictive b) (A.predictive z) +
      ∑ s, b s * score r A c z s := by
  rw [future, split_reference b r z hr hz,
    split_reference (A.predictive b) c (A.predictive z) hc hout,
    average b A (fun o => Real.log (A.predictive z o) - Real.log (c o))]
  simp only [score, conditionalEntropy, mul_add, Finset.sum_add_distrib]
  ring

theorem excess (b : FiniteLaw S) :
    future r A c b - future r A c z =
      finiteKL b z + finiteKL (A.predictive b) (A.predictive z) +
        ∑ s, (b s - z s) * score r A c z s := by
  rw [decomposition r A c z hr hc hz hout b,
      decomposition r A c z hr hc hz hout z, finiteKL_self, finiteKL_self]
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

theorem strict_minimum (k : ℝ) (flat : ∀ s, score r A c z s = k)
    (b : FiniteLaw S) (different : b ≠ z) :
    future r A c z < future r A c b := by
  apply sub_pos.mp
  rw [excess r A c z hr hc hz hout]
  simp_rw [flat, ← Finset.sum_mul, Finset.sum_sub_distrib, b.sum_one, z.sum_one]
  have pos := lt_of_le_of_ne (finiteKL_nonneg b z)
    (fun h => different ((finiteKL_eq_zero_iff _ _).mp h.symm))
  linarith [finiteKL_nonneg (A.predictive b) (A.predictive z)]

theorem interval_bound (lo hi : ℝ)
    (bounds : ∀ s, lo ≤ score r A c z s ∧ score r A c z s ≤ hi)
    (b : FiniteLaw S) :
    future r A c z ≤ future r A c b + (hi - lo) := by
  have lower : lo ≤ ∑ s, b s * score r A c z s := by
    calc
      lo = ∑ s, b s * lo := by rw [← Finset.sum_mul, b.sum_one, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (bounds s).1 (b.nonneg s)
  have upper : ∑ s, z s * score r A c z s ≤ hi := by
    calc
      _ ≤ ∑ s, z s * hi :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (bounds s).2 (z.nonneg s)
      _ = hi := by rw [← Finset.sum_mul, z.sum_one, one_mul]
  rw [decomposition r A c z hr hc hz hout b,
      decomposition r A c z hr hc hz hout z, finiteKL_self, finiteKL_self]
  linarith [finiteKL_nonneg b z, finiteKL_nonneg (A.predictive b) (A.predictive z)]

end
end SensorOptimality

#print axioms SensorOptimality.decomposition
#print axioms SensorOptimality.excess
#print axioms SensorOptimality.strict_minimum
#print axioms SensorOptimality.interval_bound
