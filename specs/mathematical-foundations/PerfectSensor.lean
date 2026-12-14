import FepSketches.finite_information

/-!
# The generalized future objective for a perfect sensor

For a deterministic identity sensor the outcome marginal is the state
candidate and the ambiguity is zero.  This file works directly with the
resulting two KL terms. It requires positive reference laws. It does not
apply a full-likelihood-support theorem to a deterministic channel.
-/

namespace PerfectSensor
open FEP FEP.FiniteInformation
noncomputable section
variable {S : Type*} [Fintype S]

def objective (b r c : FiniteLaw S) : ℝ := finiteKL b r + finiteKL b c

def affinity (r c : FiniteLaw S) : ℝ := ∑ s, Real.sqrt (r s * c s)

variable (r c : FiniteLaw S) (hr : ∀ s, 0 < r s) (hc : ∀ s, 0 < c s)

theorem affinity_pos (hr : ∀ s, 0 < r s) (hc : ∀ s, 0 < c s) :
    0 < affinity r c := by
  have hn : (Finset.univ : Finset S).Nonempty := by
    by_contra he
    have h := r.sum_one
    rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at h
    exact zero_ne_one h
  exact Finset.sum_pos (fun s _ => Real.sqrt_pos.2 (mul_pos (hr s) (hc s))) hn

def optimum (hr : ∀ s, 0 < r s) (hc : ∀ s, 0 < c s) : FiniteLaw S where
  mass s := Real.sqrt (r s * c s) / affinity r c
  nonneg s := div_nonneg (Real.sqrt_nonneg _) (affinity_pos r c hr hc).le
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self (affinity_pos r c hr hc).ne'

include hr hc

theorem decomposition (b : FiniteLaw S) :
    objective b r c = 2 * finiteKL b (optimum r c hr hc) - 2 * Real.log (affinity r c) := by
  have hz := affinity_pos r c hr hc
  have ho : ∀ s, 0 < optimum r c hr hc s :=
    fun s => div_pos (Real.sqrt_pos.2 (mul_pos (hr s) (hc s))) hz
  have ce : crossEntropy b r + crossEntropy b c =
      2 * crossEntropy b (optimum r c hr hc) - 2 * Real.log (affinity r c) := by
    have norm : 2 * Real.log (affinity r c) = ∑ s, b s * (2 * Real.log (affinity r c)) := by
      rw [← Finset.sum_mul, b.sum_one, one_mul]
    rw [norm, crossEntropy, crossEntropy, crossEntropy,
      ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    show -b s * Real.log (r s) + -b s * Real.log (c s) =
      2 * (-b s * Real.log (Real.sqrt (r s * c s) / affinity r c)) -
      b s * (2 * Real.log (affinity r c))
    have hp := mul_pos (hr s) (hc s)
    rw [Real.log_div (Real.sqrt_pos.2 hp).ne' hz.ne', Real.log_sqrt hp.le,
      Real.log_mul (hr s).ne' (hc s).ne']
    ring
  rw [objective, finiteKL_eq_crossEntropy_sub_entropy _ _ hr,
    finiteKL_eq_crossEntropy_sub_entropy _ _ hc,
    finiteKL_eq_crossEntropy_sub_entropy _ _ ho]
  linarith

theorem optimality (b : FiniteLaw S) :
    -2 * Real.log (affinity r c) ≤ objective b r c := by
  rw [decomposition r c hr hc]
  linarith [finiteKL_nonneg b (optimum r c hr hc)]

theorem unique_attainment (b : FiniteLaw S) :
    objective b r c = -2 * Real.log (affinity r c) ↔ b = optimum r c hr hc := by
  rw [decomposition r c hr hc, ← finiteKL_eq_zero_iff]
  constructor <;> intro h <;> linarith

theorem strict_improvement (different : r ≠ c) :
    objective (optimum r c hr hc) r c < finiteKL r c := by
  have ne : r ≠ optimum r c hr hc := by
    intro he
    have ratio (s : S) : r s * affinity r c ^ 2 = c s := by
      have hs : r s = Real.sqrt (r s * c s) / affinity r c :=
        congrArg (fun p : FiniteLaw S => p s) he
      have heq := (eq_div_iff (affinity_pos r c hr hc).ne').mp hs
      apply mul_left_cancel₀ (hr s).ne'
      calc
        r s * (r s * affinity r c ^ 2) = (r s * affinity r c) ^ 2 := by ring
        _ = r s * c s := by rw [heq, Real.sq_sqrt (mul_pos (hr s) (hc s)).le]
    have hz : affinity r c ^ 2 = 1 := by
      have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun s _ => ratio s)
      rw [← Finset.sum_mul, r.sum_one, one_mul, c.sum_one] at hsum
      exact hsum
    apply different
    apply FiniteLaw.ext_mass
    funext s
    simpa only [hz, mul_one] using ratio s
  have pos := lt_of_le_of_ne (finiteKL_nonneg r (optimum r c hr hc))
    (fun h => ne ((finiteKL_eq_zero_iff _ _).mp h.symm))
  have hh := decomposition r c hr hc r
  rw [objective, finiteKL_self] at hh
  rw [decomposition r c hr hc, finiteKL_self]
  linarith

end
end PerfectSensor

#print axioms PerfectSensor.affinity_pos
#print axioms PerfectSensor.decomposition
#print axioms PerfectSensor.optimality
#print axioms PerfectSensor.unique_attainment
#print axioms PerfectSensor.strict_improvement
