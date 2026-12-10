import EmpiricalRisk
import FepSketches.finite_probability
import Mathlib.Data.Rat.Cast.Order

/-!
# A real finite law for an empirical joint table

The atom type is the product of the observation slots and the truth slots.
Both the total-mass proof and the expected-loss calculation use the same
enumeration as the rational empirical decision library.
-/

namespace FEP.EmpiricalDecision

open FEP FEP.EmpiricalRisk
open scoped BigOperators

noncomputable section

variable {n m : ℕ} {Action : Type}

private theorem sum_slots {n : ℕ} (f : Fin n → ℚ) :
    ∑ i, f i = ((List.finRange n).map f).sum := by
  simpa only [List.toFinset_finRange] using List.sum_toFinset f (List.nodup_finRange n)

private theorem cast_sum_real {I : Type} (s : Finset I) (f : I → ℚ) :
    ((∑ i ∈ s, f i : ℚ) : ℝ) = ∑ i ∈ s, (f i : ℝ) :=
  map_sum (Rat.castHom ℝ) _ s

/-- Convert the double rational slot sum into a sum over the product type. -/
private theorem sum_atoms (f : Fin n × Fin m → ℚ) :
    ∑ p, f p = ratTotal (fun x => ratTotal (fun t => f (x, t)) (List.finRange m))
      (List.finRange n) := by
  rw [Fintype.sum_prod_type]
  simp only [sum_slots, ratTotal]

/-- Real finite law on joint atoms, using the empirical rational probability
at each atom. -/
def jointLaw (joint : Joint n m) : FiniteLaw (Fin n × Fin m) where
  mass p := (atomWeight joint p.1 p.2 : ℝ)
  nonneg p := Rat.cast_nonneg.mpr (atomWeight_nonneg joint p.1 p.2)
  sum_one := by
    have h : ∑ p : Fin n × Fin m, atomWeight joint p.1 p.2 = 1 :=
      (sum_atoms (fun p : Fin n × Fin m => atomWeight joint p.1 p.2)).trans (atomWeights_sum_one joint)
    simpa only [cast_sum_real, Rat.cast_one] using congrArg (fun q : ℚ => (q : ℝ)) h

/-- Each atom has precisely its empirical probability, including zero-count cells. -/
@[simp] theorem jointLaw_apply (joint : Joint n m) (p : Fin n × Fin m) :
    jointLaw joint p = (atomWeight joint p.1 p.2 : ℝ) := rfl

/-- Casting the empirical rational expectation to the reals is the same as
summing real atom weights times the action loss over the product type. -/
theorem real_expectedRisk (joint : Joint n m) (loss : Fin m → Action → ℕ)
    (policy : Fin n → Action) :
    (expectedRisk joint loss policy : ℝ) =
      ∑ p : Fin n × Fin m, (atomWeight joint p.1 p.2 : ℝ) * (loss p.2 (policy p.1) : ℝ) := by
  have h : expectedRisk joint loss policy =
      ∑ p : Fin n × Fin m, atomWeight joint p.1 p.2 * (loss p.2 (policy p.1) : ℚ) :=
    (sum_atoms (fun p : Fin n × Fin m => atomWeight joint p.1 p.2 * (loss p.2 (policy p.1) : ℚ))).symm
  simpa only [cast_sum_real, Rat.cast_mul, Rat.cast_natCast] using congrArg (fun q : ℚ => (q : ℝ)) h

#print axioms jointLaw_apply
#print axioms real_expectedRisk

end

end FEP.EmpiricalDecision
