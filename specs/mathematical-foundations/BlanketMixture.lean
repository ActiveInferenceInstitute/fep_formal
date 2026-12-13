import FepSketches.causal_dynamics

/-!
# Forgetting a finite starting state at a fixed blanket value

The weights below are conditional on the blanket value. Within a component
the internal and external laws are independent. Across components their
probabilities may covary. The last theorem allows null blanket values.
-/

open FEP FEP.CausalDynamics FEP.FiniteInformation

namespace BlanketMixture
noncomputable section

variable {S X Y B : Type*} [Fintype S] [Fintype X] [Fintype Y] [Fintype B]

section
variable (w : FiniteLaw S) (L : FiniteKernel S X) (R : FiniteKernel S Y)

/-- Mix product rows over the same latent starting state on both sides. -/
def joint : FiniteLaw (X × Y) :=
  FiniteKernel.predictive w {
    mass := fun s z => L s z.1 * R s z.2
    nonneg := fun s z => mul_nonneg (L.nonneg s z.1) (R.nonneg s z.2)
    sum_one := by
      intro s
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, R.sum_one, mul_one]
      exact L.sum_one s }

theorem left (x : X) :
    (joint w L R).fstMarginal x = L.predictive w x := by
  change (∑ y, ∑ s, w s * (L s x * R s y)) = ∑ s, w s * L s x
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, R.sum_one, mul_one]

theorem right (y : Y) :
    (joint w L R).sndMarginal y = R.predictive w y := by
  change (∑ x, ∑ s, w s * (L s x * R s y)) = ∑ s, w s * R s y
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, L.sum_one, one_mul]

/-- Centering the left probability suffices because the weights sum to one. -/
def covariance (x : X) (y : Y) : ℝ :=
  ∑ s, w s * ((L s x - L.predictive w x) * R s y)

theorem residual (x : X) (y : Y) :
    covariance w L R x y =
      joint w L R (x, y) -
        (joint w L R).fstMarginal x * (joint w L R).sndMarginal y := by
  rw [left, right, covariance, FiniteKernel.predictive_mass w R, Finset.mul_sum]
  change _ = (∑ s, w s * (L s x * R s y)) - _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem factorizes_iff :
    joint w L R = (joint w L R).fstMarginal.product (joint w L R).sndMarginal ↔
      ∀ x y, covariance w L R x y = 0 := by
  constructor
  · intro h x y
    rw [residual, sub_eq_zero]
    exact congrArg (fun q : FiniteLaw (X × Y) => q (x, y)) h
  · intro h
    apply FiniteLaw.ext_mass
    funext ⟨x, y⟩
    exact sub_eq_zero.mp ((residual w L R x y).symm.trans (h x y))
end

/-- A row on a null blanket event is an arbitrary normalized version. -/
def model (b : FiniteLaw B) (w : B → FiniteLaw S)
    (L : B → FiniteKernel S X) (R : B → FiniteKernel S Y) :
    ConditionalBlanketModel B X Y where
  blanketLaw := b
  conditional z := joint (w z) (L z) (R z)

theorem information_zero_iff (b : FiniteLaw B) (w : B → FiniteLaw S)
    (L : B → FiniteKernel S X) (R : B → FiniteKernel S Y) :
    conditionalMutualInformation (model b w L R) = 0 ↔
      ∀ z, 0 < b z → ∀ x y, covariance (w z) (L z) (R z) x y = 0 := by
  change (∑ z, b z * mutualInformation (joint (w z) (L z) (R z))) = 0 ↔ _
  constructor
  · intro h z hz
    have terms := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      mul_nonneg (b.nonneg i)
        (mutualInformation_nonneg (joint (w i) (L i) (R i))))).mp h
    have hi := (mul_eq_zero.mp (terms z (Finset.mem_univ z))).resolve_left hz.ne'
    exact (factorizes_iff _ _ _).mp ((mutualInformation_eq_zero_iff _).mp hi)
  · intro h
    apply Finset.sum_eq_zero
    intro z _
    rcases (b.nonneg z).eq_or_lt with hz | hz
    · rw [← hz, zero_mul]
    · have hm := (mutualInformation_eq_zero_iff _).mpr
        ((factorizes_iff _ _ _).mpr (h z hz))
      rw [hm, mul_zero]

end
end BlanketMixture

#print axioms BlanketMixture.left
#print axioms BlanketMixture.right
#print axioms BlanketMixture.residual
#print axioms BlanketMixture.factorizes_iff
#print axioms BlanketMixture.information_zero_iff
