import FepPolicy.Scoring
import FepPolicy.Mixture
import FepPolicy.BinaryFEP

/-!
# Risk and ambiguity under predictive state uncertainty

These statements concern a fixed observation kernel, a predictive hidden
law and preferences on outcomes. No agent response or selection is assumed.
-/
namespace FEP.Observation
open FEP.FiniteInformation FEP.VariationalDuality FEP.BinaryMixture

variable {S O : Type*} [Fintype S] [Fintype O]

noncomputable def score (r : FiniteLaw S) (K : FiniteKernel S O) (q : FiniteLaw O) :=
  finiteKL (K.predictive r) q + conditionalEntropy r K

/-- The entropy correction is mutual information. The state may be unknown. -/
theorem decomposition [Nonempty O] (r : FiniteLaw S) (K : FiniteKernel S O) (E : O → ℝ) :
    score r K (energyGibbsLaw E 1) =
      expectation (K.predictive r) E + Real.log (energyPartition E 1) -
        mutualInformation (K.joint r) := by
  unfold score
  rw [← PolicyScoring.risk_ambiguity, PolicyMixture.information_gap]
  ring

theorem expected_energy_iff [Nonempty O] (r : FiniteLaw S) (K : FiniteKernel S O) (E : O → ℝ) :
    score r K (energyGibbsLaw E 1) =
      expectation (K.predictive r) E + Real.log (energyPartition E 1) ↔
      ∀ s, 0 < r s → K.row s = K.predictive r := by
  rw [decomposition, sub_eq_self, mutualInformation_eq_zero_iff,
    PolicyMixture.factorization_iff_active_rows]

/-- In a binary symmetric channel the two rows have the same entropy. -/
noncomputable def channel (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) : FiniteKernel Bool Bool where
  mass s o := if o = s then 1 - p else p
  nonneg _ _ := by split <;> linarith [hp.1, hp.2]
  sum_one s := by cases s <;> simp

theorem noise_entropy {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (r : FiniteLaw Bool) :
    conditionalEntropy r (channel p hp) = entropy (law p hp) := by
  have same (i : Bool) : entropy ((channel p hp).row i) = entropy (law p hp) := by
    cases i <;> simp [entropy, FiniteKernel.row, channel, law, add_comm]
  unfold conditionalEntropy
  simp_rw [same]
  rw [← Finset.sum_mul, r.sum_one, one_mul]

theorem output {p r : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    (channel p hp).predictive (law r hr) true = p + (1-2*p)*r := by
  simp [FiniteKernel.predictive_mass, law, channel]
  ring

theorem binary_score {p r t : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    score (law r hr) (channel p hp) (law t ⟨ht.1.le,ht.2.le⟩) =
      risk (p + (1-2*p)*r) t + entropy (law p hp) := by
  let u := (channel p hp).predictive (law r hr)
  have hu : u true = p + (1-2*p)*r := output hp hr
  have h : u = law (u true) (u.mass_mem_Icc true) := by
    apply FiniteLaw.ext_mass
    funext o
    cases o with
    | true => rfl
    | false =>
      change u false = 1 - u true
      have e := u.sum_one
      simp at e
      linarith
  unfold score
  rw [noise_entropy, ← hu, show (channel p hp).predictive (law r hr) = _ from h, finiteKL_risk _ ht]

/-- The Bernoulli risk is minimized only at a matching preference. -/
theorem zero_iff {x t : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    risk x t = 0 ↔ x = t := by
  rw [← finiteKL_risk hx ht, finiteKL_eq_zero_iff]
  constructor
  · intro h
    exact congrArg (fun r : FiniteLaw Bool => r true) h
  · rintro rfl
    rfl

/-- Along a single Bernoulli family every strict KL sublevel set is an interval. -/
theorem between {x y z t c : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (xy : x ≤ y) (yz : y ≤ z) (l : risk x t < c) (r : risk z t < c) :
    risk y t < c := by
  rcases le_total t y with h | h
  · exact lt_of_le_of_lt (projected_le hz ht (.inl ⟨h,yz⟩)) r
  · exact lt_of_le_of_lt (projected_le hx ht (.inr ⟨xy,h⟩)) l

end FEP.Observation
