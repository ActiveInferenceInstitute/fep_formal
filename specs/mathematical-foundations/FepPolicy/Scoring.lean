import FepPolicy.Timing
import FepSketches.variational_duality

/-!
# Exact fixed-point scores for deterministic observation paths

A finite observation has an integer loss. A deterministic transition
implements a second state machine on those loss values. The two path risks
are related by the same affine transformation at either observation epoch.
-/

open FEP FEP.FiniteInformation FEP.VariationalDuality FEP.PolicyTiming

namespace FEP.PolicyScoring

variable {S A : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

omit [Nonempty S] in
theorem point_entropy (s : S) : entropy (FiniteLaw.pointMass s) = 0 := by
  unfold entropy
  apply Finset.sum_eq_zero
  intro i _
  change Real.negMulLog (if i = s then 1 else 0) = 0
  split <;> simp [Real.negMulLog]

/-- The Gibbs law has full support even if the prediction is a point mass. -/
theorem point_risk (E : S → ℝ) (s : S) :
    finiteKL (FiniteLaw.pointMass s) (energyGibbsLaw E 1) =
      E s + Real.log (energyPartition E 1) := by
  have mean : expectation (FiniteLaw.pointMass s) E = E s := by
    change ∑ i, (if i = s then (1 : ℝ) else 0) * E i = E s
    simp [ite_mul]
  have h := entropy_eq_energy_add_logPartition_sub_kl E 1 (FiniteLaw.pointMass s)
  rw [point_entropy, mean, one_mul] at h
  exact (sub_eq_zero.mp h.symm).symm

omit [DecidableEq S] in
/-- With a known hidden state, the observation-law entropy is the
ambiguity term. It cancels the entropy inside KL even for sparse sensors. -/
theorem risk_ambiguity (E : S → ℝ) (q : FiniteLaw S) :
    finiteKL q (energyGibbsLaw E 1) + entropy q =
      expectation q E + Real.log (energyPartition E 1) := by
  rw [entropy_eq_energy_add_logPartition_sub_kl E 1 q, one_mul]
  ring

noncomputable def risk (E : S → ℝ) (s : S) :=
  finiteKL (FiniteLaw.pointMass s) (energyGibbsLaw E 1)

/-- Any length, any initial state and any action type. The integer machine
only needs to simulate transitions on the image of the loss function. -/
theorem path_refinement (step : S → A → S) (next : ℕ → A → ℕ)
    (loss : S → ℕ) (E : S → ℝ) (scale : ℝ)
    (units : ∀ s, E s = (loss s : ℝ) / scale)
    (sim : ∀ s a, loss (step s a) = next (loss s) a)
    (s : S) (xs : List A) :
    before step (risk E) s xs = xs.length * Real.log (energyPartition E 1) +
      ((before next id (loss s) xs : ℕ) : ℝ) / scale ∧
    after step (risk E) s xs = xs.length * Real.log (energyPartition E 1) +
      ((after next id (loss s) xs : ℕ) : ℝ) / scale := by
  induction xs generalizing s with
  | nil => simp [before, after]
  | cons a xs ih =>
    obtain ⟨hb, ha⟩ := ih (step s a)
    rw [before, after, hb, ha, before, after, List.length_cons, ← sim]
    simp only [risk, point_risk, units, Nat.cast_add, Nat.cast_one, id_eq]
    constructor <;> ring

/-- For equal horizons the shared offset cancels. This preserves exact
boundary equality as well as both strict sides of the comparison. -/
theorem approx_iff (scale c : ℝ) (positive : 0 < scale) (x y t : ℕ) :
    c + (x : ℝ) / scale ≤ c + (y : ℝ) / scale + (t : ℝ) / scale ↔ x ≤ y + t := by
  rw [add_assoc, add_le_add_iff_left, ← add_div, div_le_div_iff_of_pos_right positive]
  exact_mod_cast Iff.rfl

end FEP.PolicyScoring
