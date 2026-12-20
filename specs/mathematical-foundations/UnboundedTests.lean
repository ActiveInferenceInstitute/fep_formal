import BinaryTestCount

/-! A fair hidden bit already requires unboundedly many tests across experiments. -/
namespace FEP.UnboundedTests
open FEP.DecisionRisk FEP.BinaryTestCount FEP.PosteriorSeparation
noncomputable section

def level {n : ℕ} (i : Fin (n + 1)) : ℝ := (i.val : ℝ) / (n + 1 : ℝ)

/-- Choose a uniform index, then report the state with probability level i. -/
def sensor (n : ℕ) : FiniteKernel Bool (Fin (n + 1) × Bool) where
  mass s y := (n + 1 : ℝ)⁻¹ * (if s = y.2 then level y.1 else 1 - level y.1)
  nonneg s y := by
    have h : level y.1 ≤ 1 := by
      rw [level, div_le_iff₀ (by positivity), one_mul]
      exact_mod_cast y.1.isLt.le
    apply mul_nonneg (by positivity)
    split
    · unfold level
      positivity
    · exact sub_nonneg.mpr h
  sum_one s := by
    rw [Fintype.sum_prod_type]
    have step (i : Fin (n + 1)) :
        (∑ b : Bool, (n + 1 : ℝ)⁻¹ * (if s = b then level i else 1 - level i)) =
          (n + 1 : ℝ)⁻¹ := by
      cases s <;> simp <;> ring
    simp_rw [step]
    simp [mul_inv_cancel₀ (show (n + 1 : ℝ) ≠ 0 by positivity)]

theorem many (n : ℕ) : n + 1 ≤ (occupied boolFairLaw (sensor n)).card := by
  let q (i : Fin (n + 1)) := posterior boolFairLaw (sensor n) (i, true)
  have mass (i : Fin (n + 1)) :
      (sensor n).predictive boolFairLaw (i, true) = 1 / 2 * (n + 1 : ℝ)⁻¹ := by
    simp [FiniteKernel.predictive_mass, sensor, boolFairLaw]
    ring
  have pos (i : Fin (n + 1)) : 0 < (sensor n).predictive boolFairLaw (i, true) := by
    rw [mass]
    positivity
  have he (i : Fin (n + 1)) : q i true = level i := by
    apply mul_left_cancel₀ (pos i).ne'
    change (sensor n).predictive boolFairLaw (i, true) *
      bayesReverse boolFairLaw (sensor n) (fun _ => boolFairLaw) (i, true) true = _
    rw [bayesReverse_joint, mass]
    simp [sensor, boolFairLaw, mul_assoc]
  let f : Fin (n + 1) → ↥(occupied boolFairLaw (sensor n)) :=
    fun i => ⟨q i, (mem_occupied _ _ _).mpr ⟨(i, true), pos i, rfl⟩⟩
  have hf : Function.Injective f := by
    intro i j h
    have hq : q i = q j := congrArg Subtype.val h
    have hi : level i = level j := by rw [← he i, ← he j, hq]
    unfold level at hi
    have hv := (div_left_inj₀ (show (n + 1 : ℝ) ≠ 0 by positivity)).mp hi
    exact Fin.ext (by exact_mod_cast hv)
  simpa using Fintype.card_le_of_injective f hf

theorem no_uniform_budget (I : Type*) [Fintype I] (L : I → Bool → Bool → ℝ) :
    ¬ Separates boolFairLaw (sensor (Fintype.card I + 1)) L := by
  intro h
  have hl := separating_lower_bound _ _ L h
  have hu := many (Fintype.card I + 1)
  omega

end
end FEP.UnboundedTests
