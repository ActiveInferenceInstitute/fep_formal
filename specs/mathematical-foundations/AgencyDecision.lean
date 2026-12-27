import FepSketches.adaptive_value
import FiniteActions

/-!
# Transfer to the independent finite decision development

This consumer sits outside the installed library so the package never
depends on the research workbench. Both use the same finite carriers.
-/
namespace FEP.AgencyDecision

open ControlledMarkov AdaptiveValue Intervention

noncomputable section

variable {X Y Z A : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Nonempty A]

theorem minimum_eq (f : A → ℝ) : best f = FiniteActions.best f := by
  obtain ⟨a, ha⟩ := FiniteActions.best_attained f
  exact le_antisymm (ha.symm ▸ finiteArgmin_le f a) (FiniteActions.best_le f _)

theorem gain_eq (p : FiniteLaw X) (K : FiniteKernel X Y) (c : X → A → ℝ) :
    gain p K c = FiniteActions.value c p K := by
  simp only [gain, risk, minimum_eq, FiniteActions.value, FiniteActions.blindRisk,
    FiniteActions.observedRisk]
  rfl

/-- Each output's lost decision value is priced at execution probability.
This holds even when some observed or coarsened outputs have zero mass. -/
theorem lost_value (p : FiniteLaw X) (K : FiniteKernel X Y) (G : FiniteKernel Y Z)
    (base : X → ℝ) (c : X → A → ℝ) (w : ℝ) (hw : 0 ≤ w) :
    gain p K (gated base c w) - gain p (G.comp K) (gated base c w) =
      w * ∑ z, FiniteActions.best (FiniteActions.routedRegret c p K G z) := by
  unfold gated
  rw [gain_scales p K base c w hw, gain_scales p (G.comp K) base c w hw,
    ← mul_sub, gain_eq, gain_eq, FiniteActions.garbling_loss_eq]

/-- A purely external task is insensitive to all garblings at zero
authority. At any positive authority the same common-action criterion
as at full execution is necessary and sufficient. -/
theorem preserves_iff (p : FiniteLaw X) (K : FiniteKernel X Y) (G : FiniteKernel Y Z)
    (base : X → ℝ) (c : X → A → ℝ) (w : ℝ) (hw : 0 ≤ w) :
    gain p K (gated base c w) = gain p (G.comp K) (gated base c w) ↔
      w = 0 ∨ ∀ z, ∃ a, ∀ y, 0 < G y z → ∀ b, row p K c y a ≤ row p K c y b := by
  unfold gated
  rw [gain_scales p K base c w hw, gain_scales p (G.comp K) base c w hw,
    ← sub_eq_zero, ← mul_sub, mul_eq_zero, sub_eq_zero, gain_eq, gain_eq,
    FiniteActions.garbling_preserves_iff]
  rfl

end

end FEP.AgencyDecision
