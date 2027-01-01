import FepSketches.composed

/-!
# Which part of the permanent move enters the fill price?

Change the execution price in the actual ledger. Midpoint execution
is exactly where the residual quadratic turnover term vanishes. A
two-order test identifies the sign on either side of that midpoint.
-/

namespace FilterActions.PortfolioExecution

open FEP.InventoryControl (execute charge)
open FEPComposed.PortfolioImpact Finset
open scoped NNReal

noncomputable section

variable {I : Type} [Fintype I] (γ t : ℝ) (l : I → ℝ) (f s : I → ℝ≥0)

def reprice (b : Book I) (q : I → ℝ) (i : I) :=
  b.mark i + t * permanent γ l b.units q i + s i * (q i - b.units i)

def settle (b : Book I) (q r : I → ℝ) : Book I :=
  { after γ l f s b q r with cash := b.cash + ∑ i,
    (execute ⟨0, b.units i⟩ (reprice γ t l s b q i) (fill γ l f b q r i)).cash }

theorem midpoint (b : Book I) (q r : I → ℝ) : settle γ (1/2) l f s b q r = after γ l f s b q r := by
  have he : reprice γ (1/2) l s b q = quote γ l s b q := by
    funext i
    unfold reprice quote
    ring
  rw [settle,he]
  rfl

theorem debit (b : Book I) (q r : I → ℝ) (i : I) :
    (execute ⟨0, b.units i⟩ (reprice γ t l s b q i) (fill γ l f b q r i)).cash -
      (posted γ l f s b q r i).cash =
        (1/2-t)*γ*factor l (q-b.units) * (l i * (q i - b.units i)) := by
  simp only [execute, reprice, posted, quote, fill, permanent, charge]
  ring

theorem residual (b : Book I) (q r : I → ℝ) :
    wealth (settle γ t l f s b q r) - wealth (after γ l f s b q r) =
      (1/2-t)*γ*(factor l (q-b.units))^2 := by
  rw [wealth, wealth, settle]
  dsimp only
  rw [add_sub_add_right_eq_sub]
  change b.cash + _ - (b.cash + ∑ i, (posted γ l f s b q r i).cash) = _
  rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
  simp_rw [debit]
  rw [← mul_sum, sq, ← mul_assoc]
  rfl

theorem balance (b : Book I) (q r : I → ℝ) :
    wealth (settle γ t l f s b q r) - wealth b =
      (∑ i, q i * r i) - friction f s b.units q +
      (potential γ l q - potential γ l b.units) + (1/2-t)*γ*(factor l (q-b.units))^2 := by
  linarith only [residual γ t l f s b q r, one_step γ l f s b q r]

def cycle (b : Book I) (q : I → ℝ) :=
  settle γ t l f s (settle γ t l f s b q 0) b.units 0

theorem round_trip (b : Book I) (q : I → ℝ) :
    wealth (cycle γ t l f s b q) - wealth b =
      2*((1/2-t)*γ*(factor l (q-b.units))^2 - friction f s b.units q) := by
  have h := balance γ t l f s (settle γ t l f s b q 0) b.units 0
  have k := balance γ t l f s b q 0
  have hu : (settle γ t l f s b q 0).units = q := after_units γ l f s b q 0
  rw [hu, friction_symm, factor_sub, sub_sq_comm] at h
  rw [factor_sub] at k
  simp only [Pi.zero_apply,mul_zero,sum_const_zero] at h k
  rw [cycle, factor_sub]
  linarith only [h,k]

theorem no_gain (b : Book I) (q : I → ℝ) (hg : 0 ≤ γ) (ht : 1/2 ≤ t) :
    wealth (cycle γ t l f s b q) ≤ wealth b := by
  rw [← sub_nonpos, round_trip]
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr
    ((mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ht) hg) (sq_nonneg _)).trans (friction_nonneg _ _ _ _)))

theorem threshold (b : Book I) (q : I → ℝ) (hg : 0 < γ)
    (hd : factor l (q-b.units) ≠ 0) :
    wealth b < wealth (cycle γ t l 0 0 b q) ↔ t < 1/2 := by
  rw [← sub_pos, round_trip]
  have hz : friction 0 0 b.units q = 0 := by simp [friction]
  rw [hz, sub_zero, mul_pos_iff_of_pos_left (by norm_num : (0:ℝ) < 2),
    mul_pos_iff_of_pos_right (sq_pos_of_ne_zero hd), mul_pos_iff_of_pos_right hg, sub_pos]

end

end FilterActions.PortfolioExecution
