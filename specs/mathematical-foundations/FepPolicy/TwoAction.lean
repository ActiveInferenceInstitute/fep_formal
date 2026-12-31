import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimax regret for an unknown environment and two decision classes

A weight is the chance of the second action. The loss is averaged *after*
each action is scored. The signed contrast is first cost minus second cost.
Both opposed extremes must be attained. No finiteness or prior on the
environment is required.
-/

namespace FEP.TwoAction
variable {S : Type*} {d : S → ℝ} {a b w τ : ℝ}

/-- Positive and negative extremes of one signed cost difference. -/
structure Extremes (d : S → ℝ) (a b : ℝ) : Prop where
  upper : ∀ s, d s ≤ a
  lower : ∀ s, -d s ≤ b
  first : ∃ s, d s = a
  second : ∃ s, -d s = b

def Safe (d : S → ℝ) (w τ : ℝ) : Prop :=
  ∀ s, (1-w)*d s ≤ τ ∧ w*(-d s) ≤ τ

/-- Each inequality is the expected cost minus one of the two pure costs. -/
theorem regret_iff (x y w τ : ℝ) :
    (1-w)*x + w*y ≤ min x y + τ ↔ (1-w)*(x-y) ≤ τ ∧ w*(-(x-y)) ≤ τ := by
  rw [← min_add_add_right, le_min_iff]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem safe_iff (h : Extremes d a b) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    Safe d w τ ↔ (1-w)*a ≤ τ ∧ w*b ≤ τ := by
  constructor
  · intro r
    obtain ⟨s, hs⟩ := h.first
    obtain ⟨t, ht⟩ := h.second
    rw [← hs, ← ht]
    exact ⟨(r s).1, (r t).2⟩
  · rintro ⟨l,r⟩ s
    exact ⟨(mul_le_mul_of_nonneg_left (h.upper s) (sub_nonneg.mpr hw.2)).trans l,
      (mul_le_mul_of_nonneg_left (h.lower s) hw.1).trans r⟩

/-- Cross multiplication avoids division even when both bounds are zero. -/
theorem lower_bound (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : (1-w)*a ≤ τ ∧ w*b ≤ τ) : a*b ≤ τ*(a+b) := by
  linarith [mul_le_mul_of_nonneg_right h.1 hb, mul_le_mul_of_nonneg_right h.2 ha]

theorem optimal (ha : 0 ≤ a) (hb : 0 ≤ b) (pos : 0 < a+b) :
    a/(a+b) ∈ Set.Icc (0:ℝ) 1 ∧
    (1-a/(a+b))*a = a*b/(a+b) ∧ (a/(a+b))*b = a*b/(a+b) := by
  refine ⟨⟨div_nonneg ha pos.le, (div_le_iff₀ pos).2 (by linarith)⟩, ?_, ?_⟩ <;>
    field_simp
  ring

theorem minimax_iff (h : Extremes d a b) (ha : 0 ≤ a) (hb : 0 ≤ b) (pos : 0 < a+b) :
    (∃ w ∈ Set.Icc (0:ℝ) 1, Safe d w τ) ↔ a*b/(a+b) ≤ τ := by
  constructor
  · rintro ⟨x,hx,r⟩
    exact (div_le_iff₀ pos).2 (lower_bound ha hb ((safe_iff h hx).1 r))
  · intro r
    obtain ⟨hw,hl,hr⟩ := optimal ha hb pos
    exact ⟨_,hw,(safe_iff h hw).2 ⟨hl.le.trans r,hr.le.trans r⟩⟩

theorem unique (ha : 0 < a) (hb : 0 < b)
    (h : (1-w)*a ≤ a*b/(a+b) ∧ w*b ≤ a*b/(a+b)) : w = a/(a+b) := by
  obtain ⟨_,hl,hr⟩ := optimal ha.le hb.le (by linarith)
  apply le_antisymm
  · exact le_of_mul_le_mul_right (h.2.trans hr.ge) hb
  · have e := le_of_mul_le_mul_right (h.1.trans hl.ge) ha
    linarith

theorem improves (ha : 0 < a) (hb : 0 < b) : a*b/(a+b) < min a b := by
  have pos : 0 < a+b := by linarith
  rw [lt_min_iff, div_lt_iff₀ pos, div_lt_iff₀ pos]
  constructor <;> nlinarith [sq_pos_of_pos ha, sq_pos_of_pos hb]

end FEP.TwoAction
