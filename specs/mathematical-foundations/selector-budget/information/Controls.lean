import InformationPrice

/-! Endpoint, absent-action and neutral-optimum checks against the public statements. -/

open InformationPrice

namespace PriceControls
noncomputable section

def alwaysZero : Channel := blind 1 (by norm_num) (by norm_num)
def alwaysOne : Channel := blind 0 (by norm_num) (by norm_num)
def correct : Channel := ⟨1, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
def reversed : Channel := ⟨0, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem absent_action_left :
    p alwaysOne = 0 ∧ x0 alwaysOne = 0 ∧ x1 alwaysOne = 1/2 ∧
    forecast alwaysOne = 1/4 ∧ info alwaysOne = 0 := by
  rw [forecast_identity, alwaysOne, blind_info]
  norm_num [p, x0, x1, e0, e1, blind]

theorem absent_action_right :
    p alwaysZero = 1 ∧ x0 alwaysZero = 1/2 ∧ x1 alwaysZero = 0 ∧
    forecast alwaysZero = 3/4 ∧ info alwaysZero = 0 := by
  rw [forecast_identity, alwaysZero, blind_info]
  norm_num [p, x0, x1, e0, e1, blind]

theorem deterministic_correct :
    error correct = 0 ∧ x0 correct = 0 ∧ x1 correct = 0 ∧
    forecast correct = 1/2 ∧ info correct = h := by
  rw [info_identity]
  norm_num [forecast, condH, error, e0, e1, x0, x1, p, correct, binaryH]

theorem deterministic_reversed :
    error reversed = 1 ∧ x0 reversed = 1 ∧ x1 reversed = 1 ∧
    forecast reversed = 1/2 ∧ info reversed = h := by
  rw [info_identity]
  norm_num [forecast, condH, error, e0, e1, x0, x1, p, reversed, binaryH]

theorem biased_strict {t v : ℝ} (ht : 0 < t) (hv : v ≠ 0) (c : Channel) :
    gain (preference v) t c < value t := by
  obtain ⟨_,_,_,hu,he⟩ := priced_sensor v ht c
  exact lt_of_le_of_ne hu (fun heq => hv (he.mp heq).1)

theorem neutral_positive {t : ℝ} (ht : 0 < t) :
    0 < gain (preference 0) t (symmetric t) := by
  rw [(preference_half 0).mpr rfl, symmetric_gain ht]
  exact value_pos ht

end
end PriceControls
