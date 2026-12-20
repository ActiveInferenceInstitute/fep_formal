import BinaryObservation

/-!
# Two actions and arbitrary finite observations

A joint risk includes the mass of the report. This makes unused reports
harmless without choosing a conditional law there. The same calculation
quantifies the exact cost of merging or randomly relabeling reports.
-/

namespace FEP.JointRiskMargins

open FEP.DecisionRisk
noncomputable section

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- The smaller total of the positive and negative parts of a signed margin. -/
def opposed (g : Y → ℝ) : ℝ :=
  min (∑ y, max 0 (g y)) (∑ y, max 0 (-g y))

theorem opposed_nonneg (g : Y → ℝ) : 0 ≤ opposed g :=
  le_min (Finset.sum_nonneg fun _ _ => le_max_left _ _)
    (Finset.sum_nonneg fun _ _ => le_max_left _ _)

theorem opposed_pos_iff (g : Y → ℝ) :
    0 < opposed g ↔ (∃ y, 0 < g y) ∧ (∃ y, g y < 0) := by
  unfold opposed
  rw [lt_min_iff, Finset.sum_pos_iff_of_nonneg (fun _ _ => le_max_left _ _),
    Finset.sum_pos_iff_of_nonneg (fun _ _ => le_max_left _ _)]
  simp [lt_max_iff]

theorem opposed_zero_iff (g : Y → ℝ) :
    opposed g = 0 ↔ (∀ y, g y ≤ 0) ∨ (∀ y, 0 ≤ g y) := by
  have h : opposed g = 0 ↔ ¬0 < opposed g :=
    ⟨fun he => not_lt.mpr he.le, fun hn => le_antisymm (le_of_not_gt hn) (opposed_nonneg g)⟩
  rw [h, opposed_pos_iff]
  simp only [not_and_or, not_exists, not_lt]

private theorem excess (x y : ℝ) : x - min x y = max 0 (x - y) := by
  rw [← max_sub_sub_left, sub_self]

/-- The cost of choosing one action across all rows, relative to choosing
separately. Rows can already include their probability weights. -/
theorem minimum_gap (j : Y → Bool → ℝ) :
    min (∑ y, j y true) (∑ y, j y false) - ∑ y, min (j y true) (j y false) =
      opposed (fun y => j y true - j y false) := by
  rw [← min_sub_sub_right, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  unfold opposed
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => excess _ _
  · apply Finset.sum_congr rfl
    intro y _
    rw [neg_sub, min_comm, excess]

variable (loss : X → Bool → ℝ) (p : FiniteLaw X) (K : FiniteKernel X Y)

/-- Expected loss of an action, restricted to one report event. -/
def jointRisk (y : Y) (u : Bool) : ℝ :=
  ∑ x, K.joint p (x, y) * loss x u

/-- Positive means the report favors action false. -/
def gap (y : Y) : ℝ := jointRisk loss p K y true - jointRisk loss p K y false

theorem gap_eq (y : Y) :
    gap loss p K y = ∑ x, p x * K x y * (loss x true - loss x false) := by
  simp only [gap, jointRisk, FiniteKernel.joint, mul_sub, Finset.sum_sub_distrib]

/-- Risk when the same action must be taken on every report. -/
def blindRisk : ℝ := min (∑ x, p x * loss x true) (∑ x, p x * loss x false)

/-- Risk minimized separately at each report. -/
def observedRisk : ℝ := ∑ y, min (jointRisk loss p K y true) (jointRisk loss p K y false)

def value : ℝ := blindRisk loss p - observedRisk loss p K

def ruleRisk (rule : FiniteKernel Y Bool) : ℝ :=
  ∑ y, ∑ u, rule y u * jointRisk loss p K y u

/-- A deterministic rule attains the minimum even among randomized rules. -/
theorem observedRisk_minimum :
    IsLeast (Set.range (ruleRisk loss p K)) (observedRisk loss p K) := by
  constructor
  · let act := fun y => decide (jointRisk loss p K y true ≤ jointRisk loss p K y false)
    refine ⟨FiniteKernel.deterministic act, ?_⟩
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : jointRisk loss p K y true ≤ jointRisk loss p K y false
    · simp [act, h, FiniteKernel.deterministic]
    · simp [act, h, FiniteKernel.deterministic, min_eq_right (le_of_not_ge h)]
  · rintro _ ⟨rule, rfl⟩
    apply Finset.sum_le_sum
    intro y _
    let m := min (jointRisk loss p K y true) (jointRisk loss p K y false)
    calc
      m = ∑ u, rule y u * m := by rw [← Finset.sum_mul, rule.sum_one, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
        (by cases u; exact min_le_right _ _; exact min_le_left _ _) (rule.nonneg y u)

/-- The result holds for every fallback law on impossible reports. -/
theorem jointRisk_eq (fallback : Y → FiniteLaw X) (y : Y) (u : Bool) :
    jointRisk loss p K y u =
      K.predictive p y * ∑ x, bayesReverse p K fallback y x * loss x u := by
  unfold jointRisk
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_assoc, bayesReverse_joint]
  rfl

theorem jointRisk_null (y : Y) (h : K.predictive p y = 0) (u : Bool) :
    jointRisk loss p K y u = 0 := by
  rw [jointRisk_eq loss p K (fun _ => p), h, zero_mul]

theorem sum_jointRisk (u : Bool) :
    ∑ y, jointRisk loss p K y u = ∑ x, p x * loss x u := by
  unfold jointRisk
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_mul, ← K.joint_fstMarginal_mass p x]
  rfl

/-- Either fixed action incurs its own total regret. Take the smaller total. -/
theorem value_eq : value loss p K = opposed (gap loss p K) := by
  unfold value blindRisk
  rw [← sum_jointRisk loss p K true, ← sum_jointRisk loss p K false]
  exact minimum_gap (jointRisk loss p K)

private theorem parts (x : ℝ) :
    max 0 x - max 0 (-x) = x ∧ max 0 x + max 0 (-x) = |x| := by
  rcases le_total 0 x with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), abs_of_nonneg h]
    simp
  · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), abs_of_nonpos h]
    simp

/-- Twice the value is the slack in the triangle inequality for the margins. -/
theorem twice_value_eq :
    2 * value loss p K = (∑ y, |gap loss p K y|) - |∑ y, gap loss p K y| := by
  let g := gap loss p K
  let a := ∑ y, max 0 (g y)
  let b := ∑ y, max 0 (-g y)
  have hd : a - b = ∑ y, g y := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => (parts _).1
  have hs : a + b = ∑ y, |g y| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => (parts _).2
  rw [value_eq]
  change 2 * min a b = (∑ y, |g y|) - |∑ y, g y|
  rw [← hd, ← hs]
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem value_pos_iff :
    0 < value loss p K ↔ (∃ y, 0 < gap loss p K y) ∧ (∃ y, gap loss p K y < 0) := by
  rw [value_eq, opposed_pos_iff]

/-- A tie is compatible with either common action. -/
theorem value_zero_iff :
    value loss p K = 0 ↔ ∃ u, ∀ y v, jointRisk loss p K y u ≤ jointRisk loss p K y v := by
  rw [value_eq, opposed_zero_iff]
  simp only [gap, sub_nonpos, sub_nonneg]
  constructor
  · rintro (h | h)
    · exact ⟨true, fun y v => by cases v; exact h y; exact le_rfl⟩
    · exact ⟨false, fun y v => by cases v; exact le_rfl; exact h y⟩
  · rintro ⟨u, h⟩
    cases u
    · exact Or.inr fun y => h y true
    · exact Or.inl fun y => h y false

/-- Both constant actions must incur regret strictly above the quoted fee. -/
theorem worth_price_iff (c : ℝ) :
    observedRisk loss p K + c < blindRisk loss p ↔
      c < ∑ y, max 0 (gap loss p K y) ∧ c < ∑ y, max 0 (-gap loss p K y) := by
  rw [add_comm, ← lt_sub_iff_add_lt, ← value, value_eq, opposed, lt_min_iff]

variable (G : FiniteKernel Y Z)

theorem jointRisk_comp (z : Z) (u : Bool) :
    jointRisk loss p (G.comp K) z u = ∑ y, G y z * jointRisk loss p K y u := by
  simp only [jointRisk, FiniteKernel.joint, FiniteKernel.comp, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  ring

private theorem split_risk :
    observedRisk loss p K =
      ∑ z, ∑ y, G y z * min (jointRisk loss p K y true) (jointRisk loss p K y false) := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, G.sum_one, one_mul]
  rfl

/-- A garbled output cancels exactly the smaller of the two opposing margins
routed to it. A report may split its weight across several outputs. -/
theorem garbling_loss_eq :
    value loss p K - value loss p (G.comp K) =
      ∑ z, opposed (fun y => G y z * gap loss p K y) := by
  rw [value, value, sub_sub_sub_cancel_left, split_risk loss p K G, observedRisk,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rw [jointRisk_comp, jointRisk_comp]
  have hm (y : Y) := mul_min_of_nonneg (jointRisk loss p K y true)
    (jointRisk loss p K y false) (G.nonneg y z)
  simp_rw [hm, gap, mul_sub]
  exact minimum_gap (fun y u => G y z * jointRisk loss p K y u)

theorem value_comp_le : value loss p (G.comp K) ≤ value loss p K := by
  rw [← sub_nonneg, garbling_loss_eq]
  exact Finset.sum_nonneg fun _ _ => opposed_nonneg _

private theorem scale_nonpos {w t : ℝ} (hw : 0 ≤ w) :
    w * t ≤ 0 ↔ (0 < w → t ≤ 0) := by
  constructor
  · exact fun h hp => le_of_not_gt fun ht => (not_lt.mpr h) (mul_pos hp ht)
  · intro h
    rcases hw.eq_or_lt with h0 | hp
    · rw [← h0, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos hw (h hp)

/-- Lossless garbling may combine ties with strict winners. It may not combine
two reports that strictly prefer different actions at the same output. -/
theorem garbling_preserves_iff :
    value loss p K = value loss p (G.comp K) ↔
      ∀ z, (∀ y, 0 < G y z → gap loss p K y ≤ 0) ∨
        (∀ y, 0 < G y z → 0 ≤ gap loss p K y) := by
  rw [← sub_eq_zero, garbling_loss_eq,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => opposed_nonneg _)]
  simp only [Finset.mem_univ, forall_const, opposed_zero_iff]
  apply forall_congr'
  intro z
  apply or_congr
  · exact forall_congr' fun y => scale_nonpos (G.nonneg y z)
  · apply forall_congr'
    intro y
    simpa only [mul_neg, neg_nonpos] using
      (scale_nonpos (t := -gap loss p K y) (G.nonneg y z))

/-- The joint-risk minimum agrees with the earlier posterior calculation. -/
theorem symmetric_value_eq (table : Bool → Bool → ℝ) {a : ℝ}
    (ha : a ∈ Set.Icc (1 / 2 : ℝ) 1) :
    value table boolFairLaw (BinaryObservation.sensor a ha) =
      BinaryObservation.value table a ha := by
  have h := observedRisk_minimum table boolFairLaw (BinaryObservation.sensor a ha)
  have he := h.unique (BinaryObservation.observedRisk_minimum table ha)
  rw [value, he]
  rfl

end
end FEP.JointRiskMargins
