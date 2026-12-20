import JointRiskMargins

/-!
# Buying the second coordinate of a finite report

The observer sees Y, then decides whether to pay for Z, then chooses a
Boolean action. The kernel specifies the joint law of both coordinates.
The purchase decision never sees Z. A fee is charged only on purchase.
-/

namespace FEP.SelectiveReport

open JointRiskMargins
noncomputable section

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  (loss : X → Bool → ℝ) (p : FiniteLaw X) (K : FiniteKernel X (Y × Z))

/-- The channel available for free. -/
def first : FiniteKernel X Y where
  mass x y := ∑ z, K x (y, z)
  nonneg x y := Finset.sum_nonneg fun _ _ => K.nonneg _ _
  sum_one x := by rw [← Fintype.sum_prod_type, K.sum_one]

theorem first_jointRisk (y : Y) (u : Bool) :
    jointRisk loss p (first K) y u = ∑ z, jointRisk loss p K (y, z) u := by
  simp only [jointRisk, FiniteKernel.joint, first, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Optimal action cost on the event Y = y, without buying Z. -/
def stop (y : Y) : ℝ :=
  min (jointRisk loss p (first K) y true) (jointRisk loss p (first K) y false)

/-- Optimal action cost and the fee on the same event, with access to Z. -/
def buy (c : ℝ) (y : Y) : ℝ :=
  (∑ z, min (jointRisk loss p K (y, z) true) (jointRisk loss p K (y, z) false)) +
    c * (first K).predictive p y

/-- Joint saving after the fee. Positive means purchase is strictly better. -/
def surplus (c : ℝ) (y : Y) : ℝ := stop loss p K y - buy loss p K c y

theorem surplus_eq (c : ℝ) (y : Y) :
    surplus loss p K c y =
      opposed (fun z => gap loss p K (y, z)) - c * (first K).predictive p y := by
  rw [surplus, stop, buy, first_jointRisk, first_jointRisk, ← sub_sub]
  exact congrArg (· - c * (first K).predictive p y)
    (minimum_gap fun z => jointRisk loss p K (y, z))

theorem worth_price_iff (c : ℝ) (y : Y) :
    0 < surplus loss p K c y ↔
      c * (first K).predictive p y < ∑ z, max 0 (gap loss p K (y, z)) ∧
      c * (first K).predictive p y < ∑ z, max 0 (-gap loss p K (y, z)) := by
  rw [surplus_eq, sub_pos, opposed, lt_min_iff]

theorem surplus_null (c : ℝ) (y : Y) (hy : (first K).predictive p y = 0) :
    surplus loss p K c y = 0 := by
  have hm : ∑ z, K.predictive p (y, z) = 0 := by
    rw [← hy, FiniteKernel.predictive_mass]
    simp only [FiniteKernel.predictive_mass, first, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hz (z : Z) : K.predictive p (y, z) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => (K.predictive p).nonneg _)).mp hm z
      (Finset.mem_univ z)
  rw [surplus_eq, hy, mul_zero, sub_zero, opposed_zero_iff]
  exact Or.inl fun z => by rw [gap, jointRisk_null _ _ _ _ (hz z),
    jointRisk_null _ _ _ _ (hz z), sub_self]

/-- A randomized gate. True buys the second coordinate. Both terminal
decisions have already been minimized for the information they receive. -/
def cost (c : ℝ) (q : FiniteKernel Y Bool) : ℝ :=
  ∑ y, (q y false * stop loss p K y + q y true * buy loss p K c y)

def optimum (c : ℝ) : ℝ := ∑ y, min (stop loss p K y) (buy loss p K c y)

private theorem excess (a b : ℝ) : a - min a b = max 0 (a - b) := by
  rw [← max_sub_sub_left, sub_self]

theorem saving_eq (c : ℝ) :
    observedRisk loss p (first K) - optimum loss p K c =
      ∑ y, max 0 (surplus loss p K c y) := by
  rw [observedRisk, optimum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => excess _ _

theorem fixed_gap (c : ℝ) :
    min (observedRisk loss p (first K)) (observedRisk loss p K + c) -
      optimum loss p K c = opposed (surplus loss p K c) := by
  have hb : observedRisk loss p K + c = ∑ y, buy loss p K c y := by
    rw [observedRisk, Fintype.sum_prod_type]
    simp only [buy, Finset.sum_add_distrib, ← Finset.mul_sum,
      ((first K).predictive p).sum_one, mul_one]
  rw [hb]
  exact minimum_gap (fun y b => if b then stop loss p K y else buy loss p K c y)

theorem strict_advantage_iff (c : ℝ) :
    optimum loss p K c < min (observedRisk loss p (first K)) (observedRisk loss p K + c) ↔
      (∃ y, 0 < surplus loss p K c y) ∧ (∃ y, surplus loss p K c y < 0) := by
  rw [← sub_pos, fixed_gap, opposed_pos_iff]

variable (c : ℝ) (q : FiniteKernel Y Bool)

/-- Every strictly wrong choice contributes its probability times the
absolute joint saving. A tie contributes zero under any randomization. -/
theorem regret_eq :
    cost loss p K c q - optimum loss p K c =
      ∑ y, (q y false * max 0 (surplus loss p K c y) +
            q y true * max 0 (-surplus loss p K c y)) := by
  rw [cost, optimum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  have h : q y true + q y false = 1 := by simpa using q.sum_one y
  rw [surplus, neg_sub, ← excess, ← excess, min_comm (buy _ _ _ _ y)]
  linear_combination min (stop loss p K y) (buy loss p K c y) * h

private theorem local_nonneg (s : ℝ) (y : Y) :
    0 ≤ q y false * max 0 s + q y true * max 0 (-s) :=
  add_nonneg (mul_nonneg (q.nonneg _ _) (le_max_left _ _))
    (mul_nonneg (q.nonneg _ _) (le_max_left _ _))

theorem optimal_iff :
    cost loss p K c q = optimum loss p K c ↔
      ∀ y, (0 < surplus loss p K c y → q y false = 0) ∧
        (surplus loss p K c y < 0 → q y true = 0) := by
  rw [← sub_eq_zero, regret_eq,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => local_nonneg q _ _)]
  simp only [Finset.mem_univ, forall_const]
  apply forall_congr'
  intro y
  rcases lt_trichotomy (surplus loss p K c y) 0 with h | h | h
  · simp [h, h.not_gt, max_eq_left h.le, max_eq_right (neg_nonneg.mpr h.le), h.ne]
  · simp [h]
  · simp [h, h.not_gt, max_eq_right h.le, max_eq_left (neg_nonpos.mpr h.le), h.ne']

/-- Buy only on a strict saving. -/
def threshold : FiniteKernel Y Bool :=
  FiniteKernel.deterministic fun y => decide (0 < surplus loss p K c y)

theorem minimum :
    IsLeast (Set.range (cost loss p K c)) (optimum loss p K c) := by
  constructor
  · refine ⟨threshold loss p K c, (optimal_iff _ _ _ _ _).mpr ?_⟩
    intro y
    constructor
    · intro h
      simp [threshold, FiniteKernel.deterministic, h]
    · intro h
      simp [threshold, FiniteKernel.deterministic, h.not_gt]
  · rintro _ ⟨r, rfl⟩
    rw [← sub_nonneg, regret_eq]
    exact Finset.sum_nonneg fun _ _ => local_nonneg _ _ _

/-- Probability of purchasing the second report. -/
def usage : ℝ := ∑ y, (first K).predictive p y * q y true

theorem cost_affine :
    cost loss p K c q = cost loss p K 0 q + c * usage p K q := by
  rw [cost, cost, usage, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  unfold buy
  ring

/-- A strict fee increase cannot increase usage, even with arbitrary
different tie choices at the two prices. -/
theorem usage_antitone (d : ℝ) (r : FiniteKernel Y Bool) (hcd : c < d)
    (hq : cost loss p K c q = optimum loss p K c)
    (hr : cost loss p K d r = optimum loss p K d) :
    usage p K r ≤ usage p K q := by
  have hc := hq.trans_le ((minimum loss p K c).2 (Set.mem_range_self r))
  have hd := hr.trans_le ((minimum loss p K d).2 (Set.mem_range_self q))
  rw [cost_affine, cost_affine _ _ _ _ r] at hc
  rw [cost_affine, cost_affine _ _ _ _ q] at hd
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hcd)
  linarith

/-- A nonnegative fee certifies the best fee-free risk at any budget
exhausted by one of its optimizers. This includes fractional use at a tie. -/
theorem budget_minimum (hc : 0 ≤ c) (hq : cost loss p K c q = optimum loss p K c) :
    IsLeast (cost loss p K 0 '' {r | usage p K r ≤ usage p K q})
      (optimum loss p K c - c * usage p K q) := by
  constructor
  · exact ⟨q, show usage p K q ≤ usage p K q from le_rfl, by rw [← hq, cost_affine _ _ _ c, add_sub_cancel_right]⟩
  · rintro _ ⟨r, hr, rfl⟩
    have h := (minimum loss p K c).2 (Set.mem_range_self r)
    rw [cost_affine] at h
    exact sub_le_iff_le_add.mpr (h.trans (add_le_add_right (mul_le_mul_of_nonneg_left hr hc) _))

end
end FEP.SelectiveReport
