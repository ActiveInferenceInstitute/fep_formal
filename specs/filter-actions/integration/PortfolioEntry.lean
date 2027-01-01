import PortfolioHorizon

/-!
# Exact entry sizes for a finite holding period

Start flat. Buy once and hold a fixed portfolio through all n periods,
using the same myopic sensing feedback throughout. The model here has
zero permanent impact and no terminal liquidation. Four periods is
break-even for the full long-run target against flat. An optimally
sized trade beats flat from the second period onward.
-/

namespace FilterActions.PortfolioEntry

open FEPComposed FEPComposed.PortfolioControl FEPComposed.PortfolioImpact
open FEPComposed.PortfolioTarget FEPComposed.AverageControl
open FEPComposed.NonlinearAverage (plant)
open FEPComposed.NonlinearSensor (myopic)
open FEPComposed.DiscountedControl (feedback)
open FilterActions.PortfolioHorizon
open scoped NNReal

noncomputable section

def x (n : ℕ) : ℝ :=
  if n ≤ 1 then 0 else if n ≤ 4 then (3/2 - 2/(n : ℝ))/4 else 1/2 - 1/(n : ℝ)

def y (n : ℕ) : ℝ :=
  if n ≤ 4 then 0 else 1/4 - 1/(n : ℝ)

theorem bounds (n : ℕ) : x n ∈ Set.Icc (0:ℝ) 1 ∧ y n ∈ Set.Icc (0:ℝ) 1 := by
  by_cases hn : n ≤ 4
  · interval_cases n <;> norm_num [x, y]
  have h : (4:ℝ) < n := by exact_mod_cast (lt_of_not_ge hn)
  have hp : (0:ℝ) < n := by linarith
  have hu : 1/(n:ℝ) < 1/4 := (div_lt_iff₀ hp).mpr (by linarith)
  have hl : 0 < 1/(n:ℝ) := by positivity
  simp only [x, y, ite_eq_right (show ¬ n ≤ 1 by omega), ite_eq_right hn, Set.mem_Icc]
  constructor <;> constructor <;> linarith

def entry (n : ℕ) : Holdings Bool := fun i ↦
  if i then ⟨x n, (neg_nonpos.mpr zero_le_one).trans (bounds n).1.1, (bounds n).1.2⟩
  else ⟨y n, (neg_nonpos.mpr zero_le_one).trans (bounds n).2.1, (bounds n).2.2⟩

def objective (n : ℕ) (a b : ℝ) : ℝ :=
  n * (a^2 + b^2 + (a-b)^2 - 3/2*a) + 2 * (|a| + |b|)

def sx (n : ℕ) := (n:ℝ) * (3/2 - 4*x n + 2*y n)

def sy (n : ℕ) := (n:ℝ) * (2*x n - 4*y n)

/-- Each supporting slope lies inside the fee interval and saturates
on a nonzero trade. At n = 4 the second slope first reaches the fee,
while the second position is still zero. -/
theorem slopes (n : ℕ) :
    |sx n| ≤ 2 ∧ sx n * x n = 2 * |x n| ∧
    |sy n| ≤ 2 ∧ sy n * y n = 2 * |y n| := by
  by_cases hn : n ≤ 4
  · interval_cases n <;> norm_num [sx, sy, x, y]
  have h : (4:ℝ) < n := by exact_mod_cast (lt_of_not_ge hn)
  have hp : (0:ℝ) < n := by linarith
  have he : sx n = 2 ∧ sy n = 2 := by
    simp only [sx, sy, x, y, ite_eq_right (show ¬ n ≤ 1 by omega), ite_eq_right hn]
    constructor <;> field_simp <;> ring
  rw [he.1, he.2, abs_of_nonneg (bounds n).1.1, abs_of_nonneg (bounds n).2.1]
  norm_num

theorem support (s a u : ℝ) (hs : |s| ≤ 2) (ha : s*a = 2*|a|) :
    0 ≤ 2*(|u|-|a|) - s*(u-a) := by
  have he := mul_le_mul_of_nonneg_right hs (abs_nonneg u)
  rw [← abs_mul] at he
  linarith only [ha, (le_abs_self _).trans he]

theorem expansion (n : ℕ) (a b : ℝ) :
    objective n a b - objective n (x n) (y n) =
      n * ((a-x n)^2 + (b-y n)^2 + ((a-x n)-(b-y n))^2) +
        (2*(|a|-|x n|) - sx n*(a-x n)) + (2*(|b|-|y n|) - sy n*(b-y n)) := by
  unfold objective sx sy
  ring

theorem strong_gap (n : ℕ) (a b : ℝ) :
    n * ((a-x n)^2 + (b-y n)^2 + ((a-x n)-(b-y n))^2) ≤
      objective n a b - objective n (x n) (y n) := by
  obtain ⟨hs, ha, ht, hb⟩ := slopes n
  rw [expansion]
  exact (le_add_of_nonneg_right (support _ _ a hs ha)).trans
    (le_add_of_nonneg_right (support _ _ b ht hb))

theorem objective_eq (n : ℕ) (b : NonlinearFeedback.State) (r : Holdings Bool) :
    n * holding model r + charge model (b, flat Bool) r = objective n (pos r true) (pos r false) := by
  rw [exact_gap, ← optimum]
  norm_num [charge, model, friction, flat, pos, Fintype.sum_bool, objective]
  ring

theorem entry_min (n : ℕ) (hn : 0 < n) (b : NonlinearFeedback.State) (r : Holdings Bool) :
    n * holding model (entry n) + charge model (b, flat Bool) (entry n) ≤
      n * holding model r + charge model (b, flat Bool) r := by
  rw [objective_eq, objective_eq, ← sub_nonneg]
  exact le_trans (by positivity) (strong_gap n (pos r true) (pos r false))

theorem bill_formula (n : ℕ) (hn : 0 < n) (b : NonlinearFeedback.State) (r : Holdings Bool) :
    total (joint model (impact 0)) (feedback (policy r)) n (b,flat Bool) =
      total plant (feedback myopic) n b + (n * holding model r + charge model (b,flat Bool) r) := by
  cases n with
  | zero => omega
  | succ n =>
    unfold total
    rw [fixed_bill model (impact 0) rfl _ _ _ _ []]
    simp [model, impact, reserve, potential, add_assoc]

theorem bill_gap (n : ℕ) (hn : 0 < n) (b : NonlinearFeedback.State) (r : Holdings Bool) :
    total (joint model (impact 0)) (feedback (policy r)) n (b,flat Bool) -
      total (joint model (impact 0)) (feedback (policy (entry n))) n (b,flat Bool) =
      objective n (pos r true) (pos r false) - objective n (x n) (y n) := by
  rw [bill_formula n hn, bill_formula n hn, add_sub_add_left_eq_sub, objective_eq, objective_eq]
  rfl

theorem optimal_bill (n : ℕ) (hn : 0 < n) (b : NonlinearFeedback.State) (r : Holdings Bool) :
    total (joint model (impact 0)) (feedback (policy (entry n))) n (b,flat Bool) ≤
      total (joint model (impact 0)) (feedback (policy r)) n (b,flat Bool) := by
  rw [bill_formula n hn, bill_formula n hn]
  exact add_le_add le_rfl (entry_min n hn b r)

theorem unique_optimal (n : ℕ) (hn : 0 < n) (b : NonlinearFeedback.State) (r : Holdings Bool) :
    total (joint model (impact 0)) (feedback (policy r)) n (b,flat Bool) =
      total (joint model (impact 0)) (feedback (policy (entry n))) n (b,flat Bool) ↔ r = entry n := by
  refine ⟨fun h ↦ ?_, by rintro rfl; rfl⟩
  have hg := strong_gap n (pos r true) (pos r false)
  rw [← bill_gap n hn b r, h, sub_self] at hg
  have h0 := nonpos_of_mul_nonpos_right hg (Nat.cast_pos.mpr hn)
  have last := sq_nonneg ((pos r true - x n) - (pos r false - y n))
  have ht : pos r true = x n := sub_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith only [h0, last, sq_nonneg (pos r false-y n)]) (sq_nonneg _)))
  have hf : pos r false = y n := sub_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith only [h0, last, sq_nonneg (pos r true-x n)]) (sq_nonneg _)))
  funext i
  apply Subtype.ext
  cases i
  · exact hf
  exact ht

def saving (n : ℕ) : ℝ :=
  if n ≤ 1 then 0 else if n ≤ 4 then (3*(n:ℝ)-4)^2/(32*n) else 3*(n:ℝ)/8 - 3/2 + 2/n

theorem objective_entry (n : ℕ) : objective n (x n) (y n) = -saving n := by
  rw [objective, abs_of_nonneg (bounds n).1.1, abs_of_nonneg (bounds n).2.1]
  by_cases hn : n ≤ 4
  · interval_cases n <;> norm_num [x, y, saving]
  have h : (4:ℝ) < n := by exact_mod_cast (lt_of_not_ge hn)
  have hp : (0:ℝ) < n := by linarith
  simp only [x, y, saving, ite_eq_right (show ¬ n ≤ 1 by omega), ite_eq_right hn]
  field_simp
  ring

theorem savings (n : ℕ) (b : NonlinearFeedback.State) :
    total (joint model (impact 0)) (feedback (policy (flat Bool))) n (b,flat Bool) -
      total (joint model (impact 0)) (feedback (policy (entry n))) n (b,flat Bool) = saving n := by
  by_cases hn : 0 < n
  · rw [bill_gap n hn, objective_entry]
    simp [flat, pos, objective]
  have hz : n = 0 := by omega
  simp [hz, total, bill, saving]

theorem wins_iff (n : ℕ) (b : NonlinearFeedback.State) :
    total (joint model (impact 0)) (feedback (policy (entry n))) n (b,flat Bool) <
      total (joint model (impact 0)) (feedback (policy (flat Bool))) n (b,flat Bool) ↔ 2 ≤ n := by
  rw [← sub_pos, savings]
  by_cases hn : n ≤ 4
  · interval_cases n <;> norm_num [saving]
  have h : (4:ℝ) < n := by exact_mod_cast (lt_of_not_ge hn)
  simp only [saving, ite_eq_right (show ¬ n ≤ 1 by omega), ite_eq_right hn]
  exact iff_of_true (by linarith only [h, show (0:ℝ) < 2/n by positivity]) (by omega)

theorem two_period (b : NonlinearFeedback.State) :
    pos (entry 2) true = 1/8 ∧ pos (entry 2) false = 0 ∧
    total (joint model (impact 0)) (feedback (policy (entry 2))) 2 (b,flat Bool) =
      total (joint model (impact 0)) (feedback (policy (flat Bool))) 2 (b,flat Bool) - 1/16 := by
  refine ⟨by norm_num [entry, pos, x], by norm_num [entry, pos, y], ?_⟩
  have h := savings 2 b
  norm_num [saving] at h
  linarith only [h]

end

end FilterActions.PortfolioEntry
