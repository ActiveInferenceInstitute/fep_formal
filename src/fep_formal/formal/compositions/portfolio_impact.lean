module
public import FepSketches.inventory_control

@[expose] public section

/-!
# Carried inventory with permanent cross-asset impact

A simultaneous rebalance moves each mark by the same factor shock
multiplied by the asset's loading. Trades pay the midpoint of the old and
impacted marks, plus linear slippage and an absolute fee. The exogenous
move occurs after execution, so the new inventory earns it. The cash
balance is shared across assets and the positions may have either sign.
-/

namespace FEPComposed.PortfolioImpact

open FEP.InventoryControl (Account Fill execute charge)
open Finset
open scoped NNReal

noncomputable section

variable {I : Type} [Fintype I]

def factor (loading q : I → ℝ) : ℝ := ∑ i, loading i * q i

def friction (fee slip : I → ℝ≥0) (old new : I → ℝ) : ℝ :=
  ∑ i, ((fee i : ℝ) * |new i - old i| + (slip i : ℝ) * (new i - old i)^2)

def potential (γ : ℝ) (loading q : I → ℝ) : ℝ := γ/2 * (factor loading q)^2

theorem factor_sub (loading old new : I → ℝ) :
    factor loading (new - old) = factor loading new - factor loading old := by
  simp only [factor, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem friction_nonneg (fee slip : I → ℝ≥0) (old new : I → ℝ) :
    0 ≤ friction fee slip old new :=
  sum_nonneg fun i _ ↦ add_nonneg (mul_nonneg (fee i).coe_nonneg (abs_nonneg _))
    (mul_nonneg (slip i).coe_nonneg (sq_nonneg _))

theorem friction_self (fee slip : I → ℝ≥0) (q : I → ℝ) : friction fee slip q q = 0 := by
  simp [friction]

theorem friction_symm (fee slip : I → ℝ≥0) (old new : I → ℝ) :
    friction fee slip old new = friction fee slip new old := by
  apply sum_congr rfl
  intro i _
  rw [abs_sub_comm, sub_sq_comm]

structure Book (I : Type) where
  cash : ℝ
  units : I → ℝ
  mark : I → ℝ

def wealth (s : Book I) : ℝ := s.cash + ∑ i, s.units i * s.mark i

variable (γ : ℝ) (loading : I → ℝ) (fee slip : I → ℝ≥0)

/-- The impact vector has rank-one response to the portfolio trade. -/
def permanent (old new : I → ℝ) (i : I) : ℝ :=
  γ * loading i * factor loading (new - old)

theorem potential_change (old new : I → ℝ) :
    ∑ i, permanent γ loading old new i * ((old i + new i)/2) =
      potential γ loading new - potential γ loading old := by
  calc
    _ = (γ/2 * factor loading (new - old)) *
        (∑ i, (loading i * old i + loading i * new i)) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      unfold permanent
      ring
    _ = _ := by
      rw [factor_sub, sum_add_distrib]
      unfold potential factor
      ring

def fill (s : Book I) (new R : I → ℝ) (i : I) : Fill where
  quantity := new i - s.units i
  fee := fee i
  fee_nonneg := (fee i).coe_nonneg
  nextPrice := s.mark i + permanent γ loading s.units new i + R i

def quote (s : Book I) (new : I → ℝ) (i : I) : ℝ :=
  s.mark i + permanent γ loading s.units new i / 2 + slip i * (new i - s.units i)

/-- Each asset ledger starts with zero local cash. The resulting cash
increments are posted exactly once to the shared account. -/
def posted (s : Book I) (new R : I → ℝ) (i : I) : Account :=
  execute ⟨0, s.units i⟩ (quote γ loading slip s new i) (fill γ loading fee s new R i)

def after (s : Book I) (new R : I → ℝ) : Book I where
  cash := s.cash + ∑ i, (posted γ loading fee slip s new R i).cash
  units i := (posted γ loading fee slip s new R i).units
  mark i := (fill γ loading fee s new R i).nextPrice

theorem after_units (s : Book I) (new R : I → ℝ) :
    (after γ loading fee slip s new R).units = new := by
  funext i
  simp [after, posted, execute, fill]

theorem asset_change (s : Book I) (new R : I → ℝ) (i : I) :
    (posted γ loading fee slip s new R i).cash +
      (after γ loading fee slip s new R).units i * (after γ loading fee slip s new R).mark i -
      s.units i * s.mark i =
    new i * R i -
      ((fee i : ℝ) * |new i - s.units i| + (slip i : ℝ) * (new i - s.units i)^2) +
      permanent γ loading s.units new i * ((s.units i + new i)/2) := by
  rw [after_units]
  simp only [after, posted, execute, quote, charge, fill]
  ring

/-- Midpoint execution makes the entire permanent impact contribution
an endpoint difference, even when some individual trades are zero. -/
theorem one_step (s : Book I) (new R : I → ℝ) :
    wealth (after γ loading fee slip s new R) - wealth s =
      (∑ i, new i * R i) - friction fee slip s.units new +
        (potential γ loading new - potential γ loading s.units) := by
  rw [wealth, wealth, ← potential_change, friction, ← sum_sub_distrib, ← sum_add_distrib]
  simp_rw [← asset_change γ loading fee slip s new R]
  rw [sum_sub_distrib, sum_add_distrib]
  simp only [after]
  ring

/-- A path element specifies a new target and the exogenous price move
following the trade. It may be the realization of a feedback decision. -/
abbrev Event (I : Type) := (I → ℝ) × (I → ℝ)

def run (s : Book I) : List (Event I) → Book I
  | [] => s
  | (new, R) :: rest => run (after γ loading fee slip s new R) rest

def gross : List (Event I) → ℝ
  | [] => 0
  | (new, R) :: rest => (∑ i, new i * R i) + gross rest

def costs (old : I → ℝ) : List (Event I) → ℝ
  | [] => 0
  | (new, _) :: rest => friction fee slip old new + costs new rest

def movement : List (Event I) → I → ℝ
  | [] => 0
  | (_, R) :: rest => R + movement rest

theorem costs_nonneg (old : I → ℝ) (xs : List (Event I)) :
    0 ≤ costs fee slip old xs := by
  induction xs generalizing old with
  | nil => exact le_rfl
  | cons e xs ih =>
    obtain ⟨new,R⟩ := e
    exact add_nonneg (friction_nonneg fee slip old new) (ih new)

theorem pathwise (s : Book I) (xs : List (Event I)) :
    wealth (run γ loading fee slip s xs) - wealth s =
      gross xs - costs fee slip s.units xs +
        (potential γ loading (run γ loading fee slip s xs).units -
          potential γ loading s.units) := by
  induction xs generalizing s with
  | nil => simp [run, gross, costs]
  | cons e xs ih =>
    obtain ⟨new,R⟩ := e
    have h := ih (after γ loading fee slip s new R)
    rw [after_units] at h
    rw [run, gross, costs]
    linarith only [h, one_step γ loading fee slip s new R]

/-- Each mark retains just the external moves and the cumulative
permanent response to the net change in factor exposure. -/
theorem path_mark (s : Book I) (xs : List (Event I)) (i : I) :
    (run γ loading fee slip s xs).mark i = s.mark i +
      permanent γ loading s.units (run γ loading fee slip s xs).units i + movement xs i := by
  induction xs generalizing s with
  | nil => simp [run, permanent, factor, movement]
  | cons e xs ih =>
    obtain ⟨new,R⟩ := e
    rw [run, ih, movement, Pi.add_apply, after_units]
    change s.mark i + permanent γ loading s.units new i + R i + _ + _ = _
    simp only [permanent, factor_sub]
    ring

theorem closed_identity (s : Book I) (xs : List (Event I))
    (h : (run γ loading fee slip s xs).units = s.units) :
    wealth (run γ loading fee slip s xs) - wealth s =
      gross xs - costs fee slip s.units xs := by
  rw [pathwise, h, sub_self, add_zero]

/-- Returning just to the starting factor exposure is sufficient when
the exogenous contribution to marked wealth is nonpositive. -/
theorem no_gain (s : Book I) (xs : List (Event I))
    (h : factor loading (run γ loading fee slip s xs).units = factor loading s.units)
    (hr : gross xs ≤ 0) :
    wealth (run γ loading fee slip s xs) ≤ wealth s := by
  rw [← sub_nonpos, pathwise, potential, potential, h, sub_self, add_zero]
  exact sub_nonpos.mpr (hr.trans (costs_nonneg _ _ _ _))

theorem no_moves (xs : List (Event I)) (hr : ∀ e ∈ xs, e.2 = 0) :
    gross xs = 0 ∧ movement xs = 0 := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons e xs ih =>
    obtain ⟨new,R⟩ := e
    have hz : R = 0 := hr _ List.mem_cons_self
    obtain ⟨hg,hm⟩ := ih (fun e he ↦ hr e (List.mem_cons_of_mem _ he))
    simp [gross, movement, hz, hg, hm]

/-- With no exogenous moves a closed inventory path restores every
initial mark, and the cash debit is exactly the accumulated friction. -/
theorem closed_cash (s : Book I) (xs : List (Event I))
    (h : (run γ loading fee slip s xs).units = s.units) (hr : ∀ e ∈ xs, e.2 = 0) :
    (run γ loading fee slip s xs).mark = s.mark ∧
    (run γ loading fee slip s xs).cash = s.cash - costs fee slip s.units xs := by
  obtain ⟨hg,hm⟩ := no_moves xs hr
  have hp : (run γ loading fee slip s xs).mark = s.mark := by
    funext i
    rw [path_mark, h, hm, permanent, factor_sub]
    simp
  refine ⟨hp, ?_⟩
  have hw := closed_identity γ loading fee slip s xs h
  rw [wealth, wealth, h, hp, hg] at hw
  linarith only [hw]

theorem closed_loop (s : Book I) (xs : List (Event I))
    (h : (run γ loading fee slip s xs).units = s.units) (hr : ∀ e ∈ xs, e.2 = 0) :
    wealth (run γ loading fee slip s xs) ≤ wealth s :=
  no_gain γ loading fee slip s xs (congrArg (factor loading) h) (no_moves xs hr).1.le

/-- Each coordinate may have only a fee or only slippage. A genuine
trade has positive friction as soon as every coordinate has one of them. -/
theorem friction_zero (hp : ∀ i, 0 < fee i ∨ 0 < slip i) (old new : I → ℝ) :
    friction fee slip old new = 0 ↔ new = old := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact friction_self _ _ _⟩
  have hz := (sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ univ) ↦
    add_nonneg (mul_nonneg (fee i).coe_nonneg (abs_nonneg (new i - old i)))
      (mul_nonneg (slip i).coe_nonneg (sq_nonneg (new i - old i))))).mp h
  funext i
  by_contra hn
  have hd := sub_ne_zero.mpr hn
  apply (ne_of_gt _ (hz i (mem_univ i)))
  rcases hp i with hf | hs
  · exact add_pos_of_pos_of_nonneg (mul_pos hf (abs_pos.mpr hd))
      (mul_nonneg (slip i).coe_nonneg (sq_nonneg _))
  exact add_pos_of_nonneg_of_pos (mul_nonneg (fee i).coe_nonneg (abs_nonneg _))
    (mul_pos hs (sq_pos_of_ne_zero hd))

theorem costs_zero (hp : ∀ i, 0 < fee i ∨ 0 < slip i) (old : I → ℝ) (xs : List (Event I)) :
    costs fee slip old xs = 0 ↔ ∀ e ∈ xs, e.1 = old := by
  induction xs generalizing old with
  | nil => simp [costs]
  | cons e xs ih =>
    obtain ⟨new,R⟩ := e
    rw [costs, add_eq_zero_iff_of_nonneg (friction_nonneg _ _ _ _) (costs_nonneg _ _ _ _),
      friction_zero fee slip hp, ih, List.forall_mem_cons]
    exact ⟨fun ⟨h,ht⟩ ↦ ⟨h, fun e he ↦ (ht e he).trans h⟩,
      fun ⟨h,ht⟩ ↦ ⟨h, fun e he ↦ (ht e he).trans h.symm⟩⟩

theorem strict_closed_loop (s : Book I) (xs : List (Event I))
    (h : (run γ loading fee slip s xs).units = s.units) (hr : ∀ e ∈ xs, e.2 = 0)
    (hp : ∀ i, 0 < fee i ∨ 0 < slip i) (ht : ∃ e ∈ xs, e.1 ≠ s.units) :
    wealth (run γ loading fee slip s xs) < wealth s := by
  have hc : 0 < costs fee slip s.units xs := by
    apply lt_of_le_of_ne (costs_nonneg _ _ _ _)
    intro hz
    obtain ⟨e,he,hn⟩ := ht
    exact hn ((costs_zero fee slip hp s.units xs).mp hz.symm e he)
  rw [← sub_neg, closed_identity γ loading fee slip s xs h, (no_moves xs hr).1]
  exact sub_neg.mpr hc

end

end FEPComposed.PortfolioImpact
