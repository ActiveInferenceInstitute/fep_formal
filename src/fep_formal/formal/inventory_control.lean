module
public import FepSketches.adaptive_value

@[expose] public section

/-!
# Inventory and external influence

A signed fill changes holdings at the current quote. Price response is a
distinct event. The ledger is self-financing with explicit absolute fees.
No interest, borrowing constraints, liquidation slippage or market calibration.
-/
namespace FEP.InventoryControl

open FEP.ControlledMarkov FEP.Intervention FEP.AdaptiveValue Finset

noncomputable section

structure Account where
  cash : ℝ
  units : ℝ

structure Fill where
  quantity : ℝ
  fee : ℝ
  fee_nonneg : 0 ≤ fee
  nextPrice : ℝ

def wealth (s : Account) (price : ℝ) : ℝ := s.cash + s.units*price

def charge (u : Fill) : ℝ := u.fee * |u.quantity|

def execute (s : Account) (price : ℝ) (u : Fill) : Account :=
  ⟨s.cash - price*u.quantity - charge u, s.units + u.quantity⟩

theorem self_financing (s : Account) (price : ℝ) (u : Fill) :
    wealth (execute s price u) price = wealth s price - charge u := by
  unfold wealth execute
  ring

def terminal (s : Account) (price : ℝ) : List Fill → ℝ
  | [] => wealth s price
  | u :: us => terminal (execute s price u) u.nextPrice us

def exposure (units price : ℝ) : List Fill → ℝ
  | [] => 0
  | u :: us => (units+u.quantity)*(u.nextPrice-price) +
      exposure (units+u.quantity) u.nextPrice us

/-- Any realized path, even one determined by past actions or observations.
Holdings after the fill carry the next price increment. -/
theorem pathwise_attribution (s : Account) (price : ℝ) (us : List Fill) :
    terminal s price us - wealth s price =
      exposure s.units price us - (us.map charge).sum := by
  induction us generalizing s price with
  | nil => simp [terminal, exposure]
  | cons u us ih =>
    have h := ih (execute s price u) u.nextPrice
    rw [terminal, exposure, List.map_cons, List.sum_cons]
    unfold execute wealth at *
    dsimp at *
    linarith

theorem no_gain_without_exposure (s : Account) (price : ℝ) (us : List Fill)
    (h : exposure s.units price us ≤ 0) : terminal s price us ≤ wealth s price := by
  have hf : 0 ≤ (us.map charge).sum := by
    apply List.sum_nonneg
    intro z hz
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz
    exact mul_nonneg u.fee_nonneg (abs_nonneg _)
  linarith [pathwise_attribution s price us]

def pnl (q fee entry mark : ℝ) : ℝ := q*(mark-entry) - fee*|q|

def downside (penalty z : ℝ) : ℝ := -z + penalty*(min z 0)^2

/-- Averaging prices before assessing downside can erase risk. When both
branches lose, the omitted term is exactly a weighted variance. -/
theorem downside_gap (penalty w a b : ℝ) (ha : a ≤ 0) (hb : b ≤ 0)
    (hl : 0 ≤ w) (hh : w ≤ 1) :
    mix (downside penalty a) (downside penalty b) w - downside penalty (mix a b w) =
      penalty*w*(1-w)*(a-b)^2 := by
  have hm : mix a b w ≤ 0 := add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hh) ha)
    (mul_nonpos_of_nonneg_of_nonpos hl hb)
  simp only [downside, min_eq_left ha, min_eq_left hb, min_eq_left hm]
  unfold mix
  ring

/-- Mark-to-market after a delay and a remaining holding interval. -/
def quote (m : Motion) (delay remaining : ℝ) (F : Motion → ℝ) : ℝ :=
  (({m.advance delay with acceleration := F (m.advance delay)} : Motion).advance
    remaining).position

def trade (m : Motion) (delay remaining fee penalty w : ℝ)
    (F : ℝ → Motion → ℝ) (q : ℝ) : ℝ :=
  let entry := (m.advance delay).position
  mix (downside penalty (pnl q fee entry (m.advance (delay+remaining)).position))
    (downside penalty (pnl q fee entry (quote m delay remaining (F q)))) w

theorem trade_flat (m : Motion) (delay remaining fee penalty w : ℝ) (F : ℝ → Motion → ℝ) :
    trade m delay remaining fee penalty w F 0 = 0 := by
  simp [trade, mix, downside, pnl]

theorem passive_trade (m : Motion) (delay remaining fee penalty : ℝ)
    (F : ℝ → Motion → ℝ) (q : ℝ) :
    trade m delay remaining fee penalty 0 F q =
      downside penalty (pnl q fee (m.advance delay).position
        (m.advance (delay+remaining)).position) := by
  simp [trade, mix]

/-- For zero risk penalty the extra cost of impact factors into execution
probability, exposure and the delayed displacement of the generative path. -/
theorem impact_attribution (m : Motion) (delay remaining fee w : ℝ)
    (F : ℝ → Motion → ℝ) (q : ℝ) :
    trade m delay remaining fee 0 w F q - trade m delay remaining fee 0 0 F q =
      -w*q*remaining^2*(F q (m.advance delay) - m.acceleration)/2 := by
  have h := Motion.delayed_shift m delay remaining (F q)
  simp only [trade, mix, downside, pnl, quote]
  linear_combination -w*q*h

variable {X : Type*} [Fintype X]

/-- Expected loss remains affine in a single gate even for nonlinear impact
and pathwise downside. This claim is not made for repeated gates. -/
theorem risk_affine (p : FiniteLaw X) (m : X → Motion)
    (delay remaining fee penalty w : ℝ) (F : ℝ → Motion → ℝ) (q : ℝ) :
    cost p (fun x => trade (m x) delay remaining fee penalty w F) q =
      mix (cost p (fun x => trade (m x) delay remaining fee penalty 0 F) q)
        (cost p (fun x => trade (m x) delay remaining fee penalty 1 F) q) w := by
  unfold cost mix
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  simp only [trade, mix]
  ring

/-- Crossing with flat when costs change sign. Equality at the threshold
means indifference, so this includes ties. -/
theorem crossing (a b w : ℝ) (h : a < b) :
    mix a b w ≤ 0 ↔ w ≤ -a / (b-a) := by
  rw [le_div_iff₀ (sub_pos.mpr h), mix]
  constructor <;> intro he <;> linarith

end

end FEP.InventoryControl
