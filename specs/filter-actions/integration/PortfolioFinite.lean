import PortfolioHorizon

/-!
# Reduction of the undiscounted finite inventory problem

Assume a constant external mean, proportional fees, zero permanent
impact and no terminal liquidation. Charge every holding its share of
the initial turnover. The triangle inequality makes the resulting
lower bound valid even for a new order after every report. A constant
target attaining the static minimum matches it.
-/

namespace FilterActions.PortfolioFinite

open FEP FEPComposed FEPComposed.PortfolioControl FEPComposed.PortfolioImpact
open FEPComposed.PortfolioTarget FEPComposed.AverageControl
open FEPComposed.NonlinearAverage (plant)
open FEPComposed.NonlinearSensor (myopic displacement)
open FEPComposed.NonlinearFeedback (Ordered radius radius_min stage_mono continuation_mono)
open FEPComposed.DiscountedControl (feedback Policy)
open Finset hiding expect
open FilterActions.PortfolioHorizon
open scoped NNReal

noncomputable section

def sensor : ℕ → NonlinearFeedback.State → ℝ
  | 0, _ => 0
  | n+1, b => step plant (sensor n) b (myopic b)

theorem ordered (n : ℕ) : Ordered (sensor n) := by
  induction n with
  | zero => exact fun _ _ _ ↦ le_rfl
  | succ n ih =>
    intro b c h
    have hr : radius b (myopic b) ≤ radius c (myopic c) := by
      unfold radius
      rw [displacement, displacement]
      exact mul_le_mul_of_nonneg_left h (by norm_num)
    exact add_le_add (stage_mono 0 le_rfl zero_lt_one hr)
      (continuation_mono 0 le_rfl zero_lt_one ih hr)

theorem sensor_le (n : ℕ) (b : NonlinearFeedback.State) (u : ContinuousGate.Intensity) :
    sensor (n+1) b ≤ step plant (sensor n) b u :=
  add_le_add (stage_mono 0 le_rfl zero_lt_one (radius_min b u))
    (continuation_mono 0 le_rfl zero_lt_one (ordered n) (radius_min b u))

theorem sensor_bill (n : ℕ) (b : NonlinearFeedback.State)
    (xs : List (NonlinearFeedback.State × ContinuousGate.Intensity × Bool)) :
    bill plant plant.stage (feedback myopic) 0 n xs b = sensor n b := by
  induction n generalizing b xs with
  | zero => rfl
  | succ n ih =>
    rw [bill]
    simp only [ih, sensor, step, expect, feedback]

variable {I : Type} [Fintype I] (t : Terms I) (p : Impact I)
    (hd : t.down = t.up) (hs : t.slip = 0) (hp : p.strength = 0)

def hurdle (s : State I) (h : ℕ) (r : Holdings I) :=
  h * (t.weight * holding t r) + charge t s r

include hs in
theorem prorate (z s : State I) (a : Action I) (n h : ℕ) (hn : n+1 ≤ h) :
    (n+1 : ℝ) * (charge t z a.2 - charge t z s.2) ≤ h * charge t s a.2 := by
  have ht : charge t z a.2 ≤ charge t z s.2 + charge t s a.2 :=
    charge_triangle t hs z (a.1,s.2) true a.2
  have he : (n+1 : ℝ) ≤ h := by exact_mod_cast hn
  exact (mul_le_mul_of_nonneg_left (by linarith only [ht] :
    charge t z a.2 - charge t z s.2 ≤ charge t s a.2) (by positivity)).trans
      (mul_le_mul_of_nonneg_right he (charge_nonneg t s a.2))

include hd hs hp in
theorem history_floor (z : State I) (h : ℕ) (B : ℝ) (hb : ∀ q, B ≤ hurdle t z h q)
    (π : Policy (State I) (Action I) Bool) (n : ℕ) (hn : n ≤ h)
    (xs : List (State I × Action I × Bool)) (s : State I) :
    h * sensor n s.1 + n * (B - charge t z s.2) ≤
      h * bill (joint t p) (joint t p).stage π 0 n xs s := by
  induction n generalizing s xs with
  | zero => simp [sensor, bill]
  | succ n ih =>
    let a := π xs s
    have he : h * expect plant (sensor n) s.1 a.1 + n * (B - charge t z a.2) ≤
        h * ∑ y, (joint t p).observation s a y *
          bill (joint t p) (joint t p).stage π 0 n (xs ++ [(s,a,y)]) ((joint t p).update s a y) := by
      have hx := sum_le_sum (s := univ) (fun y _ ↦ mul_le_mul_of_nonneg_left
        (ih (Nat.le_of_succ_le hn) (xs ++ [(s,a,y)]) ((joint t p).update s a y))
        ((joint t p).observation s a |>.nonneg y))
      simp only [joint, PotentialControl.adjust, base, mul_add,
        mul_left_comm _ (h:ℝ), sum_add_distrib, ← mul_sum, ← sum_mul,
        FiniteLaw.sum_one, one_mul] at hx
      exact hx
    have hm := mul_le_mul_of_nonneg_left (sensor_le n s.1 a.1) (Nat.cast_nonneg h : (0:ℝ) ≤ h)
    rw [step] at hm
    have hr (q : Holdings I) : reserve t p q = 0 := by simp [reserve, potential, hp]
    have hf := hb a.2
    unfold hurdle at hf
    rw [bill]
    dsimp only
    rw [stage_eq, PortfolioTarget.stage t hd, hr, hr, Nat.cast_succ]
    change _ ≤ _ * (plant.stage s.1 a.1 + _ + charge t s a.2 + 0 - 0 + _)
    linarith only [he, hm, hf, prorate t hs z s a n h hn]

include hd hs hp in
theorem optimal_constant (z : State I) (h : ℕ) (hh : 0 < h)
    (q : Holdings I) (hq : ∀ r, hurdle t z h q ≤ hurdle t z h r)
    (π : Policy (State I) (Action I) Bool) :
    total (joint t p) (feedback (policy q)) h z ≤ total (joint t p) π h z := by
  have h₁ := history_floor t p hd hs hp z h _ hq π h le_rfl [] z
  have hh₁ : 0 < (h:ℝ) := by positivity
  have hz : charge t z z.2 = 0 := by simp [charge, friction_self]
  rw [hz, sub_zero, ← mul_add] at h₁
  apply le_trans _ (le_of_mul_le_mul_left h₁ hh₁)
  cases h with
  | zero => omega
  | succ n =>
    have hr (x : Holdings I) : reserve t p x = 0 := by simp [reserve, potential, hp]
    rw [total, fixed_bill t p hd _ _ _ _ [], sensor_bill, hr, hr, hurdle, Nat.cast_succ]
    exact le_of_eq (by ring)

end

end FilterActions.PortfolioFinite
