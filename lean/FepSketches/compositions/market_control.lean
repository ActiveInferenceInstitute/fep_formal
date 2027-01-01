module
public import FepSketches.compositions.market_hedge
public import FepSketches.compositions.average_limit

@[expose] public section

/-!
# Add a round-trip exposure to a belief controller

An actuator may change the next report law and the next belief. The exposure
is settled separately and the controller observes only the declared reports.
The decision space for exposure is the entire real line. Its elimination
leaves the original action space and history-dependent comparison class.
-/

namespace FEPComposed.MarketControl

open FEPComposed.MarketHedge FEPComposed.AverageControl
open FEPComposed.DiscountedControl (Model Policy feedback Q backup rollout)
open Filter
open scoped Topology

noncomputable section

variable {B U Y : Type*} [Fintype Y] (M : Model B U Y) (x : B → ℝ) (f w : ℝ)

def reduced : Model B U Y :=
  {M with stage := fun b u ↦ M.stage b u + w * net f (x b)}

def joint : Model B (U × ℝ) Y where
  observation b a := M.observation b a.1
  update b a := M.update b a.1
  stage b a := M.stage b a.1 + w * loss f (x b) a.2
  discount := M.discount
  nonneg := M.nonneg
  lt_one := M.lt_one

def pair (k : B → U) (b : B) := (k b, position f (x b))

theorem backup_eq (b : B) (u : U) (t : Y → ℝ) :
    backup (joint M x f w) b (u,position f (x b)) t =
      backup (reduced M x f w) b u t := rfl

theorem step_gap (h : B → ℝ) (b : B) (a : U × ℝ) :
    step (joint M x f w) h b a =
    step (reduced M x f w) h b a.1 + w * (loss f (x b) a.2 - net f (x b)) := by
  simp only [step,expect,joint,reduced]
  ring

theorem discounted_gap (h : B → ℝ) (b : B) (a : U × ℝ) :
    Q (joint M x f w) h b a =
    Q (reduced M x f w) h b a.1 + w * (loss f (x b) a.2 - net f (x b)) := by
  simp only [Q,backup,joint,reduced]
  ring

theorem stationary_total (k : B → U) (b : B) (n : ℕ) :
    total (joint M x f w) (feedback (pair x f k)) n b =
      total (reduced M x f w) (feedback k) n b := by
  suffices ∀ h j,
      bill (joint M x f w) (joint M x f w).stage (feedback (pair x f k)) 0 n h b =
      bill (reduced M x f w) (reduced M x f w).stage (feedback k) 0 n j b from this [] []
  intro h j
  induction n generalizing b h j with
  | zero => rfl
  | succ n ih =>
    rw [bill,bill]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl ?_)
    intro y _
    exact congrArg (fun t ↦ M.observation b (k b) y * t) (ih _ _ _)

theorem stationary_rollout (k : B → U) (v : B → ℝ) (b : B) (n : ℕ) :
    rollout (joint M x f w) (feedback (pair x f k)) v n [] b =
      rollout (reduced M x f w) (feedback k) v n [] b := by
  suffices ∀ h j, rollout (joint M x f w) (feedback (pair x f k)) v n h b =
      rollout (reduced M x f w) (feedback k) v n j b from this [] []
  intro h j
  induction n generalizing b h j with
  | zero => rfl
  | succ n ih =>
    rw [rollout,rollout]
    simp only [feedback,pair,backup_eq]
    congr 1
    funext y
    exact ih _ _ _

variable (hf : 0 ≤ f) (hw : 0 ≤ w)

include hf hw

theorem action_gap {g : ℝ} {h : B → ℝ} {k : B → U}
    (S : Solution (reduced M x f w) g h k) (b : B) (a : U × ℝ) :
    w * (a.2 - position f (x b))^2 ≤ gap (joint M x f w) g h b a := by
  rw [gap,step_gap]
  linarith only [S.optimal b a.1, mul_le_mul_of_nonneg_left (strong_gap f (x b) a.2 hf) hw]

theorem transfer {g : ℝ} {h : B → ℝ} {k : B → U}
    (S : Solution (reduced M x f w) g h k) :
    Solution (joint M x f w) g h (pair x f k) := by
  refine ⟨S.bounded,?_,fun b ↦ S.achieves b⟩
  intro b a
  exact sub_nonneg.mp ((mul_nonneg hw (sq_nonneg _)).trans (action_gap M x f w hf hw S b a))

theorem optimal_action {g : ℝ} {h : B → ℝ} {k : B → U}
    (S : Solution (reduced M x f w) g h k) (b : B) (a : U × ℝ) :
    step (joint M x f w) h b a = g + h b ↔
      step (reduced M x f w) h b a.1 = g + h b ∧ (w = 0 ∨ a.2 = position f (x b)) := by
  rw [step_gap]
  have hp := mul_nonneg hw (sub_nonneg.mpr (minimum f (x b) a.2 hf))
  constructor
  · intro he
    have hz : w * (loss f (x b) a.2 - net f (x b)) = 0 := by linarith only [S.optimal b a.1, hp, he]
    refine ⟨by linarith only [he,hz], ?_⟩
    rw [mul_eq_zero, sub_eq_zero, MarketHedge.unique f _ _ hf] at hz
    exact hz
  rintro ⟨ha,hz⟩
  rcases hz with hz | hz
  · rw [ha,hz,zero_mul,add_zero]
  rw [ha,hz,net,sub_self,mul_zero,add_zero]

/-- Cumulative sizing error is paid on every report branch, up to the
bounded initial and terminal values of the bias. -/
theorem sizing_bill {g : ℝ} {h : B → ℝ} {k : B → U}
    (S : Solution (reduced M x f w) g h k) (π : Policy B (U × ℝ) Y)
    (n : ℕ) (b : B) (C : ℝ) (hc : ∀ b, h b ≤ C) :
    n*g + h b - C + bill (joint M x f w)
      (fun c a ↦ w * (a.2 - position f (x c))^2) π 0 n [] b ≤
        total (joint M x f w) π n b := by
  let J := joint M x f w
  have ha := bill_mono J J.stage J.stage π h (fun _ ↦ C) (fun _ _ ↦ le_rfl) hc n [] b
  rw [bill_shift,telescope J g] at ha
  have hb := bill_mono J (fun c a ↦ w * (a.2 - position f (x c))^2) (gap J g h) π 0 0
    (fun j c ↦ action_gap M x f w hf hw S c (π j c)) (fun _ ↦ le_rfl) n [] b
  unfold total
  change _ ≤ bill J J.stage π 0 n [] b
  linarith only [ha,hb]

variable [TopologicalSpace B] [TopologicalSpace U] [CompactSpace U] [Nonempty U]
    (R : CompactControl.Regular (reduced M x f w))

theorem finite_lower (π : Policy B (U × ℝ) Y) (v : C(B, ℝ)) (n : ℕ)
    (h : List (B × (U × ℝ) × Y)) (b : B) :
    (CompactControl.bellman (reduced M x f w) R)^[n] v b ≤
      rollout (joint M x f w) π v n h b := by
  induction n generalizing h b with
  | zero => exact le_rfl
  | succ n ih =>
    let a := π h b
    let V := (CompactControl.bellman (reduced M x f w) R)^[n] v
    rw [Function.iterate_succ_apply',rollout]
    apply (CompactControl.bellman_le _ R V b a.1).trans
    apply le_trans (b := Q (joint M x f w) V b a)
    · rw [discounted_gap]
      exact le_add_of_nonneg_right (mul_nonneg hw (sub_nonneg.mpr (minimum _ _ _ hf)))
    exact sub_nonpos.mp ((DiscountedControl.backup_sub_le (joint M x f w) b a _ _ 0
      (fun y ↦ sub_nonpos.mpr (ih (h ++ [(b,a,y)]) (M.update b a.1 y)))).trans_eq
      (mul_zero _))

variable [CompactSpace B]

theorem discounted_lower (π : Policy B (U × ℝ) Y) (b : B)
    (r : ℝ) (hr : r < CompactControl.value (reduced M x f w) R b) :
    ∀ᶠ n : ℕ in atTop, r < rollout (joint M x f w) π 0 n [] b := by
  have ht := (continuous_eval_const b).continuousAt.tendsto.comp
    (CompactControl.iterate_tendsto _ R 0)
  filter_upwards [ht.eventually (lt_mem_nhds hr)] with n hn
  exact hn.trans_le (finite_lower M x f w hf hw R π 0 n [] b)

omit hf hw in
theorem discounted_attains (b : B) :
    Tendsto (fun n ↦ rollout (joint M x f w)
      (feedback (pair x f (CompactControl.stationary (reduced M x f w) R))) 0 n [] b)
      atTop (𝓝 (CompactControl.value (reduced M x f w) R b)) := by
  simp only [stationary_rollout]
  exact CompactControl.stationary_tendsto _ R b

end

end FEPComposed.MarketControl
