import PriceCutoff

/-!
# Transferring optimality across round-trip fees

The report sign has constant expected agreement with the next hidden
regime. This gives an expected lower bound on the increase in optimized
loss when fees rise. Adding the current fee difference to a bias function
then transfers a lower bound to every adaptive control policy.
-/

namespace FilterActions.MarketLight

open FEPComposed FEPComposed.AverageControl FEPComposed.ContinuousGate
open FEPComposed.MarketSensor FEPComposed.MarketHedge
open FEPComposed.NonlinearSensor FEPComposed.NonlinearAverage
open FEPComposed.DiscountedControl (feedback)
open Filter
open Finset hiding expect
open scoped Topology

noncomputable section

def target (f w : ℝ) : ℝ := gain - w*(1/4-f/2)^2

def score (y : Bool) (x : ℝ) : ℝ := if y then x-1/2 else 1/2-x

/-- Reporting accuracy fixes the expected signed posterior displacement,
regardless of the prior or the chosen actuator. -/
theorem calibration (b : State) (u : Intensity) :
    ∑ y, plant.observation b u y * score y (mass (plant.update b u y)) = 1/4 := by
  have h (y : Bool) : plant.observation b u y * mass (plant.update b u y) =
      signal b u * sensor true y := by
    rw [mul_comm]
    have he := BeliefPOMDP.reconstruction (system 0 le_rfl zero_lt_one) b u y true
    rw [prediction_true] at he
    exact he
  have ho := (plant.observation b u).sum_one
  have ht : plant.observation b u true = response b u :=
    report_true 0 le_rfl zero_lt_one b u
  rw [Fintype.sum_bool] at ho ⊢
  simp only [score, ite_true, Bool.false_eq_true, ite_false, mul_sub, h]
  have hp : sensor true true = 3/4 := rfl
  have hn : sensor true false = 1/4 := rfl
  rw [hp,hn]
  unfold response at ht
  linarith only [ht,ho]

theorem affine_score (b : State) (u : Intensity) (a c : ℝ) :
    ∑ y, plant.observation b u y * (a * score y (mass (plant.update b u y)) + c) =
      a * (1/4) + c := by
  simp_rw [mul_add, mul_left_comm (plant.observation b u _) a]
  rw [sum_add_distrib, ← mul_sum, ← sum_mul, calibration, (plant.observation b u).sum_one,
    one_mul]

/-- The correction for the no-trade interval increases with the fee. -/
theorem split_net (f x : ℝ) (hf : 0 ≤ f) :
    net f x = -(|2*x-1|-f)^2/4 + (max 0 (f-|2*x-1|))^2/4 := by
  rw [net_formula f x hf]
  rcases le_total f |2*x-1| with h|h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring

theorem signed_increment (f g : ℝ) (hf : 0 ≤ f) (hfg : f ≤ g) (x : ℝ) (y : Bool) :
    (g-f)*score y x + (f^2-g^2)/4 ≤ net g x - net f x := by
  have hm : score y x ≤ |2*x-1|/2 := by
    unfold score
    split <;> linarith only [le_abs_self (2*x-1),neg_le_abs (2*x-1)]
  have hc := pow_le_pow_left₀ (le_max_left (0:ℝ) (f-|2*x-1|))
    (max_le_max le_rfl (sub_le_sub_right hfg |2*x-1|)) 2
  rw [split_net g x (hf.trans hfg),split_net f x hf]
  linarith only [hc,mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hfg)]

def increase (f g w : ℝ) (b : State) : ℝ := w * (net g (mass b) - net f (mass b))

theorem expected_increment (f g w : ℝ) (hf : 0 ≤ f) (hfg : f ≤ g) (hw : 0 ≤ w)
    (b : State) (u : Intensity) :
    w*((g/4-g^2/4)-(f/4-f^2/4)) ≤ expect plant (increase f g w) b u := by
  rw [show (g/4-g^2/4)-(f/4-f^2/4) = (g-f)*(1/4) + (f^2-g^2)/4 by ring,
    ← affine_score b u, mul_sum, expect]
  apply sum_le_sum
  intro y _
  rw [mul_left_comm, increase]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (signed_increment _ _ hf hfg _ y) hw)
    ((plant.observation b u).nonneg y)

theorem fee_increment (f g w : ℝ) (hf : 0 ≤ f) (hfg : f ≤ g) (hw : 0 ≤ w) :
    value f w + w*((g/4-g^2/4)-(f/4-f^2/4)) ≤ value g w := by
  obtain ⟨v,k,S⟩ := solved f w hf hw
  obtain ⟨C,hC⟩ := S.bounded
  apply MarketComparative.compare (hf.trans hfg) hw (fun b ↦ v b + increase f g w b)
    (C := C + w*(|g-f|/2))
  · intro b
    apply add_le_add (abs_le.mp (hC b)).2
    exact mul_le_mul_of_nonneg_left (abs_le.mp
      (net_fee_lipschitz g f _ (hf.trans hfg) hf (mass_mem b))).2 hw
  intro b u
  have hs := S.optimal b u
  have ht := expected_increment f g w hf hfg hw b u
  have he : step (reduced g w) (fun c ↦ v c + increase f g w c) b u =
      step (reduced f w) v b u + increase f g w b + expect plant (increase f g w) b u := by
    simp only [step,expect,mul_add,sum_add_distrib,reduced,MarketControl.reduced,increase]
    ring
  rw [he]
  linarith only [hs,ht]

theorem from_zero (f w : ℝ) (hf : 0 ≤ f) (hw : 0 ≤ w) :
    value 0 w + w*(f/4-f^2/4) ≤ value f w := by
  simpa using fee_increment 0 f w le_rfl hf hw

theorem trial_position (f x : ℝ) (hf : 0 ≤ f) (hcap : f ≤ 1/2) (y : Bool) :
    let r := 1/4-f/2
    net f x ≤ (-2*r)*score y x + (r^2 + f*r) := by
  have hp : 0 ≤ 1/4-f/2 := by linarith
  cases y
  · apply (minimum f x (-(1/4-f/2)) hf).trans_eq
    rw [loss, abs_neg, abs_of_nonneg hp]
    simp only [score, Bool.false_eq_true, ite_false]
    ring
  · apply (minimum f x (1/4-f/2) hf).trans_eq
    rw [loss, abs_of_nonneg hp]
    simp only [score, ite_true]
    ring

def entry (f w : ℝ) (b : State) := w * net f (mass b)

theorem expected_entry (f w : ℝ) (hf : 0 ≤ f) (hcap : f ≤ 1/2) (hw : 0 ≤ w)
    (b : State) (u : Intensity) :
    expect plant (entry f w) b u ≤ -w*(1/4-f/2)^2 := by
  let r := 1/4-f/2
  rw [show -w*(1/4-f/2)^2 = w*((-2*r)*(1/4)+(r^2+f*r)) by unfold r; ring,
    ← affine_score b u, mul_sum, expect]
  apply sum_le_sum
  intro y _
  rw [mul_left_comm w, entry]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (trial_position _ _ hf hcap y) hw) ((plant.observation b u).nonneg y)

theorem position_slack (f : ℝ) (hf : 0 ≤ f) (hcap : f ≤ 1/2) (b : State) :
    (position f (mass b))^2 ≤ (1/4-f/2)^2 + 3/4 * band b := by
  obtain ⟨hd,hu⟩ := band_bounds b
  have hp : |position f (mass b)| ≤ 1/4 - f/2 + band b := by
    rw [position_abs _ _ hf, div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    apply max_le
    · linarith only [hd,hcap]
    rw [mass, show 2*b.val true - 1 = 2*(b.val true - 1/2) by ring, abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    unfold band
    linarith only [le_max_right (0:ℝ) (|b.val true - 1/2| - 1/4)]
  have hs := pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [sq_abs] at hs
  linarith only [hs,mul_le_mul_of_nonneg_left hu hd,mul_nonneg hf hd]

theorem entry_floor (f w : ℝ) (hf : 0 ≤ f) (hw : 0 ≤ w) (b : State) :
    -w/4 ≤ entry f w b := by
  have ha := pow_le_pow_left₀ (abs_nonneg _) (position_bound _ _ hf (mass_mem b)) 2
  rw [sq_abs] at ha
  rw [entry, net_eq f _ hf]
  linarith only [mul_le_mul_of_nonneg_left ha hw]

/-- The current holding cost need not be close to its asymptotic mean.
Its expectation at the next decision is bounded by the signed trial. -/
theorem myopic_upper (f w : ℝ) (hf : 0 ≤ f) (hcap : f ≤ 1/2) (hw : 0 ≤ w)
    (n : ℕ) (b : State) :
    total (reduced f w) (feedback myopic) n b ≤
      n*target f w + (entry f w b + potential b + w/4) := by
  let v := fun c ↦ entry f w c + potential c
  have hv (c : State) : -w/4 ≤ v c :=
    (entry_floor f w hf hw c).trans (le_add_of_nonneg_right (potential_bounds c).1)
  have hs (c : State) : step (reduced f w) v c (myopic c) ≤ target f w + v c := by
    have he : step (reduced f w) v c (myopic c) = step plant potential c (myopic c) +
        entry f w c + expect plant (entry f w) c (myopic c) := by
      simp only [step,expect,v,entry,reduced,MarketControl.reduced,mul_add,sum_add_distrib]
      ring
    rw [he,target]
    unfold v
    linarith only [drift c,expected_entry f w hf hcap hw c (myopic c)]
  exact (upper (reduced f w) (target f w) (-w/4) v hv (feedback myopic)
    (fun _ c ↦ hs c) n b).trans_eq (by unfold v; ring)

theorem myopic_lower (f w : ℝ) (hf : 0 ≤ f) (hcap : f ≤ 1/2) (hw : 0 ≤ w)
    (n : ℕ) (b : State) :
    n*target f w + (-w*band b) ≤ total (reduced f w) (feedback myopic) n b := by
  let M := reduced f w
  let π := feedback (Y := Bool) myopic
  let v := fun c : State ↦ -w * band c
  have hs (c : State) : target f w + v c ≤ step M v c (myopic c) := by
    have he : expect M v c (myopic c) = -w * (3/20 * band c) := by
      rw [← band_decay, expect, expect, mul_sum]
      exact Finset.sum_congr rfl (fun _ _ ↦ mul_left_comm _ _ _)
    rw [step, he,target]
    change gain - w*(1/4-f/2)^2 + -w * band c ≤
      plant.stage c (myopic c) + w * net f (mass c) + _
    rw [net_eq _ _ hf]
    linarith only [floor_cost c (myopic c),
      mul_le_mul_of_nonneg_left (position_slack f hf hcap c) hw,
      mul_nonneg hw (band_bounds c).1]
  have hv (c : State) : v c ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw) (band_bounds _).1
  have ha := bill_mono M M.stage M.stage π v 0 (fun _ _ ↦ le_rfl) hv n [] b
  rw [telescope M (target f w)] at ha
  have ht := bill_mono M 0 (gap M (target f w) v) π 0 0
    (fun _ c ↦ sub_nonneg.mpr (hs c)) (fun _ ↦ le_rfl) n [] b
  rw [bill_zero] at ht
  change n*target f w + v b ≤ bill M M.stage π 0 n [] b
  linarith only [ht,ha]

theorem myopic_limit (f w : ℝ) (hf : 0 ≤ f) (hcap : f ≤ 1/2) (hw : 0 ≤ w) (b : State) :
    Tendsto (average (reduced f w) (feedback myopic) b) atTop (𝓝 (target f w)) :=
  limit_of_bounds _ _ _ _ _ _ (fun n ↦ myopic_lower f w hf hcap hw n b)
    (fun n ↦ myopic_upper f w hf hcap hw n b)

theorem paired_limit (f w : ℝ) (hf : 0 ≤ f) (hcap : f ≤ 1/2) (hw : 0 ≤ w) (b : State) :
    Tendsto (average (joint f w) (feedback (paired f myopic)) b) atTop (𝓝 (target f w)) := by
  have he : average (joint f w) (feedback (paired f myopic)) b =
      average (reduced f w) (feedback myopic) b := by
    funext n
    exact congrArg (fun t : ℝ ↦ t/n) (MarketControl.stationary_total plant mass f w myopic b n)
  rw [he]
  exact myopic_limit f w hf hcap hw b

theorem ceiling (f w : ℝ) (hf : 0 ≤ f) (hcap : f ≤ 1/2) (hw : 0 ≤ w) :
    value f w ≤ target f w := by
  obtain ⟨_,_,S⟩ := solved f w hf hw
  exact gain_le_limit S _ SensorLimit.center _ (myopic_limit _ _ hf hcap hw _)

theorem inheritance (f g w : ℝ) (hf : 0 ≤ f) (hfg : f ≤ g) (hcap : g ≤ 1/2)
    (hw : 0 ≤ w) (h : value f w = target f w) : value g w = target g w := by
  refine le_antisymm (ceiling g w (hf.trans hfg) hcap hw) ?_
  have hi := fee_increment f g w hf hfg hw
  rw [h, target] at hi
  unfold target
  linarith only [hi]

/-- A supporting bias from the original zero-fee problem suffices at
every fee through one half. No numerical approximation to the cutoff
is needed. -/
theorem value_critical (f w : ℝ) (hf : 0 ≤ f) (hcap : f ≤ 1/2) (hw : 0 ≤ w)
    (hl : w ≤ PriceCutoff.criticalPrice) : value f w = target f w := by
  apply inheritance 0 f w le_rfl hf hcap hw
  refine le_antisymm (ceiling 0 w le_rfl (by norm_num) hw) ?_
  obtain ⟨v,k,S⟩ := PriceCutoff.solved w hw
  obtain ⟨C,hC⟩ := S.bounded
  apply MarketComparative.compare le_rfl hw v (C := C) (fun b ↦ (abs_le.mp (hC b)).2)
  intro b u
  have ht := S.optimal b u
  rw [(PriceCutoff.phase w hw).mpr hl] at ht
  change gain + w*(3/16) + v b ≤
    plant.stage b u + w*(mass b * (1-mass b)) + expect plant v b u at ht
  change target 0 w + v b ≤ plant.stage b u + w*net 0 (mass b) + expect plant v b u
  rw [target, net_zero]
  linarith only [ht]

theorem value_light (f w : ℝ) (hf : 0 ≤ f) (hcap : f ≤ 1/2) (hw : 0 ≤ w)
    (hl : w ≤ PriceBounds.price (3/10)) : value f w = target f w := by
  apply value_critical f w hf hcap hw
  exact hl.trans ((PriceBounds.price_decreases.antitoneOn (by norm_num) (by norm_num)
    (by norm_num : (7/26:ℝ) ≤ 3/10)).trans (PriceCutoff.reachable_price PriceCutoff.solved))

/-- The paired policy attains the lower bound against arbitrary
history-dependent choices of actuator and signed exposure. -/
theorem optimal (f w : ℝ) (hf : 0 ≤ f) (hcap : f ≤ 1/2) (hw : 0 ≤ w)
    (hl : w ≤ PriceCutoff.criticalPrice) (b : State) :
    Tendsto (average (joint f w) (feedback (paired f myopic)) b) atTop (𝓝 (target f w)) ∧
    ∀ r < target f w, ∀ᶠ n : ℕ in atTop, ∀ π, r < average (joint f w) π b n := by
  refine ⟨paired_limit f w hf hcap hw b, ?_⟩
  obtain ⟨v,k,S⟩ := solved f w hf hw
  rw [← value_critical f w hf hcap hw hl]
  exact all_histories (transfer f w hf hw S) b

end

end FilterActions.MarketLight
