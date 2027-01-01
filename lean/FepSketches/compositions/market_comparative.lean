module
public import FepSketches.compositions.market_sensor

@[expose] public section

/-!
# Comparative statics for endogenous information purchases

The optimizer can change its entire history of controls when prices change.
Lower bounds transfer using a bias function, without equating distributions
across two different policies. The joint concavity parameters are the risk
weight and the total coefficient of absolute exposure (weight times fee).
-/

namespace FEPComposed.MarketComparative

open FEPComposed.AverageControl FEPComposed.MarketSensor FEPComposed.MarketHedge
open FEPComposed.DiscountedControl (feedback)
open FEPComposed.ContinuousGate

noncomputable section

theorem compare {f w a C : ℝ} (hf : 0 ≤ f) (hw : 0 ≤ w) (v : State → ℝ)
    (hv : ∀ b, v b ≤ C) (ha : ∀ b u, a + v b ≤ step (reduced f w) v b u) :
    a ≤ value f w := by
  obtain ⟨h,k,S⟩ := solved f w hf hw
  let b := SensorLimit.center
  apply le_of_tendsto_of_tendsto' (affine_limit a (v b - C)) (optimal_average S b)
  intro n
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  rw [← add_sub_assoc]
  exact lower (reduced f w) a C v hv ha (feedback k) n b

theorem shift {f g w z a : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) (hw : 0 ≤ w) (hz : 0 ≤ z)
    (h : ∀ b : State, w * net f (mass b) - z * net g (mass b) ≤ a) :
    value f w - value g z ≤ a := by
  obtain ⟨v,k,S⟩ := solved f w hf hw
  obtain ⟨C,hC⟩ := S.bounded
  rw [sub_le_comm]
  apply compare hg hz v (fun b ↦ (abs_le.mp (hC b)).2)
  intro b u
  have hh := S.optimal b u
  simp only [step,expect,reduced,MarketControl.reduced] at hh ⊢
  linarith only [hh,h b]

theorem fee_mono (f g w : ℝ) (hf : 0 ≤ f) (hfg : f ≤ g) (hw : 0 ≤ w) :
    value f w ≤ value g w := by
  apply sub_nonpos.mp
  exact shift hf (hf.trans hfg) hw hw fun b ↦
    sub_nonpos.mpr (mul_le_mul_of_nonneg_left (net_fee_mono f g (mass b) hf hfg) hw)

theorem fee_bound (f g w : ℝ) (hf : 0 ≤ f) (hg : 0 ≤ g) (hw : 0 ≤ w) :
    |value f w - value g w| ≤ w * |f - g| / 2 := by
  have h (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      value x w - value y w ≤ w * |x - y| / 2 := by
    apply shift hx hy hw hw
    intro b
    rw [← mul_sub, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      (net_fee_lipschitz x y _ hx hy (mass_mem b))) hw
  rw [abs_sub_le_iff]
  exact ⟨h f g hf hg, by rw [abs_sub_comm f g]; exact h g f hg hf⟩

theorem weight_bounds (f w z : ℝ) (hf : 0 ≤ f) (hw : 0 ≤ w) (hwz : w ≤ z) :
    value f z ≤ value f w ∧ value f w - value f z ≤ (z-w)/4 := by
  have hz := hw.trans hwz
  constructor
  · apply sub_nonpos.mp
    apply shift hf hf hz hw
    intro b
    rw [← sub_mul,net_eq f _ hf]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hwz) (neg_nonpos.mpr (sq_nonneg _))
  apply shift hf hf hw hz
  intro b
  have h := position_bound f _ hf (mass_mem b)
  have hs : position f (mass b) ^ 2 ≤ (1/2:ℝ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [net_eq f _ hf]
  linarith only [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hwz)]

theorem mix (f g j w z t : ℝ) (hf : 0 ≤ f) (hg : 0 ≤ g) (hj : 0 ≤ j)
    (hw : 0 ≤ w) (hz : 0 ≤ z) (ht : 0 ≤ t) (hu : t ≤ 1)
    (rate : ((1-t)*w+t*z)*j = (1-t)*(w*f)+t*(z*g)) :
    (1-t)*value f w + t*value g z ≤ value j ((1-t)*w+t*z) := by
  have hp := sub_nonneg.mpr hu
  obtain ⟨v,k,S⟩ := solved f w hf hw
  obtain ⟨h,l,T⟩ := solved g z hg hz
  obtain ⟨C,hC⟩ := S.bounded
  obtain ⟨D,hD⟩ := T.bounded
  apply compare hj (add_nonneg (mul_nonneg hp hw) (mul_nonneg ht hz))
    (fun b ↦ (1-t)*v b + t*h b) (C := (1-t)*C + t*D)
  · exact fun b ↦ add_le_add (mul_le_mul_of_nonneg_left (abs_le.mp (hC b)).2 hp)
      (mul_le_mul_of_nonneg_left (abs_le.mp (hD b)).2 ht)
  intro b u
  let q := position j (mass b)
  have hs := (transfer f w hf hw S).optimal b (u,q)
  have ht' := (transfer g z hg hz T).optimal b (u,q)
  change _ ≤ step (joint j ((1-t)*w+t*z)) (fun c ↦ (1-t)*v c+t*h c) b (u,q)
  apply le_trans _ (le_of_eq (a := (1-t)*step (joint f w) v b (u,q) +
      t*step (joint g z) h b (u,q)) ?_)
  · linarith only [mul_le_mul_of_nonneg_left hs hp, mul_le_mul_of_nonneg_left ht' ht]
  simp only [step,expect,joint,MarketControl.joint,loss,Fintype.sum_bool]
  linarith only [congrArg (fun a : ℝ ↦ a * |q|) rate]

theorem fee_concave (f g w t : ℝ) (hf : 0 ≤ f) (hg : 0 ≤ g) (hw : 0 ≤ w)
    (ht : 0 ≤ t) (hu : t ≤ 1) :
    (1-t)*value f w + t*value g w ≤ value ((1-t)*f+t*g) w := by
  have h := mix f g ((1-t)*f+t*g) w w t hf hg
    (add_nonneg (mul_nonneg (sub_nonneg.mpr hu) hf) (mul_nonneg ht hg))
    hw hw ht hu (by ring)
  rwa [show (1-t)*w+t*w = w by ring] at h

theorem weight_concave (f w z t : ℝ) (hf : 0 ≤ f) (hw : 0 ≤ w) (hz : 0 ≤ z)
    (ht : 0 ≤ t) (hu : t ≤ 1) :
    (1-t)*value f w + t*value f z ≤ value f ((1-t)*w+t*z) :=
  mix f f f w z t hf hf hf hw hz ht hu (by ring)

end

end FEPComposed.MarketComparative
