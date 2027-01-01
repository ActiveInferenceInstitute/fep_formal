import FepSketches.composed

/-!
# When can a prediction charge reverse the optimal actuator?

Here one unit of latent prediction variance is charged at each date in
addition to EFE. The posterior risk at the next decision is determined by
the current actuator. A policy which always shifts probability toward the
more likely state then has a strictly better average bound than the policy
that minimizes uncharged EFE.
-/

namespace FilterActions.ForecastChoice

open FEP FEPComposed FEPComposed.NonlinearSensor FEPComposed.NonlinearAverage
open FEPComposed.BeliefPOMDP FEPComposed.AverageControl FEPComposed.ContinuousGate
open FEPComposed.DiscountedControl (Model Policy feedback)
open Filter
open scoped Topology

noncomputable section

abbrev State := Belief Bool

def variance (b : State) : ℝ := b.val true * (1 - b.val true)

def charged (w : ℝ) : Model State Intensity Bool :=
  {plant with stage := fun b u ↦ plant.stage b u + w * variance b}

def push (b : State) : Intensity :=
  if b.val true ≤ 1/2 then ⟨0, le_rfl, zero_le_one⟩ else ⟨1, zero_le_one, le_rfl⟩

theorem push_far (b : State) : 1/10 ≤ |signal b (push b) - 1/2| := by
  unfold push signal
  split <;> simp only
  · rw [abs_of_nonpos (by linarith)]
    linarith
  rw [abs_of_nonneg (by linarith)]
  linarith

def info (z : ℝ) : ℝ :=
  ((1+z) * Real.log (1+z) + (1-z) * Real.log (1-z)) / 2

def slope (z : ℝ) : ℝ := (Real.log (1+z) - Real.log (1-z))/2

theorem from_zero (f g : ℝ → ℝ) (hz : f 0 = 0)
    (hd : ∀ z ∈ Set.Ico (0:ℝ) 1, HasDerivAt f (g z) z)
    (hp : ∀ z ∈ Set.Ico (0:ℝ) 1, 0 ≤ g z)
    (z : ℝ) (h : z ∈ Set.Ico (0:ℝ) 1) : 0 ≤ f z := by
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico (0:ℝ) 1)
    (f := f) (f' := g) (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ hp x (interior_subset hx))
  exact hz.symm.trans_le (hm ⟨le_rfl,zero_lt_one⟩ h h.1)

theorem info_deriv (z : ℝ) (h : z ∈ Set.Ico (0:ℝ) 1) :
    HasDerivAt info (slope z) z := by
  have a := (hasDerivAt_id' z).const_add 1
  have b := (hasDerivAt_id' z).const_sub 1
  have hp : 0 < 1+z := by linarith [h.1]
  have hn : 0 < 1-z := by linarith [h.2]
  convert ((a.mul (a.log hp.ne')).add (b.mul (b.log hn.ne'))).div_const 2 using 1 <;> try rfl
  unfold slope
  field_simp
  ring

theorem slope_deriv (z : ℝ) (h : z ∈ Set.Ico (0:ℝ) 1) :
    HasDerivAt slope (1/(1-z^2)) z := by
  have a := (hasDerivAt_id' z).const_add 1
  have b := (hasDerivAt_id' z).const_sub 1
  have hp : 0 < 1+z := by linarith [h.1]
  have hn : 0 < 1-z := by linarith [h.2]
  convert ((a.log hp.ne').sub (b.log hn.ne')).div_const 2 using 1 <;> try rfl
  rw [show 1-z^2 = (1+z)*(1-z) by ring]
  field_simp
  ring

theorem denom (z : ℝ) (h : z ∈ Set.Ico (0:ℝ) 1) : 0 < 1-z^2 := by
  nlinarith [h.1,h.2]

theorem slope_lower (z : ℝ) (h : z ∈ Set.Ico (0:ℝ) 1) : z ≤ slope z := by
  apply sub_nonneg.mp
  apply from_zero (fun x ↦ slope x - x) (fun x ↦ 1/(1-x^2)-1)
    (by simp [slope]) (fun x hx ↦ (slope_deriv x hx).sub (hasDerivAt_id' x)) _ z h
  intro x hx
  rw [sub_nonneg, le_div_iff₀ (denom x hx)]
  nlinarith [sq_nonneg x]

theorem slope_upper (z : ℝ) (h : z ∈ Set.Ico (0:ℝ) 1) :
    slope z ≤ z/(1-z^2) := by
  apply sub_nonneg.mp
  apply from_zero (fun x ↦ x/(1-x^2)-slope x)
    (fun x ↦ (1*(1-x^2) - x * -(2*x^1*1))/(1-x^2)^2-1/(1-x^2))
    (by simp [slope]) _ _ z h
  · intro x hx
    have a := hasDerivAt_id' x
    exact (a.div ((a.pow 2).const_sub 1) (denom x hx).ne').sub (slope_deriv x hx)
  intro x hx
  have hp := denom x hx
  field_simp
  nlinarith [sq_nonneg x]

theorem info_lower (z : ℝ) (h : z ∈ Set.Ico (0:ℝ) 1) : z^2/2 ≤ info z := by
  apply sub_nonneg.mp
  apply from_zero (fun x ↦ info x - x^2/2) (fun x ↦ slope x - x) (by simp [info])
    _ (fun x hx ↦ sub_nonneg.mpr (slope_lower x hx)) z h
  intro x hx
  convert (info_deriv x hx).sub (((hasDerivAt_id' x).pow 2).div_const 2) using 1
  ring

theorem info_upper (z : ℝ) (h : z ∈ Set.Ico (0:ℝ) 1) :
    info z ≤ z^2/(2*(1-z^2)) := by
  have hp := denom z h
  have hb : info z ≤ -(Real.log (1-z^2))/2 := by
    apply sub_nonneg.mp
    apply from_zero (fun x ↦ -Real.log (1-x^2)/2 - info x)
      (fun x ↦ x/(1-x^2) - slope x) (by simp [info])
      _ (fun x hx ↦ sub_nonneg.mpr (slope_upper x hx)) z h
    intro x hx
    convert ((((hasDerivAt_id' x).pow 2).const_sub 1).log (denom x hx).ne').neg.div_const 2
      |>.sub (info_deriv x hx) using 1
    simp only [Pi.pow_apply]
    ring
  apply hb.trans
  have hg := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hg
  have hh : (1-z^2)⁻¹-1 = z^2/(1-z^2) := by field_simp; ring
  rw [hh] at hg
  exact (div_le_div_of_nonneg_right hg (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by field_simp)

theorem stage_info (b : State) (u : Intensity) :
    plant.stage b u = gain + info |signal b u - 1/2| := by
  obtain ⟨lo,hi⟩ := response_bounds b u
  have ha : 0 < response b u := by linarith
  have hb : 0 < 1-response b u := by linarith
  rw [plant, stage_formula, gain, show signal b u - 1/2 = 2*response b u - 1 by unfold response; ring]
  have hp : 1+(2*response b u-1) = 2*response b u := by ring
  have hn : 1-(2*response b u-1) = 2*(1-response b u) := by ring
  have symm (x : ℝ) : info |x| = info x := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h]
    simp [info,sub_eq_add_neg,add_comm]
  rw [symm, info, hp, hn, Real.log_mul (by norm_num) ha.ne', Real.log_mul (by norm_num) hb.ne']
  unfold Real.negMulLog
  ring

theorem variance_identity (p : ℝ) (lo : 1/5 ≤ p) (hi : p ≤ 4/5) :
    let z := |p-1/2|
    (1/4+p/2) * (readout true p * (1-readout true p)) +
    (1-(1/4+p/2)) * (readout false p * (1-readout false p)) =
      3/16 - (9/16) * (z^2/(1-z^2)) := by
  have h₁ : 0 < 1+2*p := by linarith
  have h₂ : 0 < 3-2*p := by linarith
  dsimp only
  rw [sq_abs, show 1-(p-1/2)^2 = (1+2*p)*(3-2*p)/4 by ring]
  simp only [readout, Bool.false_eq_true, ite_true, ite_false]
  field_simp (disch := first | positivity | linarith)
  ring

theorem next_variance (b : State) (u : Intensity) :
    let z := |signal b u - 1/2|
    expect plant variance b u = 3/16 - (9/16)*(z^2/(1-z^2)) := by
  rw [expect, Fintype.sum_bool]
  simp only [plant,process,variance,report_true,report_false,bayes,response]
  exact variance_identity _ (signal_bounds b u).1 (signal_bounds b u).2

def relative (w : ℝ) (b : State) := w * variance b

def baseline (w : ℝ) := gain + w*(3/16)

theorem charge_identity (w : ℝ) (b : State) (u : Intensity) :
    let z := |signal b u - 1/2|
    step (charged w) (relative w) b u =
      baseline w + relative w b + (info z - (w*9/16)*(z^2/(1-z^2))) := by
  have ht : expect (charged w) (relative w) b u = w * expect plant variance b u := by
    rw [expect, expect, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  rw [step, ht, next_variance]
  change plant.stage b u + w * variance b + _ = _
  rw [stage_info]
  unfold baseline relative
  ring

theorem deviation (b : State) (u : Intensity) : |signal b u - 1/2| ≤ 3/10 := by
  rw [abs_le]
  constructor <;> linarith [(signal_bounds b u).1,(signal_bounds b u).2]

theorem ratio_floor (z : ℝ) (h : z ∈ Set.Ico (0:ℝ) 1) : z^2 ≤ z^2/(1-z^2) := by
  rw [le_div_iff₀ (denom z h)]
  nlinarith [sq_nonneg (z^2)]

theorem light (w z : ℝ) (hw : w ≤ 182/225) (hz : z ∈ Set.Icc (0:ℝ) (3/10)) :
    (w*9/16)*(z^2/(1-z^2)) ≤ info z := by
  have h : z ∈ Set.Ico (0:ℝ) 1 := ⟨hz.1,by linarith [hz.2]⟩
  apply le_trans _ (info_lower z h)
  rw [← mul_div_assoc, div_le_iff₀ (denom z h)]
  have hc : w*9/16 ≤ 1/2*(1-z^2) := by nlinarith [hz.1,hz.2]
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg z)]

theorem heavy (w z : ℝ) (hw : 1 ≤ w) (hz : z ∈ Set.Icc (1/10:ℝ) (3/10)) :
    info z - (w*9/16)*(z^2/(1-z^2)) ≤ -(1/1600) := by
  have h : z ∈ Set.Ico (0:ℝ) 1 := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hq := ratio_floor z h
  have hl : 1/100 ≤ z^2 := by nlinarith [hz.1]
  have he := info_upper z h
  rw [show z^2/(2*(1-z^2)) = (z^2/(1-z^2))/2 by have := denom z h; field_simp] at he
  linarith only [he, hq, hl, mul_le_mul_of_nonneg_right hw ((sq_nonneg z).trans hq)]

theorem var_bounds (b : State) : variance b ∈ Set.Icc (0:ℝ) (1/4) := by
  have hb : b.val true ∈ Set.Icc (0:ℝ) 1 := (law b).mass_mem_Icc true
  exact ⟨mul_nonneg hb.1 (sub_nonneg.mpr hb.2), by
    unfold variance
    nlinarith [sq_nonneg (b.val true - 1/2)]⟩

theorem light_floor (w : ℝ) (hw : w ≤ 182/225) (b : State) (u : Intensity) :
    baseline w + relative w b ≤ step (charged w) (relative w) b u := by
  rw [charge_identity]
  exact le_add_of_nonneg_right (sub_nonneg.mpr (light w _ hw ⟨abs_nonneg _, deviation b u⟩))

theorem heavy_ceiling (w : ℝ) (hw : 1 ≤ w) (b : State) :
    step (charged w) (relative w) b (push b) ≤ baseline w - 1/1600 + relative w b := by
  rw [charge_identity]
  linarith only [heavy w _ hw ⟨push_far b,deviation b (push b)⟩]

theorem push_bound (w : ℝ) (hw : 1 ≤ w) (n : ℕ) (b : State) :
    total (charged w) (feedback push) n b ≤ n*(baseline w - 1/1600) + relative w b := by
  have hv (c : State) : 0 ≤ relative w c :=
    mul_nonneg (by linarith) (var_bounds c).1
  simpa only [sub_zero] using upper (charged w) (baseline w - 1/1600) 0 (relative w)
    hv (feedback push) (fun _ c ↦ heavy_ceiling w hw c) n b

/-- The correction cancels in the long-run average of the original
feedback rule, including for large weights and arbitrary starting priors. -/
def trial (w k : ℝ) (b : State) := relative w b + k * band b

theorem trial_step (w k : ℝ) (b : State) :
    step (charged w) (trial w k) b (myopic b) =
      step (charged w) (relative w) b (myopic b) + k*(3/20 * band b) := by
  rw [step, step, ← band_decay]
  unfold expect trial
  simp only [mul_add, Finset.sum_add_distrib, add_assoc]
  rw [Finset.mul_sum]
  congr 1
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem myopic_residual (w : ℝ) (hw : 0 ≤ w) (b : State) :
    |gap (charged w) (baseline w) (relative w) b (myopic b)| ≤ (1+w)*band b/2 := by
  rw [gap, charge_identity, add_sub_cancel_left, displacement]
  let z := 2/5 * band b
  obtain ⟨h₁,h₂⟩ := band_bounds b
  have hz : z ∈ Set.Ico (0:ℝ) 1 := by unfold z; constructor <;> linarith
  have hs : z^2 ≤ band b/25 := by
    unfold z
    linarith only [mul_le_mul_of_nonneg_left h₂ h₁]
  have hb : z^2/(1-z^2) ≤ band b/2 := by
    rw [div_le_iff₀ (denom z hz)]
    nlinarith [mul_le_mul_of_nonneg_left hs h₁, mul_le_mul_of_nonneg_left h₂ h₁]
  have hf := info_upper z hz
  rw [show z^2/(2*(1-z^2)) = (z^2/(1-z^2))/2 by have := denom z hz; field_simp] at hf
  have hr := (sq_nonneg z).trans (ratio_floor z hz)
  rw [abs_le]
  constructor <;> linarith only [hf,hb,h₁,info_lower z hz,sq_nonneg z,
    mul_le_mul_of_nonneg_left hb hw, mul_nonneg hw hr, mul_nonneg hw h₁]

theorem myopic_ceiling (w : ℝ) (hw : 0 ≤ w) (b : State) :
    step (charged w) (trial w (1+w)) b (myopic b) ≤ baseline w + trial w (1+w) b := by
  have h := (abs_le.mp (myopic_residual w hw b)).2
  unfold gap at h
  rw [trial_step, trial]
  linarith only [h, mul_nonneg (show 0 ≤ 1+w by linarith) (band_bounds b).1]

theorem myopic_floor (w : ℝ) (hw : 0 ≤ w) (b : State) :
    baseline w + trial w (-(1+w)) b ≤ step (charged w) (trial w (-(1+w))) b (myopic b) := by
  have h := (abs_le.mp (myopic_residual w hw b)).1
  unfold gap at h
  rw [trial_step, trial]
  linarith only [h, mul_nonneg (show 0 ≤ 1+w by linarith) (band_bounds b).1]

theorem original_limit (w : ℝ) (hw : 0 ≤ w) (b : State) :
    Tendsto (average (charged w) (feedback myopic) b) atTop (𝓝 (baseline w)) := by
  let v := trial w (-(1+w))
  let M := charged w
  let π : Policy State Intensity Bool := feedback myopic
  have hp : 0 ≤ 1+w := by linarith
  have hv (c : State) : v c ≤ w/4 := by
    unfold v trial relative
    linarith only [mul_nonneg hp (band_bounds c).1,
      mul_le_mul_of_nonneg_left (var_bounds c).2 hw]
  apply limit_of_bounds M (baseline w) (v b - w/4) (trial w (1+w) b)
  · intro n
    have h := bill_mono M M.stage M.stage π v (fun _ ↦ w/4)
      (fun _ _ ↦ le_rfl) hv n [] b
    rw [bill_shift, telescope M (baseline w)] at h
    have h' := bill_mono M 0 (gap M (baseline w) v) π 0 0
      (fun _ c ↦ sub_nonneg.mpr (myopic_floor w hw c)) (fun _ ↦ le_rfl) n [] b
    rw [bill_zero] at h'
    change _ ≤ bill M M.stage π 0 n [] b
    linarith only [h,h']
  intro n
  have hk (c : State) : 0 ≤ trial w (1+w) c :=
    add_nonneg (mul_nonneg hw (var_bounds c).1) (mul_nonneg hp (band_bounds c).1)
  simpa only [sub_zero] using upper M (baseline w) 0 _ hk π
    (fun _ c ↦ myopic_ceiling w hw c) n b

theorem remains_optimal (w : ℝ) (hw : 0 ≤ w) (hl : w ≤ 182/225)
    (b : State) (r : ℝ) (hr : r < baseline w) :
    ∀ᶠ n : ℕ in atTop, ∀ π : Policy State Intensity Bool, r < average (charged w) π b n :=
  AverageControl.eventually_lower (charged w) (baseline w) (w*(1/4)) (relative w)
    (fun c ↦ mul_le_mul_of_nonneg_left (var_bounds c).2 hw) (light_floor w hl) b r hr

/-- A strict gap against the original control at all sufficiently long
horizons. No assumption that the alternative policy has a limiting cost. -/
theorem reversal (w : ℝ) (hw : 1 ≤ w) (b : State) (r : ℝ) (hr : r < 1/1600) :
    ∀ᶠ n : ℕ in atTop, average (charged w) (feedback push) b n + r <
      average (charged w) (feedback myopic) b n := by
  have ha := (original_limit w (by linarith) b).sub
    (affine_limit (baseline w - 1/1600) (relative w b))
  filter_upwards [ha.eventually (lt_mem_nhds
    (show r < baseline w - (baseline w - 1/1600) by linarith))] with n hn
  have hk := div_le_div_of_nonneg_right (push_bound w hw n b) (Nat.cast_nonneg n)
  unfold average at *
  linarith only [hn,hk]

theorem optimal_gain_bound (w : ℝ) (hw : 1 ≤ w) {g : ℝ} {v : State → ℝ}
    {f : State → Intensity} (H : Solution (charged w) g v f) (b : State) :
    g ≤ baseline w - 1/1600 := by
  by_contra! ha
  obtain ⟨r,hr,hg⟩ := exists_between ha
  obtain ⟨n,hn,hk⟩ := ((all_histories H b r hg).and
    ((affine_limit _ (relative w b)).eventually (gt_mem_nhds hr))).exists
  exact (hn (feedback push)).not_ge
    ((div_le_div_of_nonneg_right (push_bound w hw n b) (Nat.cast_nonneg n)).trans hk.le)

end

end FilterActions.ForecastChoice
