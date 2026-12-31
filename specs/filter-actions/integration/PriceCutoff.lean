import PriceBounds
import PriceSolution

/-!
# A single price cutoff for optimal prediction and control

All prices use the same transition and report laws. Convex combinations
of two bias lower bounds therefore give a lower bound at the interpolated
price, even when the minimizing selectors disagree. This gives concavity
of the optimal average cost. Its contact with the cost of the original
square-root policy is a closed initial interval.
-/

namespace FilterActions.PriceCutoff

open FEPComposed FEPComposed.AverageControl FEPComposed.ContinuousGate
open FEPComposed.NonlinearSensor FEPComposed.NonlinearAverage
open FEPComposed.DiscountedControl (Policy feedback)
open FilterActions.ForecastChoice
open Filter
open scoped Topology

noncomputable section

def Solves (V : ℝ → ℝ) : Prop :=
  ∀ w, 0 ≤ w → ∃ v f, Solution (charged w) (V w) v f

variable {V : ℝ → ℝ} (H : Solves V)

include H

theorem compare {w a C : ℝ} (hw : 0 ≤ w) (v : State → ℝ) (hv : ∀ b, v b ≤ C)
    (ha : ∀ b u, a + v b ≤ step (charged w) v b u) : a ≤ V w := by
  obtain ⟨h,f,S⟩ := H w hw
  let b := SensorLimit.center
  apply le_of_tendsto_of_tendsto' (affine_limit a (v b - C)) (optimal_average S b)
  intro n
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  rw [← add_sub_assoc]
  exact lower (charged w) a C v hv ha (feedback f) n b

theorem ceiling (w : ℝ) (hw : 0 ≤ w) : V w ≤ baseline w := by
  obtain ⟨h,f,S⟩ := H w hw
  exact gain_le_limit S _ SensorLimit.center _ (original_limit w hw _)

theorem marginal (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    V x ≤ V y ∧ V y ≤ V x + (y-x)/4 := by
  obtain ⟨v,f,S⟩ := H x hx
  obtain ⟨h,k,T⟩ := H y (hx.trans hxy)
  obtain ⟨C,hC⟩ := S.bounded
  obtain ⟨D,hD⟩ := T.bounded
  constructor
  · apply compare H (hx.trans hxy) v (fun b ↦ (abs_le.mp (hC b)).2)
    intro b u
    apply (S.optimal b u).trans
    simp only [step,expect,charged]
    linarith only [mul_le_mul_of_nonneg_right hxy (var_bounds b).1]
  rw [← sub_le_iff_le_add]
  apply compare H hx h (fun b ↦ (abs_le.mp (hD b)).2)
  intro b u
  have ht := T.optimal b u
  simp only [step,expect,charged] at ht ⊢
  linarith only [ht,mul_le_mul_of_nonneg_left (var_bounds b).2 (sub_nonneg.mpr hxy)]

theorem concavity (x y t : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : 0 ≤ t) (hu : t ≤ 1) :
    (1-t)*V x + t*V y ≤ V ((1-t)*x + t*y) := by
  have hp := sub_nonneg.mpr hu
  obtain ⟨v,f,S⟩ := H x hx
  obtain ⟨h,k,T⟩ := H y hy
  obtain ⟨C,hC⟩ := S.bounded
  obtain ⟨D,hD⟩ := T.bounded
  apply compare H (add_nonneg (mul_nonneg hp hx) (mul_nonneg ht hy))
    (fun b ↦ (1-t)*v b + t*h b) (C := (1-t)*C + t*D)
  · intro b
    exact add_le_add (mul_le_mul_of_nonneg_left (abs_le.mp (hC b)).2 hp)
      (mul_le_mul_of_nonneg_left (abs_le.mp (hD b)).2 ht)
  intro b u
  have lin : step (charged ((1-t)*x + t*y)) (fun c ↦ (1-t)*v c + t*h c) b u =
      (1-t)*step (charged x) v b u + t*step (charged y) h b u := by
    simp only [step,expect,charged,Fintype.sum_bool]
    ring
  rw [lin]
  linarith only [mul_le_mul_of_nonneg_left (S.optimal b u) hp,
    mul_le_mul_of_nonneg_left (T.optimal b u) ht]

omit H

theorem boundary (V : ℝ → ℝ) (g : ℝ)
    (hm : ∀ x y, 0 ≤ x → x ≤ y → V x ≤ V y)
    (S : Set ℝ) (hn : S.Nonempty) (hb : BddAbove S)
    (hs : ∀ x ∈ S, 0 ≤ x ∧ g + x*(3/16) ≤ V x) :
    g + sSup S * (3/16) ≤ V (sSup S) := by
  have hle : ∀ x ∈ S, x ≤ sSup S := by
    intro x hx
    exact le_csSup hb hx
  have hmono : ∀ x ∈ S, V x ≤ V (sSup S) := by
    intro x hx
    exact hm x (sSup S) (hs x hx).1 (hle x hx)
  have hu : sSup S ≤ (V (sSup S) - g)*16/3 := by
    apply csSup_le hn
    intro x hx
    linarith only [(hs x hx).2, hmono x hx]
  linarith only [hu]

def contact (V : ℝ → ℝ) : Set ℝ := {w | 0 ≤ w ∧ baseline w ≤ V w}

def cutoff (V : ℝ → ℝ) := sSup (contact V)

include H

theorem low {w : ℝ} (hw : 0 ≤ w) (hl : w ≤ 41/50) : w ∈ contact V := by
  refine ⟨hw, compare H hw (relative w) (C := w*(1/4)) ?_ (PriceBounds.light_floor w hl)⟩
  exact fun b ↦ mul_le_mul_of_nonneg_left (var_bounds b).2 hw

theorem high {w : ℝ} (hw : 106/125 ≤ w) :
    V w ≤ baseline w - PriceBounds.corrected_margin w := by
  obtain ⟨h,f,S⟩ := H w (by linarith)
  let b := SensorLimit.center
  obtain ⟨C,hC⟩ := S.bounded
  apply le_of_tendsto_of_tendsto' (affine_limit (V w) (h b - C))
    (affine_limit _ (PriceBounds.corrected w b))
  intro n
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  rw [← add_sub_assoc]
  exact (lower _ _ C h (fun c ↦ (abs_le.mp (hC c)).2) S.optimal (feedback push) n b).trans
    (PriceBounds.corrected_bound w hw n b)

theorem bounded : BddAbove (contact V) := by
  refine ⟨106/125, fun w hw ↦ ?_⟩
  by_contra! hk
  have hi := high H hk.le
  unfold PriceBounds.corrected_margin at hi
  linarith only [hw.2,hi,hk]

theorem cutoff_range : 41/50 ≤ cutoff V ∧ cutoff V < 106/125 ∧ cutoff V ∈ contact V := by
  have h₀ : 41/50 ∈ contact V := low H (by norm_num) le_rfl
  have hl : 41/50 ≤ cutoff V := le_csSup (bounded H) h₀
  have hk : baseline (cutoff V) ≤ V (cutoff V) :=
    boundary V gain (fun x y hx hxy ↦ (marginal H x y hx hxy).1) (contact V)
      ⟨_,h₀⟩ (bounded H) (fun _ h ↦ h)
  refine ⟨hl,?_,by linarith,hk⟩
  by_contra! hu
  have hi := high H hu
  unfold PriceBounds.corrected_margin at hi
  linarith only [hk,hi,hu]

theorem value_eq_iff {w : ℝ} (hw : 0 ≤ w) :
    V w = baseline w ↔ w ≤ cutoff V := by
  constructor
  · exact fun h ↦ le_csSup (bounded H) (show w ∈ contact V from ⟨hw,h.ge⟩)
  intro hc
  obtain ⟨hl,_,h⟩ := cutoff_range H
  have hp : 0 < cutoff V := by linarith
  have ht := div_nonneg hw hp.le
  have hu := (div_le_one hp).mpr hc
  have hi := concavity H 0 (cutoff V) (w / cutoff V) le_rfl hp.le ht hu
  rw [mul_zero,zero_add,div_mul_cancel₀ _ hp.ne'] at hi
  have hz : baseline 0 ≤ V 0 := (low H (w := 0) le_rfl (by norm_num)).2
  have hh := (add_le_add (mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hu))
    (mul_le_mul_of_nonneg_left h.2 ht)).trans hi
  refine le_antisymm (ceiling H w hw) (le_trans (le_of_eq ?_) hh)
  unfold baseline
  field_simp
  ring

theorem after_cutoff {w : ℝ} (hw : cutoff V < w) :
    V w < baseline w ∧
    ∃ f : State → Intensity, ∀ b,
      Tendsto (fun n ↦ average (charged w) (feedback myopic) b n -
        average (charged w) (feedback f) b n) atTop (𝓝 (baseline w - V w)) := by
  have hp : 0 ≤ w := le_trans (cutoff_range H).2.2.1 hw.le
  obtain ⟨v,f,S⟩ := H w hp
  exact ⟨lt_of_le_of_ne (ceiling H w hp) (mt (value_eq_iff H hp).mp hw.not_ge),
    f,fun b ↦ (original_limit w hp b).sub (optimal_average S b)⟩

omit H

open FilterActions.Examples

/-- After the first measurement, even a boundary prior has positive residual risk. -/
theorem next_risk (w : ℝ) (b : State) (u : Intensity) (y : Bool) :
    12/169 ≤ variance ((charged w).update b u y) := by
  have h := VectorBelief.posterior_floor b u y
  rw [VectorBelief.scalar_residual] at h
  exact h

theorem reachable (b : State) (h : 12/169 ≤ variance b) (u : Intensity) :
    |signal b u - 1/2| ≤ 7/26 := by
  unfold variance at h
  have ha : 1/13 ≤ b.val true := by nlinarith only [h]
  have hb : b.val true ≤ 12/13 := by nlinarith only [h]
  unfold signal
  rw [abs_le]
  constructor <;> linarith only [ha,hb,(square_bounds u).1,(square_bounds u).2]

/-- The variance correction only needs to hold beyond the initial date.
Subtract a bounded entry cost at every prior that cannot recur. -/
def corrected (w : ℝ) (b : State) :=
  if 12/169 ≤ variance b then relative w b else relative w b - w

theorem corrected_floor (w : ℝ) (hw : 0 ≤ w) (hl : w ≤ PriceBounds.price (7/26))
    (b : State) (u : Intensity) :
    baseline w + corrected w b ≤ step (charged w) (corrected w) b u := by
  have he : step (charged w) (corrected w) b u = step (charged w) (relative w) b u := by
    rw [step,step,expect,expect]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun y _ ↦
      congrArg (_ * ·) (ite_eq_left (next_risk w b u y)))
  rw [he,corrected]
  split
  next h =>
    rw [PriceBounds.price_identity]
    apply le_add_of_nonneg_right
    rcases (abs_nonneg (signal b u - 1/2)).eq_or_lt with hz|hz
    · rw [← hz]
      simp [PriceBounds.reduction]
    have hu : |signal b u - 1/2| ∈ Set.Ioo (0:ℝ) 1 :=
      ⟨hz, by linarith only [reachable b h u]⟩
    exact mul_nonneg (sub_nonneg.mpr (hl.trans
      (PriceBounds.price_decreases.antitoneOn hu (by norm_num) (reachable b h u))))
      (PriceBounds.reduction_pos _ hu).le
  have ha : 0 ≤ expect (charged w) (relative w) b u :=
    Finset.sum_nonneg fun y _ ↦ mul_nonneg (((charged w).observation b u).nonneg y)
      (mul_nonneg hw (var_bounds _).1)
  change baseline w + (relative w b - w) ≤
    plant.stage b u + relative w b + expect (charged w) (relative w) b u
  unfold baseline
  linarith only [ha,hw,floor_cost b u]

theorem improved_floor : 417/500 ≤ PriceBounds.price (7/26) := by
  unfold PriceBounds.price
  have h := PriceBounds.quartic_floor (7/26) (by norm_num)
  norm_num at h ⊢
  linarith only [h]

include H

theorem reachable_price : PriceBounds.price (7/26) ≤ cutoff V := by
  let w := PriceBounds.price (7/26)
  have hw : 0 ≤ w := le_trans (by norm_num) improved_floor
  apply (value_eq_iff H hw).mp
  refine le_antisymm (ceiling H w hw) (compare H hw (corrected w)
    (C := w*(1/4)) ?_ (corrected_floor w hw le_rfl))
  intro b
  have he : relative w b ≤ w*(1/4) := mul_le_mul_of_nonneg_left (var_bounds b).2 hw
  unfold corrected
  split <;> linarith only [hw,he]

omit H

/-- Only nonnegative prices are used. -/
def value (w : ℝ) : ℝ :=
  if hw : 0 ≤ w then Classical.choose (PriceSolution.exists_solution w hw) else 0

theorem solved : Solves value := by
  intro w hw
  rw [value,dite_eq_left hw]
  exact Classical.choose_spec (PriceSolution.exists_solution w hw)

def criticalPrice : ℝ := cutoff value

theorem location : 417/500 ≤ criticalPrice ∧ criticalPrice < 106/125 :=
  ⟨improved_floor.trans (reachable_price solved), (cutoff_range solved).2.1⟩

theorem phase (w : ℝ) (hw : 0 ≤ w) :
    value w = baseline w ↔ w ≤ criticalPrice := value_eq_iff solved hw

theorem strict_loss (w : ℝ) (hw : criticalPrice < w) :
    value w < baseline w := (after_cutoff solved hw).1

theorem paired_total (w : ℝ) (f : State → Intensity) (n : ℕ) (b : State) :
    total (PriceSolution.joint w) (feedback (VectorBelief.paired VectorBelief.feature f)) n b =
      total (charged w) (feedback f) n b := by
  let M := PriceSolution.joint w
  let N := charged w
  let F := VectorBelief.paired VectorBelief.feature f
  suffices ∀ h k, bill M M.stage (feedback F) 0 n h b =
      bill N N.stage (feedback f) 0 n k b from this [] []
  intro h k
  induction n generalizing h k b with
  | zero => rfl
  | succ n ih =>
    rw [bill,bill]
    have he : M.stage b (F b) = N.stage b (f b) := by
      have ht := PriceSolution.separation w 0 b (F b)
      simp only [step,expect, Pi.zero_apply, mul_zero,Finset.sum_const_zero,add_zero] at ht
      simpa [F,VectorBelief.paired,VectorControl.quad] using ht
    refine congrArg₂ (· + ·) he (Finset.sum_congr rfl ?_)
    intro y _
    exact congrArg (fun t ↦ N.observation b (f b) y * t) (ih _ _ _)

theorem square_root_limit (w : ℝ) (hw : 0 ≤ w) (b : State) :
    Tendsto (average (PriceSolution.joint w)
      (feedback (VectorBelief.paired VectorBelief.feature myopic)) b) atTop (𝓝 (baseline w)) := by
  unfold average
  simp only [paired_total]
  exact original_limit w hw b

theorem joint_value (w : ℝ) (hw : 0 ≤ w) :
    ∃ f : State → Intensity,
      (∀ b, Tendsto (average (PriceSolution.joint w)
        (feedback (VectorBelief.paired VectorBelief.feature f)) b) atTop (𝓝 (value w))) ∧
      ∀ b r, r < value w → ∀ᶠ n : ℕ in atTop,
        ∀ π, r < average (PriceSolution.joint w) π b n := by
  obtain ⟨v,f,S⟩ := solved w hw
  have J := PriceSolution.transfer w hw S
  exact ⟨f,optimal_average J,all_histories J⟩

/-- Directly compare to all history-dependent actuator and vector choices.
No competitor is required to have a convergent average. -/
theorem optimal_iff (w : ℝ) (hw : 0 ≤ w) :
    (∀ b r, r < baseline w → ∀ᶠ n : ℕ in atTop,
      ∀ π, r < average (PriceSolution.joint w) π b n) ↔ w ≤ criticalPrice := by
  obtain ⟨f,hf,h⟩ := joint_value w hw
  constructor
  · intro ha
    by_contra! hc
    obtain ⟨r,hr,hr'⟩ := exists_between (strict_loss w hc)
    obtain ⟨n,hn,hk⟩ := ((ha SensorLimit.center r hr').and
      ((hf SensorLimit.center).eventually (gt_mem_nhds hr))).exists
    exact (hn _).not_ge hk.le
  intro hc
  rw [← (phase w hw).mpr hc]
  exact h

/-- A single optimal stationary competitor witnesses strict loss at every
initial belief, with a common strictly positive limiting gap. -/
theorem joint_reversal (w : ℝ) (hw : criticalPrice < w) :
    ∃ (f : State → Intensity) (δ : ℝ), 0 < δ ∧ ∀ b,
      Tendsto (fun n ↦ average (PriceSolution.joint w)
          (feedback (VectorBelief.paired VectorBelief.feature myopic)) b n -
        average (PriceSolution.joint w)
          (feedback (VectorBelief.paired VectorBelief.feature f)) b n)
        atTop (𝓝 δ) := by
  have hp : 0 ≤ w := by linarith only [location.1,hw]
  obtain ⟨f,hf,_⟩ := joint_value w hp
  exact ⟨f,_,sub_pos.mpr (strict_loss w hw),fun b ↦ (square_root_limit w hp b).sub (hf b)⟩

end

end FilterActions.PriceCutoff
