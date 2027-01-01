import MarketParity
import MarketApproach
import MarketReach

/-!
# Which prices leave the original actuator optimal?

For each nonnegative fee, the contact set with the original rule is a
closed initial interval or the entire nonnegative axis. The interval
expands with fees. We use a real supremum only in the bounded case.
-/

namespace FilterActions.MarketPhase

open FEPComposed FEPComposed.MarketSensor FEPComposed.AverageControl
open FEPComposed.NonlinearAverage FEPComposed.ContinuousGate
open FEPComposed.DiscountedControl (feedback Policy)
open FEPComposed.NonlinearSensor (myopic)
open Filter
open scoped Topology

noncomputable section

def credit (f : ℝ) := (max 0 (1/4-f/2))^2

def base (f w : ℝ) := gain - w * credit f

def holds (f : ℝ) : Set ℝ := {w | 0 ≤ w ∧ value f w = base f w}

def edge (f : ℝ) := sSup (holds f)

theorem light (f w : ℝ) (hl : f ≤ 1/2) : base f w = MarketLight.target f w := by
  rw [base,credit,max_eq_right (by linarith),MarketLight.target]

theorem heavy (f w : ℝ) (hh : 1/2 ≤ f) : base f w = gain := by
  rw [base,credit,max_eq_left (by linarith)]
  ring

theorem cost (f w : ℝ) (hf : 0 ≤ f) (hw : 0 ≤ w) (b : State) :
    Tendsto (average (joint f w) (feedback (paired f myopic)) b) atTop (𝓝 (base f w)) := by
  rcases le_total f (1/2) with hl | hh
  · rw [light f w hl]
    exact MarketLight.paired_limit f w hf hl hw b
  rw [heavy f w hh]
  exact MarketIdle.paired_limit f w hh hw b

theorem ceiling (f w : ℝ) (hf : 0 ≤ f) (hw : 0 ≤ w) :
    value f w ≤ base f w := by
  obtain ⟨_,_,S⟩ := solved f w hf hw
  exact gain_le_limit (transfer f w hf hw S) _ SensorLimit.center _ (cost f w hf hw _)

theorem inherit_fee (f g w : ℝ) (hf : 0 ≤ f) (hfg : f ≤ g) (h : w ∈ holds f) :
    w ∈ holds g := by
  obtain ⟨hw,he⟩ := h
  refine ⟨hw,?_⟩
  rcases le_total g (1/2) with hl | hh
  · rw [light g w hl]
    rw [light f w (hfg.trans hl)] at he
    exact MarketLight.inheritance f g w hf hfg hl hw he
  have hhalf : value (1/2) w = gain ∨ 1/2 ≤ f := by
    rcases le_total f (1/2) with h₁ | h₁
    · left
      rw [light f w h₁] at he
      rw [← heavy (1/2) w le_rfl,light _ _ le_rfl]
      exact MarketLight.inheritance f _ w hf h₁ le_rfl hw he
    exact Or.inr h₁
  apply le_antisymm (ceiling g w (hf.trans hfg) hw)
  rw [heavy g w hh]
  rcases hhalf with h₁ | h₁
  · exact h₁.ge.trans (MarketComparative.fee_mono _ _ w (by norm_num) hh hw)
  rw [heavy f w h₁] at he
  exact he.ge.trans (MarketComparative.fee_mono _ _ w hf hfg hw)

theorem free_phase (w : ℝ) (hw : 0 ≤ w) :
    w ∈ holds 0 ↔ w ≤ PriceCutoff.criticalPrice := by
  have h : base 0 w = gain - w/16 := by
    rw [base,credit,max_eq_right (by norm_num)]
    ring
  exact (and_iff_right hw).trans (h ▸ MarketParity.free_phase w hw)

theorem low (f w : ℝ) (hf : 0 ≤ f) (hw : 0 ≤ w) (hl : w ≤ PriceCutoff.criticalPrice) :
    w ∈ holds f :=
  inherit_fee 0 f w le_rfl hf ((free_phase w hw).mpr hl)

theorem down (f w z : ℝ) (hf : 0 ≤ f) (hw : 0 ≤ w) (hz : w ≤ z) (h : z ∈ holds f) :
    w ∈ holds f := by
  have h₀ := (low f 0 hf le_rfl (by linarith [PriceCutoff.location.1])).2
  rcases eq_or_lt_of_le (hw.trans hz) with he | hp
  · have : w = z := by linarith
    exact this.symm ▸ h
  refine ⟨hw,le_antisymm (ceiling f w hf hw) ?_⟩
  have hc := MarketComparative.weight_concave f 0 z (w/z) hf le_rfl hp.le
    (div_nonneg hw hp.le) ((div_le_one hp).mpr hz)
  rw [mul_zero,zero_add,div_mul_cancel₀ _ hp.ne',h₀,h.2] at hc
  apply le_trans (le_of_eq ?_) hc
  unfold base
  field_simp
  ring

theorem unbounded_iff (f : ℝ) (hf : 0 ≤ f) :
    (∀ w : ℝ, 0 ≤ w → w ∈ holds f) ↔ MarketReach.cutoff ≤ f := by
  constructor
  · intro H
    rcases lt_or_ge f (1/2) with hl | hh
    · have h := (H 1 zero_le_one).2
      rw [light f _ hl.le] at h
      exact False.elim ((MarketProbe.strict_light f 1 hf hl (by norm_num)).ne h)
    apply (MarketReach.all_weights f hf).mp
    exact fun w hw ↦ (H w hw).2.trans (heavy f w hh)
  intro h w hw
  exact ⟨hw,(MarketReach.idle f w h hw).trans (heavy f w (MarketReach.half_le.trans h)).symm⟩

theorem bounded (f : ℝ) (hf : 0 ≤ f) (hl : f < MarketReach.cutoff) : BddAbove (holds f) := by
  have hn := mt (unbounded_iff f hf).mp hl.not_ge
  push Not at hn
  obtain ⟨w,hw,hn⟩ := hn
  exact ⟨w, fun z hz ↦ le_of_not_ge (fun h ↦ hn (down f w z hf hw h hz))⟩

theorem credit_bound (f : ℝ) (hf : 0 ≤ f) : credit f ≤ 1/16 := by
  have h : max 0 (1/4-f/2) ≤ 1/4 := max_le (by norm_num) (by linarith)
  have hp := pow_le_pow_left₀ (le_max_left _ _) h 2
  unfold credit
  linarith only [hp]

theorem attained (f : ℝ) (hf : 0 ≤ f) (hl : f < MarketReach.cutoff) :
    PriceCutoff.criticalPrice ≤ edge f ∧ edge f ∈ holds f := by
  have hc := low f PriceCutoff.criticalPrice hf (by linarith [PriceCutoff.location.1]) le_rfl
  have hb := bounded f hf hl
  have he : PriceCutoff.criticalPrice ≤ edge f := le_csSup hb hc
  have hp : 0 ≤ edge f := hc.1.trans he
  have hs : 0 < 1/4 - credit f := by linarith [credit_bound f hf]
  refine ⟨he,hp,le_antisymm (ceiling f _ hf hp) ?_⟩
  have h : edge f ≤ (value f (edge f) - gain + edge f/4) / (1/4-credit f) := by
    apply csSup_le ⟨_,hc⟩
    intro w hw
    rw [le_div_iff₀ hs]
    have ht := (MarketComparative.weight_bounds f w (edge f) hf hw.1 (le_csSup hb hw)).2
    rw [hw.2,base] at ht
    linarith only [ht]
  rw [le_div_iff₀ hs] at h
  unfold base
  linarith only [h]

theorem phase (f w : ℝ) (hf : 0 ≤ f) (hl : f < MarketReach.cutoff) (hw : 0 ≤ w) :
    value f w = base f w ↔ w ≤ edge f := by
  constructor
  · exact fun h ↦ le_csSup (bounded f hf hl) (show w ∈ holds f from ⟨hw,h⟩)
  exact fun h ↦ (down f w _ hf hw h (attained f hf hl).2).2

theorem monotone (f g : ℝ) (hf : 0 ≤ f) (hfg : f ≤ g) (hg : g < MarketReach.cutoff) :
    edge f ≤ edge g :=
  le_csSup (bounded g (hf.trans hfg) hg)
    (inherit_fee f g _ hf hfg (attained f hf (hfg.trans_lt hg)).2)

theorem optimal_iff (f w : ℝ) (hf : 0 ≤ f) (hw : 0 ≤ w) (b : State) :
    Tendsto (average (joint f w) (feedback (paired f myopic)) b) atTop (𝓝 (value f w)) ↔
      MarketReach.cutoff ≤ f ∨ w ≤ edge f := by
  have h := cost f w hf hw b
  rcases lt_or_ge f MarketReach.cutoff with hl | hh
  · rw [or_iff_right hl.not_ge, ← phase f w hf hl hw]
    exact ⟨fun ht ↦ tendsto_nhds_unique ht h, fun he ↦ he.symm ▸ h⟩
  have he := ((unbounded_iff f hf).mpr hh w hw).2
  exact iff_of_true (he.symm ▸ h) (Or.inl hh)

theorem reversal (f w : ℝ) (hf : 0 ≤ f) (hl : f < MarketReach.cutoff) (hw : edge f < w) :
    0 < base f w - value f w ∧
    ∃ k : State → Intensity, ∀ b,
      Tendsto (fun n ↦ average (joint f w) (feedback (paired f myopic)) b n -
        average (joint f w) (feedback (paired f k)) b n) atTop (𝓝 (base f w - value f w)) := by
  have hp := (attained f hf hl).2.1.trans hw.le
  obtain ⟨k,H⟩ := average_optimum f w hf hp
  exact ⟨sub_pos.mpr (lt_of_le_of_ne (ceiling f w hf hp)
    (mt (phase f w hf hl hp).mp hw.not_ge)), k, fun b ↦ (cost f w hf hp b).sub (H b).1⟩

end

end FilterActions.MarketPhase
