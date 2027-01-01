import MarketPhase
import MarketCeiling

/-!
# One-sided limits of the fee frontier

The optimal average is continuous in the fee. Its contact interval with
the original rule nevertheless doubles in the limit at fee one half.
The finite frontier is right continuous and becomes unbounded as the fee
approaches the invariant-region threshold from below.
-/

namespace FilterActions.MarketFrontier

open FEPComposed FEPComposed.MarketSensor FEPComposed.NonlinearAverage
open FilterActions.MarketPhase
open FilterActions.MarketReach (cutoff)
open Filter
open scoped Topology

noncomputable section

theorem at_zero : edge 0 = PriceCutoff.criticalPrice := by
  have h : 0 < cutoff := by linarith [MarketCeiling.half_lt]
  obtain ⟨hl,he⟩ := attained 0 le_rfl h
  exact le_antisymm ((free_phase _ he.1).mp he) hl

theorem at_half : edge (1/2) = 16/9 := by
  have h := MarketCeiling.half_lt
  have hp : (0:ℝ) ≤ 1/2 := by norm_num
  refine le_antisymm ?_ ?_
  · obtain ⟨hw,he⟩ := (attained (1/2) hp h).2
    rw [heavy _ _ le_rfl] at he
    exact (MarketIdle.half_phase _ hw).mp he
  rw [← phase (1/2) _ hp h (by norm_num),heavy _ _ le_rfl]
  exact MarketIdle.value_idle _ _ le_rfl (by norm_num) le_rfl

theorem below (f : ℝ) (hf : 0 ≤ f) (hl : f < 1/2) :
    8/9 - 128/81*(1/2-f)^2 ≤ edge f ∧ edge f < 8/9 := by
  have hc := hl.trans MarketCeiling.half_lt
  have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hl.le) (sub_le_self (1/2) hf) 2
  have hw : 0 ≤ 8/9 - 128/81*(1/2-f)^2 := by linarith only [hsq]
  constructor
  · rw [← phase f _ hf hc hw,light f _ hl.le]
    exact MarketApproach.quadratic _ _ hf hl.le hw (by linarith)
  obtain ⟨h,e⟩ := (attained f hf hc).2
  rw [light f _ hl.le] at e
  exact (MarketApproach.contact_iff _ h).mp ⟨f,⟨hf,hl⟩,e⟩

theorem left_limit : Tendsto edge (𝓝[<] (1/2:ℝ)) (𝓝 (8/9)) := by
  have h : Continuous (fun f : ℝ ↦ 8/9 - 128/81*(1/2-f)^2) := by fun_prop
  have ht := h.continuousWithinAt (s := Set.Iio (1/2)) (x := 1/2)
  have hh : Tendsto (fun f : ℝ ↦ 8/9 - 128/81*(1/2-f)^2) (𝓝[<] (1/2:ℝ)) (𝓝 (8/9)) := by
    simpa using ht.tendsto
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with f hl hf
    exact (below f (le_of_lt hf) hl).1
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with f hl hf
  exact (below f (le_of_lt hf) hl).2.le

theorem jump : ¬ContinuousAt edge (1/2) := by
  intro h
  have he := tendsto_nhds_unique left_limit (h.tendsto.mono_left nhdsWithin_le_nhds)
  rw [at_half] at he
  norm_num at he

theorem above (f : ℝ) (hf : 1/2 ≤ f) (hl : f < cutoff) :
    (16/9)/(MarketCeiling.factor f)^2 ≤ edge f := by
  have hp := sq_pos_of_pos (MarketCeiling.factor_positive f hl)
  have hw := div_nonneg (by norm_num : (0:ℝ) ≤ 16/9) hp.le
  rw [← phase f _ (by linarith) hl hw, heavy f _ hf]
  exact MarketCeiling.sufficient f _ hf hl.le hw (le_of_eq (div_mul_cancel₀ _ hp.ne'))

theorem right_value (f w : ℝ) (hf : 0 ≤ f) (hw : 0 ≤ w) :
    Tendsto (fun g ↦ value g w) (𝓝[>] f) (𝓝 (value f w)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h : Continuous (fun g : ℝ ↦ w * |g - f| / 2) := by fun_prop
  have ht : Tendsto (fun g : ℝ ↦ w * |g - f| / 2) (𝓝[>] f) (𝓝 0) := by
    simpa using (h.tendsto f).mono_left (nhdsWithin_le_nhds (s := Set.Ioi f))
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) _ ht
  filter_upwards [self_mem_nhdsWithin] with g hg
  rw [Real.dist_eq]
  exact MarketComparative.fee_bound g f w (hf.trans (le_of_lt hg)) hf hw

theorem right_limit (f : ℝ) (hf : 0 ≤ f) (hl : f < cutoff) :
    Tendsto edge (𝓝[>] f) (𝓝 (edge f)) := by
  have H : ∀ᶠ g in 𝓝[>] f, f < g ∧ g < cutoff :=
    inter_mem_nhdsWithin _ (Iio_mem_nhds hl)
  rw [tendsto_order]
  constructor
  · intro w hw
    filter_upwards [H] with g hg
    exact hw.trans_le (monotone f g hf hg.1.le hg.2)
  intro w hw
  have hp := (attained f hf hl).2.1.trans hw.le
  have hb : Continuous (fun g ↦ base g w) := by unfold base credit; fun_prop
  have hs : value f w < base f w :=
    lt_of_le_of_ne (ceiling f w hf hp) (mt (phase f w hf hl hp).mp hw.not_ge)
  have ht := ((hb.tendsto f).mono_left nhdsWithin_le_nhds).sub (right_value f w hf hp)
  filter_upwards [H,ht.eventually (lt_mem_nhds (sub_pos.mpr hs))] with g hg h
  exact lt_of_not_ge (fun hge ↦ (sub_pos.mp h).ne ((phase g w (hf.trans hg.1.le) hg.2 hp).mpr hge))

theorem divergence : Tendsto edge (𝓝[<] cutoff) atTop := by
  apply tendsto_atTop.2
  intro w
  obtain ⟨f,hf,hl,H⟩ := MarketCeiling.approach (max 0 w) (le_max_left _ _)
  have hp : 0 ≤ f := by linarith
  have he : max 0 w ≤ edge f :=
    (phase _ _ hp hl (le_max_left _ _)).mp (H.trans (heavy f _ hf).symm)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hl)] with g hg h
  exact (le_max_right _ _).trans (he.trans (monotone f g hp (le_of_lt h) hg))

end

end FilterActions.MarketFrontier
