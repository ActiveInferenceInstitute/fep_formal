import NoiseRange

/-!
# The threshold approaches one as flips erase the signal
The free and fixed-margin thresholds are symmetric about one half. They
decrease strictly as a noiseless parity bit tends to a fair random flip.
-/

namespace NoiseOrder
open PreferenceBounds VariableChannel RangeCore NoiseRange InformationTheory
noncomputable section

private theorem tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (h : x ≠ y) :
    (x-y)*(Real.log y + 1) < x*Real.log x - y*Real.log y := by
  rcases hx.eq_or_lt with e|hp
  · subst x; nlinarith
  have h0 := div_nonneg hx hy.le
  have hne : x/y ≠ 1 := fun he => h ((div_eq_one_iff_eq hy.ne').mp he)
  have hpos := lt_of_le_of_ne (klFun_nonneg h0)
    (Ne.symm (mt (klFun_eq_zero_iff h0).mp hne))
  rw [klFun_apply,Real.log_div hp.ne' hy.ne'] at hpos
  have hmul := mul_pos hy hpos
  field_simp at hmul
  linarith

theorem signal_flip (e : ℝ) : signal (1-e) = signal e := by
  simp only [signal, sub_sub_cancel]
  ring

theorem signal_strict : StrictAntiOn signal (Set.Icc 0 (1/2)) := by
  intro a ha b hb h
  have hp := lt_of_le_of_lt ha.1 h
  have hq : 0 < 1-b := by linarith [hb.2]
  have h1 := tangent ha.1 hp h.ne
  have h2 := tangent (by linarith [ha.2] : 0 ≤ 1-a) hq (by linarith)
  have h3 := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.le)
    (sub_nonpos.mpr (Real.log_le_log hp (by linarith [hb.2] : b ≤ 1-b)))
  unfold signal
  linarith

variable {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
  (m : Margins)

theorem threshold_flip (h : b = 1-a) :
    firstTie hb m = firstTie ha m := by
  obtain ⟨h1,hz⟩ := firstTie_spec ha m
  obtain ⟨h2,ht⟩ := firstTie_spec hb m
  have he : signal b = signal a := by rw [h,signal_flip]
  rw [he] at ht
  exact (lower_strict m _).injOn h2 h1 (ht.trans hz.symm)

theorem threshold_strict (h : a < b) (hhalf : b ≤ 1/2) :
    firstTie hb m < firstTie ha m := by
  obtain ⟨h1,hz⟩ := firstTie_spec ha m
  obtain ⟨h2,ht⟩ := firstTie_spec hb m
  have hs := signal_strict ⟨ha.1,h.le.trans hhalf⟩ ⟨hb.1,hhalf⟩ h
  by_contra! hle
  have hmono := (lower_strict m (signal a)).antitoneOn h1 h2 hle
  unfold lower at hz ht hmono
  linarith

end
end NoiseOrder
