import ScoreReduction
import Residuals

/-!
# Exact budget threshold for a strictly positive improvement

The imported channel stores probabilities of action zero. Its two complements
are the action-one probabilities z(1-s) and z(1+s). All costs below use the
marginal forecast convention of InformationPrice.
-/

namespace SensorCutoff
noncomputable section
open Real InformationPrice

theorem valid_rows {s z : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hz : 0 < z) (hz' : z < 1/2) :
    (0 ≤ 1-z*(1-s) ∧ 1-z*(1-s) ≤ 1) ∧
    (0 ≤ 1-z*(1+s) ∧ 1-z*(1+s) ≤ 1) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

def trial {t z : ℝ} (ht : 0 < t) (hz : 0 < z) (hz' : z < 1/2) : Channel :=
  let valid := valid_rows (tilt_bounds ht).1.le (tilt_bounds ht).2.le hz hz'
  ⟨1 - z*(1-tilt t), 1 - z*(1+tilt t), valid.1.1, valid.1.2, valid.2.1, valid.2.2⟩

theorem trial_rows {t z : ℝ} (ht : 0 < t) (hz : 0 < z) (hz' : z < 1/2) :
    p (trial ht hz hz') = 1-z ∧
    zOf (trial ht hz hz') = z ∧
    forecast (trial ht hz hz') = 3/4-z/2 ∧
    x1 (trial ht hz hz') = w (t/2) ∧
    x0 (trial ht hz hz') = posterior (tilt t) z := by
  have hp : p (trial ht hz hz') = 1-z := by
    simp only [p,trial]
    ring
  refine ⟨hp, by rw [zOf,hp,sub_sub_cancel], ?_, ?_, ?_⟩
  · rw [forecast_identity,hp]
    ring
  · rw [x1, hp, sub_sub_cancel]
    simp only [e1,trial,tilt]
    field_simp
    ring
  · have hd : 0 < 1-z := by linarith
    rw [x0,hp,posterior]
    simp only [e0,trial]
    field_simp
    ring

theorem trial_lower {v t z : ℝ} (ht : 0 < t) (hv : j ≤ v) (hz : 0 < z) (hz' : z < 1/2) :
    z * (cut t-v)/2 - coefficient t*z^2 ≤ gain (preference v) t (trial ht hz hz') := by
  obtain ⟨hp,ha,hf,h1,h0⟩ := trial_rows ht hz hz'
  rw [reduction ht hv, ha, hf, h1, h0, hp, kl_self]
  have hu := residual_sum (tilt_bounds ht).1.le (tilt_bounds ht).2.le hz.le hz'.le ht
  linarith only [hu]

/-- A quantitative guarantee on the cost gain achieved by the explicit trial. -/
theorem positive_trial {t ε : ℝ} (ht : 0 < t) (he : 0 < ε) (he' : ε ≤ k t) :
    ∃ (hz : 0 < step t ε) (hz' : step t ε < 1/2),
      0 < step t ε * ε / 4 ∧ step t ε * ε / 4 ≤
        gain (preference (cut t - ε)) t (trial ht hz hz') := by
  obtain ⟨hk,hk'⟩ := k_bounds ht
  obtain ⟨a,b⟩ := step_bounds ht he (he'.trans (hk'.le.trans h_bounds.2.le))
  obtain ⟨pos,e⟩ := positive_slack ht he
  have hv : j ≤ cut t - ε := by rw [cut]; linarith
  have hb := trial_lower ht hv a b
  rw [sub_sub_cancel, e] at hb
  exact ⟨a,b,pos,hb⟩

def wins (t L : ℝ) : Prop :=
  ∃ (v : ℝ) (c : Channel), |v - start| ≤ L ∧ 0 < gain (preference v) t c

theorem cutoff {t L : ℝ} (ht : 0 < t) : wins t L ↔ start - cut t < L := by
  obtain ⟨hj,hx⟩ := cut_bounds ht
  constructor
  · rintro ⟨v,c,hv,hg⟩
    by_contra! hL
    have hb := (abs_le.mp hv).1
    have hc : cut t ≤ v := by linarith
    have hz : 0 ≤ zOf c := sub_nonneg.mpr (p_bounds c).2
    have hn := mul_nonpos_of_nonneg_of_nonpos hz (sub_nonpos.mpr hc)
    have hu := upper ht (hj.le.trans hc) c
    linarith only [hu,hg,hn]
  · intro hL
    let ε := min (k t) (L - (start - cut t))
    have he : 0 < ε := lt_min (k_bounds ht).1 (sub_pos.mpr hL)
    have hr : ε ≤ L - (start - cut t) := min_le_right _ _
    obtain ⟨a,b,u,w'⟩ := positive_trial ht he (min_le_left _ _)
    exact ⟨cut t - ε, trial ht a b, abs_le.mpr ⟨by linarith, by linarith⟩, u.trans_le w'⟩

/-- Explicit cutoff with neither a residual hypothesis nor a score surrogate. -/
theorem strict_cutoff {t : ℝ} (ht : 0 < t) (L : ℝ) :
    (∃ (v : ℝ) (c : Channel), |v - 4 * log 2| ≤ L ∧ 0 < gain (preference v) t c) ↔
    4 * log 2 - (log 3 + 2 * (t * log (cosh (log 2/t)))) < L := by
  have hc := cutoff (L:=L) ht
  rw [cut, k_eq ht] at hc
  exact hc

end
end SensorCutoff
