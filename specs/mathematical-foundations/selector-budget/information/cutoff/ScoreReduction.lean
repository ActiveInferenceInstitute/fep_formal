import ThresholdParameters

/-! Exact reduction of the imported gain above the blind-action boundary. -/

namespace SensorCutoff
noncomputable section
open InformationPrice

/-- Probability of action one. In the imported sensor, p is the action-zero mass. -/
def zOf (c : Channel) : ℝ := 1 - p c

theorem ambiguity_saving (c : Channel) :
    1/2 - error c = zOf c * (1 - 2*x1 c) := by
  obtain ⟨_, ⟨_,v⟩⟩ := rows c
  have he : p c - e0 c + e1 c = 1/2 := by unfold p e0 e1; ring
  rw [error,zOf]
  linarith only [v,he]

theorem info_split (c : Channel) :
    info c = zOf c * (h - binaryH (x1 c)) + p c * kl (x0 c) (1/2) := by
  rw [info_identity, condH, kl_half, zOf]
  ring

theorem priced_ambiguity {t : ℝ} (ht : 0 < t) (c : Channel) :
    h*(1/2-error c) - t*info c =
      zOf c * (k t - t * kl (x1 c) (w (t/2))) - t*p c*kl (x0 c) (1/2) := by
  have hrow := row_identity (half_pos ht) (x1 c)
  rw [rowGain] at hrow
  rw [ambiguity_saving, info_split, k]
  linarith only [congrArg (fun y : ℝ => zOf c * y) hrow]

theorem reduction {t v : ℝ} (ht : 0 < t) (hv : j ≤ v) (c : Channel) :
    gain (preference v) t c =
      zOf c * (cut t - v) / 2 - kl (forecast c) (3/4) -
      t*zOf c*kl (x1 c) (w (t/2)) - t*p c*kl (x0 c) (1/2) := by
  have hg := high_gap hv c
  rw [gap, ← zOf] at hg
  rw [gain, benchmark, cost, ambiguity_identity, cut]
  linarith only [hg, priced_ambiguity ht c]

/-- Action one has posterior P(S=1|A=1) equal to 1-x₁ wherever it is occupied.
The expression also holds when that action is absent, since its weight vanishes. -/
theorem posterior_form {t v : ℝ} (ht : 0 < t) (hv : j ≤ v) (c : Channel) :
    gain (preference v) t c =
      zOf c * (cut t - v) / 2 - kl (forecast c) (3/4) -
      t*zOf c*kl (1-x1 c) ((1+tilt t)/2) - t*p c*kl (x0 c) (1/2) := by
  have he : kl (x1 c) (w (t/2)) = kl (1-x1 c) ((1+tilt t)/2) := by
    rw [show (1+tilt t)/2 = 1-w (t/2) by rw [tilt]; ring]
    simp only [kl, sub_sub_cancel, add_comm]
  rw [reduction ht hv,he]

/-- The upper estimate retains the strictly positive forecast loss whenever action
one has positive mass. -/
theorem upper_refined {t v : ℝ} (ht : 0 < t) (hv : j ≤ v) (c : Channel) :
    gain (preference v) t c ≤ zOf c * (cut t-v)/2 - kl (forecast c) (3/4) := by
  obtain ⟨_,a⟩ := weighted_kl c (w_bounds (t/2)).1 (w_bounds (t/2)).2
  obtain ⟨b,_⟩ := weighted_kl c (q:=1/2) (by norm_num) (by norm_num)
  rw [reduction ht hv, zOf]
  linarith only [mul_nonneg ht.le a, mul_nonneg ht.le b]

theorem upper {t v : ℝ} (ht : 0 < t) (hv : j ≤ v) (c : Channel) :
    gain (preference v) t c ≤ zOf c * (cut t-v)/2 := by
  obtain ⟨a,b⟩ := forecast_bounds c
  exact (upper_refined ht hv c).trans (sub_le_self _ (kl_nonneg
    (by linarith) (by linarith) (by norm_num) (by norm_num)))

theorem strictly_losing {t v : ℝ} (ht : 0 < t) (hv : cut t ≤ v)
    (c : Channel) (hz : 0 < zOf c) : gain (preference v) t c < 0 := by
  obtain ⟨a,b⟩ := forecast_bounds c
  have hx : forecast c ≠ 3/4 := by
    rw [forecast_identity]
    rw [zOf] at hz
    linarith
  have hp := kl_pos (by linarith : 0 ≤ forecast c) (by linarith)
    (by norm_num) (by norm_num) hx
  apply lt_of_le_of_lt (upper_refined ht ((cut_bounds ht).1.le.trans hv) c)
  have hn := mul_nonpos_of_nonneg_of_nonpos hz.le (sub_nonpos.mpr hv)
  linarith only [hn,hp]

end
end SensorCutoff
