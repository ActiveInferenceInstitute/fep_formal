import InformationPrice
import Mathlib.Analysis.Complex.Trigonometric

/-! The posterior tilt uses the row identity at half the original price. -/

namespace SensorCutoff
noncomputable section
open Real InformationPrice

def j : ℝ := log 3
def start : ℝ := 4*h
def k (t : ℝ) : ℝ := 2 * value (t/2)
def tilt (t : ℝ) : ℝ := 1 - 2 * w (t/2)
def cut (t : ℝ) : ℝ := j + 2 * k t

theorem tilt_eq (t : ℝ) : tilt t = tanh (h/t) := by
  have hp := exp_pos (h/t)
  rw [tilt, w, show h / (t/2) = h/t + h/t by ring, exp_add, tanh_eq, exp_neg]
  field_simp
  ring

theorem k_eq {t : ℝ} (ht : 0 < t) : k t = t * log (cosh (h/t)) := by
  have hc : cosh (h/t) = exp (h/t) * ((1 + exp (-h / (t/2))) / 2) := by
    rw [cosh_eq, show -h / (t/2) = -(h/t) + -(h/t) by ring, exp_add, exp_neg]
    have hp := exp_pos (h/t)
    field_simp
  rw [hc, log_mul (exp_pos _).ne' (by positivity), log_exp, k, value]
  field_simp

theorem tilt_bounds {t : ℝ} (ht : 0 < t) : 0 < tilt t ∧ tilt t < 1 := by
  have ha := w_lt_half (half_pos ht)
  have hb := (w_bounds (t/2)).1
  rw [tilt]
  constructor <;> linarith

theorem h_bounds : 0 < h ∧ h < 1 := by
  rw [h]
  refine ⟨log_pos (by norm_num), ?_⟩
  linarith [log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2) (by norm_num)]

theorem k_bounds {t : ℝ} (ht : 0 < t) : 0 < k t ∧ k t < h := by
  have hneg : -h / (t/2) < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos h_bounds.1) (half_pos ht)
  have he := exp_lt_one_iff.mpr hneg
  have hn := log_neg (by positivity : 0 < (1 + exp (-h / (t/2))) / 2) (by linarith)
  refine ⟨mul_pos (by norm_num) (value_pos (half_pos ht)), ?_⟩
  rw [k, value]
  linarith only [mul_neg_of_pos_of_neg ht hn]

theorem cut_bounds {t : ℝ} (ht : 0 < t) : j < cut t ∧ cut t < start := by
  have hu := log_lt_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) < 2*2)
  rw [log_mul (by norm_num) (by norm_num), ← h, ← j] at hu
  obtain ⟨a,b⟩ := k_bounds ht
  rw [cut, start]
  constructor <;> linarith

theorem high_preference {v : ℝ} (hv : j ≤ v) :
    best (preference v) = 3/4 := by
  have hq : 3/4 ≤ preference v := by
    rw [preference, le_div_iff₀ (by positivity)]
    have hu := exp_le_exp.mpr hv
    rw [j, exp_log (by norm_num)] at hu
    linarith
  unfold best
  split
  · linarith
  · split
    · rfl
    · linarith

theorem log_odds (v : ℝ) : log (preference v) - log (1 - preference v) = v := by
  have hp := exp_pos v
  have ha : 1 - preference v = 1 / (1 + exp v) := by
    rw [preference]
    field_simp
    ring
  rw [ha, preference, log_div hp.ne' (by positivity),
    log_div one_ne_zero (by positivity), log_exp, log_one]
  ring

theorem high_gap {v : ℝ} (hv : j ≤ v) (c : Channel) :
    gap (preference v) c = kl (forecast c) (3/4) - (1-p c) * (j-v) / 2 := by
  have hj : log (3/4) - log (1-3/4) = j := by
    rw [← log_div (by norm_num : (3:ℝ)/4 ≠ 0) (by norm_num), j]
    norm_num
  obtain ⟨u,w'⟩ := preference_bounds v
  rw [gap, high_preference hv, three_point (by norm_num : (0:ℝ) < 3/4) (by norm_num)
    u w', forecast_identity]
  have hh : (log (3/4) - log (preference v)) -
      (log (1-3/4) - log (1-preference v)) = j-v := by
    linarith only [hj,log_odds v]
  rw [hh]
  ring

end
end SensorCutoff
