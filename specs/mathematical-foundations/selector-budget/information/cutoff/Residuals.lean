import InformationPrice

/-!
# Binary KL and the two losses in the tilted sensor

This file uses the same Bernoulli divergence as the priced sensor. A numerator
of zero contributes exactly zero. Denominators in the bounds are positive.
-/

namespace SensorCutoff
noncomputable section
open Real InformationPrice

theorem term_upper {u t : ℝ} (hu : 0 ≤ u) (ht : 0 < t) :
    term u t ≤ u * (u / t - 1) := by
  rcases hu.eq_or_lt with he | hp
  · simp [← he, term]
  · exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hp ht)) hu

/-- The KL to chi-squared bound, including observations at either endpoint. -/
theorem binary_upper {u t : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (ht : 0 < t) (ht' : t < 1) :
    kl u t ≤ (u - t)^2 / (t * (1-t)) := by
  have hs := sub_pos.mpr ht'
  calc
    _ ≤ u * (u / t - 1) + (1-u) * ((1-u) / (1-t) - 1) :=
      add_le_add (term_upper hu ht) (term_upper (sub_nonneg.mpr hu') hs)
    _ = _ := by
      field_simp
      ring

/-- Posterior probability of S=1 given A=0 for the proposed policy. -/
def posterior (s z : ℝ) : ℝ := 1/2 - z*s / (2 * (1-z))

theorem posterior_bounds {s z : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hz : 0 ≤ z) (hz' : z ≤ 1/2) : 0 ≤ posterior s z ∧ posterior s z ≤ 1 := by
  have hd : 0 < 2 * (1-z) := by linarith
  rw [posterior]
  constructor
  · rw [sub_nonneg, div_le_iff₀ hd]
    nlinarith
  · have hh := div_nonneg (mul_nonneg hz hs) hd.le
    linarith

theorem forecast_residual {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1/2) :
    kl (3/4 - z/2) (3/4) ≤ 4*z^2/3 := by
  refine (binary_upper (by linarith : 0 ≤ 3/4-z/2) (by linarith)
    (by norm_num : (0:ℝ) < 3/4) (by norm_num)).trans ?_
  exact le_of_eq (by ring)

theorem posterior_residual {s z t : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hz : 0 ≤ z) (hz' : z ≤ 1/2) (ht : 0 < t) :
    t * (1-z) * kl (posterior s z) (1/2) ≤ t*z^2 / (1-z) := by
  have hd : 0 < 1-z := by linarith
  obtain ⟨a,b⟩ := posterior_bounds hs hs' hz hz'
  have hu := binary_upper a b (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  calc
    _ ≤ t * (1-z) * ((posterior s z - 1/2)^2 / (1/2 * (1-1/2))) :=
      mul_le_mul_of_nonneg_left hu (mul_pos ht hd).le
    _ = t*z^2*s^2 / (1-z) := by
      rw [posterior]
      field_simp
      ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hd.le
      exact mul_le_of_le_one_right (mul_nonneg ht.le (sq_nonneg _)) (by nlinarith)

def coefficient (t : ℝ) : ℝ := 4/3 + 2*t

theorem residual_sum {s z t : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hz : 0 ≤ z) (hz' : z ≤ 1/2) (ht : 0 < t) :
    kl (3/4-z/2) (3/4) + t*(1-z)*kl (posterior s z) (1/2) ≤ coefficient t*z^2 := by
  have hd : 0 < 1-z := by linarith
  have hb : t*z^2 / (1-z) ≤ 2*t*z^2 := by
    rw [div_le_iff₀ hd]
    have hu := mul_le_mul_of_nonneg_left
      (by linarith : 1 ≤ 2 * (1-z)) (mul_nonneg ht.le (sq_nonneg z))
    linarith only [hu]
  apply (add_le_add (forecast_residual hz hz') ((posterior_residual hs hs' hz hz' ht).trans hb)).trans
  exact le_of_eq (by rw [coefficient]; ring)

def step (t ε : ℝ) : ℝ := ε / (4 * coefficient t)

theorem step_bounds {t ε : ℝ} (ht : 0 < t) (he : 0 < ε) (he' : ε ≤ 1) :
    0 < step t ε ∧ step t ε < 1/2 := by
  have hC : 1 < coefficient t := by rw [coefficient]; linarith
  have hd : 0 < 4 * coefficient t := by linarith
  exact ⟨div_pos he hd, (div_lt_iff₀ hd).mpr (by linarith)⟩

theorem positive_slack {t ε : ℝ} (ht : 0 < t) (he : 0 < ε) :
    0 < step t ε * ε / 4 ∧
    step t ε * ε / 2 - coefficient t * (step t ε)^2 = step t ε * ε / 4 := by
  have hC : 0 < coefficient t := by rw [coefficient]; positivity
  rw [step]
  constructor
  · positivity
  · field_simp
    ring

end
end SensorCutoff
