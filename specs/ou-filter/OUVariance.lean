import probe

/-!
# Stability of scalar Q7 filtering

The first observation updates the initial variance without a prediction.
Each subsequent step predicts and then observes with unit measurement variance.
The decoded coefficients are the exact rationals defined in Q7. All arithmetic
here is real. A separate tracking theorem takes arithmetic residuals as input.
-/

namespace OUVariance

noncomputable section

/-- Unit-noise, identity-observation update. -/
def update (p : ℝ) : ℝ := p / (p + 1)

/-- One prediction followed by one update. -/
def step (a q v : ℝ) : ℝ := update (a ^ 2 * v + q)

/-- Lipschitz factor on all nonnegative input variances. -/
def rate (a q : ℝ) : ℝ := a ^ 2 / (1 + q) ^ 2

section General

variable {a b q r v w : ℝ}

theorem update_mem (hv : 0 ≤ v) : update v ∈ Set.Icc (0 : ℝ) 1 := by
  unfold update
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).2 (by linarith)⟩

theorem step_mem (a : ℝ) (hq : 0 ≤ q) (hv : 0 ≤ v) :
    step a q v ∈ Set.Icc (0 : ℝ) 1 :=
  update_mem (by positivity)

theorem update_sub (hv : 0 ≤ v) (hw : 0 ≤ w) :
    update v - update w = (v - w) / ((v + 1) * (w + 1)) := by
  have hv' : 0 < v + 1 := by positivity
  have hw' : 0 < w + 1 := by positivity
  unfold update
  field_simp
  ring

theorem step_sub (a : ℝ) (hq : 0 ≤ q) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    step a q v - step a q w =
      a ^ 2 * (v - w) / ((a ^ 2 * v + q + 1) * (a ^ 2 * w + q + 1)) := by
  unfold step
  rw [update_sub (by positivity) (by positivity)]
  ring

theorem step_strictMonoOn (ha : 0 < a) (hq : 0 ≤ q) :
    StrictMonoOn (step a q) (Set.Ici 0) := by
  intro v hv w hw hvw
  change 0 ≤ v at hv
  change 0 ≤ w at hw
  apply sub_pos.mp
  rw [step_sub a hq hw hv]
  have : 0 < w - v := sub_pos.mpr hvw
  positivity

theorem rate_nonneg (a q : ℝ) : 0 ≤ rate a q := by
  unfold rate
  positivity

theorem rate_lt_one (ha : 0 < a) (ha' : a < 1) (hq : 0 ≤ q) :
    rate a q < 1 := by
  unfold rate
  apply (div_lt_iff₀ (by positivity)).2
  nlinarith [sq_nonneg q]

theorem step_bound (a : ℝ) (hq : 0 ≤ q) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    |step a q v - step a q w| ≤ rate a q * |v - w| := by
  have dlo (x : ℝ) (hx : 0 ≤ x) : 1 + q ≤ a ^ 2 * x + q + 1 := by
    linarith [mul_nonneg (sq_nonneg a) hx]
  have den : (1 + q) ^ 2 ≤ (a ^ 2 * v + q + 1) * (a ^ 2 * w + q + 1) := by
    rw [pow_two]
    exact mul_le_mul (dlo v hv) (dlo w hw) (by positivity) (by positivity)
  rw [step_sub a hq hv hw, abs_div, abs_mul, abs_of_nonneg (sq_nonneg a),
    abs_of_pos (by positivity : 0 < (a ^ 2 * v + q + 1) * (a ^ 2 * w + q + 1))]
  unfold rate
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) den

theorem iterate_nonneg (a : ℝ) (hq : 0 ≤ q) (hv : 0 ≤ v) (n : ℕ) :
    0 ≤ (step a q)^[n] v := by
  induction n with
  | zero => exact hv
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (step_mem a hq ih).1

theorem iterate_bound (a : ℝ) (hq : 0 ≤ q) (hv : 0 ≤ v) (hw : 0 ≤ w) (n : ℕ) :
    |(step a q)^[n] v - (step a q)^[n] w| ≤ rate a q ^ n * |v - w| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (step_bound a hq (iterate_nonneg a hq hv n) (iterate_nonneg a hq hw n)).trans
      (mul_le_mul_of_nonneg_left ih (rate_nonneg a q))

/-- For an OU transition with stationary variance one, the factor is strictly
below one on the whole half-line, with no upper bound on either starting variance. -/
theorem ou_contraction (ha : 0 < a) (ha' : a < 1) (hq : q = 1 - a ^ 2)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (n : ℕ) :
    a ^ 2 / (1 + q) ^ 2 < 1 ∧
    |(step a q)^[n] v - (step a q)^[n] w| ≤ (a ^ 2 / (1 + q) ^ 2) ^ n * |v - w| := by
  have hq' : 0 ≤ q := by nlinarith
  exact ⟨rate_lt_one ha ha' hq', iterate_bound a hq' hv hw n⟩

/-- Once the first observation has been assimilated, the difference of two
predictions is affine over [0,1]. It suffices to control its two endpoints. -/
theorem parameter_bound (hq : 0 ≤ q) (hr : 0 ≤ r) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    {d : ℝ} (hzero : |q - r| ≤ d) (hone : |(a ^ 2 + q) - (b ^ 2 + r)| ≤ d) :
    |step a q v - step b r v| ≤ d / ((q + 1) * (r + 1)) := by
  have hv0 := hv.1
  have hv1 := sub_nonneg.mpr hv.2
  have diff : |(a ^ 2 * v + q) - (b ^ 2 * v + r)| ≤ d := by
    rw [show (a ^ 2 * v + q) - (b ^ 2 * v + r) =
      (1 - v) * (q - r) + v * ((a ^ 2 + q) - (b ^ 2 + r)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hv0, abs_of_nonneg hv1]
    exact (add_le_add (mul_le_mul_of_nonneg_left hzero hv1)
      (mul_le_mul_of_nonneg_left hone hv0)).trans (by linarith)
  have den : (q + 1) * (r + 1) ≤ (a ^ 2 * v + q + 1) * (b ^ 2 * v + r + 1) := by
    exact mul_le_mul (by linarith [mul_nonneg (sq_nonneg a) hv0])
      (by linarith [mul_nonneg (sq_nonneg b) hv0]) (by positivity) (by positivity)
  unfold step
  rw [update_sub (by positivity) (by positivity), abs_div,
    abs_of_pos (by positivity : 0 < (a ^ 2 * v + q + 1) * (b ^ 2 * v + r + 1))]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) den).trans
    (div_le_div_of_nonneg_right diff (by positivity))

/-- Tracking with arbitrary per-step errors. The initial discrepancy decays and
the local errors contribute a finite geometric series. -/
theorem tracking_bound (hq : 0 ≤ q) (hv : 0 ≤ v) (z : ℕ → ℝ) (n : ℕ)
    (hz : ∀ k < n, 0 ≤ z k)
    {c δ : ℝ} (hc : rate a q ≤ c) (hc' : c < 1)
    (hδ : ∀ k < n, |step a q (z k) - z (k + 1)| ≤ δ) :
    |(step a q)^[n] v - z n| ≤
      c ^ n * |v - z 0| + δ / (1 - c) * (1 - c ^ n) := by
  have hc0 := (rate_nonneg a q).trans hc
  have hc1 := sub_pos.mpr hc'
  induction n with
  | zero => simp
  | succ n ih =>
    have hkn := Nat.lt_succ_self n
    specialize ih (fun k hk => hz k (hk.trans hkn)) (fun k hk => hδ k (hk.trans hkn))
    rw [Function.iterate_succ_apply']
    calc
      _ ≤ |step a q ((step a q)^[n] v) - step a q (z n)| +
          |step a q (z n) - z (n + 1)| := abs_sub_le _ _ _
      _ ≤ c * |(step a q)^[n] v - z n| + δ :=
        add_le_add ((step_bound a hq (iterate_nonneg a hq hv n) (hz n hkn)).trans
          (mul_le_mul_of_nonneg_right hc (abs_nonneg _))) (hδ n hkn)
      _ ≤ c * (c ^ n * |v - z 0| + δ / (1 - c) * (1 - c ^ n)) + δ :=
        add_le_add_left (mul_le_mul_of_nonneg_left ih hc0) _
      _ = _ := by
        rw [pow_succ]
        field_simp
        ring

/-- The update at observation one maps even arbitrarily broad priors into the
unit interval. Every later posterior remains in that interval. -/
theorem posterior_mem (a : ℝ) (hq : 0 ≤ q) (hv : 0 ≤ v) (n : ℕ) :
    (step a q)^[n] (update v) ∈ Set.Icc (0 : ℝ) 1 := by
  cases n with
  | zero => exact update_mem hv
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact step_mem a hq (iterate_nonneg a hq (update_mem hv).1 n)

/-- A perturbation estimate independent of the prior and the horizon. The
perturbed coefficients do not have to satisfy the OU stationarity identity. -/
theorem perturbed_bound (hq : 0 ≤ q) (hr : 0 ≤ r) (hv : 0 ≤ v)
    {d c : ℝ} (hzero : |q - r| ≤ d) (hone : |(a ^ 2 + q) - (b ^ 2 + r)| ≤ d)
    (hc : rate a q ≤ c) (hc' : c < 1) (n : ℕ) :
    |(step a q)^[n] (update v) - (step b r)^[n] (update v)| ≤
      d / ((q + 1) * (r + 1)) / (1 - c) := by
  let z := fun k : ℕ => (step b r)^[k] (update v)
  have hz (k : ℕ) : z k ∈ Set.Icc (0 : ℝ) 1 := posterior_mem b hr hv k
  have hδ (k : ℕ) :
      |step a q (z k) - z (k + 1)| ≤ d / ((q + 1) * (r + 1)) := by
    rw [show z (k + 1) = step b r (z k) from Function.iterate_succ_apply' _ _ _]
    exact parameter_bound hq hr (hz k) hzero hone
  refine (tracking_bound hq (update_mem hv).1 z n (fun k _ => (hz k).1) hc hc'
    (fun k _ => hδ k)).trans ?_
  rw [show z 0 = update v from rfl, sub_self, abs_zero, mul_zero, zero_add]
  have hd := (abs_nonneg _).trans hzero
  have hc0 := (rate_nonneg a q).trans hc
  have hc1 := sub_pos.mpr hc'
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

end General

namespace Q7

open FEPProbe.Q7ContinuousOU FEPComposed.SmoothReferenceKernel

/-- Connection to the exact selected OU transition in the upstream Q7 probe. -/
theorem selected_step (v : ℝ) :
    update ((selectedDynamics.decay 1) ^ 2 * v +
      (selectedDynamics.transitionVariance 1 : ℝ)) = step a q v := by
  rw [selected_decay, selected_transitionVariance]
  rfl

/-- The scalar Joseph expression used in the runner reduces to the update
in exact arithmetic when the predicted variance is positive. -/
theorem joseph_update (p : ℝ) (hp : 0 < p) :
    (1 - p / (p + artifactR)) ^ 2 * p + (p / (p + artifactR)) ^ 2 * artifactR =
      update p := by
  rw [scalar_joseph_identity p artifactR hp (by norm_num [artifactR])]
  norm_num [artifactR, update]

theorem initial_variance : update artifactPriorCov = 1 / 2 := by
  norm_num [update, artifactPriorCov]

/-- Rational enclosure derived from the Mathlib bound on exp 1. -/
theorem decay_squared :
    1353352832366126918 / 10 ^ 19 ≤ a ^ 2 ∧ a ^ 2 ≤ 1353352832366126920 / 10 ^ 19 := by
  have he := abs_sub_le_iff.mp Real.exp_one_near_20
  have hlo : 363916618873 / 133877442384 - 1 / 10 ^ 20 ≤ Real.exp 1 := by linarith
  have hhi : Real.exp 1 ≤ 363916618873 / 133877442384 + 1 / 10 ^ 20 := by linarith
  have ha := one_div_le_one_div_of_le (Real.exp_pos _) hhi
  have hb := one_div_le_one_div_of_le (by norm_num) hlo
  rw [a, Real.exp_neg, ← one_div]
  constructor
  · exact le_trans (by norm_num) (pow_le_pow_left₀ (by positivity) ha 2)
  · exact le_trans (pow_le_pow_left₀ (by positivity) hb 2) (by norm_num)

theorem noise_lower : 86 / 100 ≤ q := by
  unfold q
  linarith [decay_squared.2]

theorem contraction_factor : rate a q ≤ 1 / 25 := by
  have den := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 + 86 / 100)
    (add_le_add_right noise_lower 1) 2
  have hq : 0 < q := lt_of_lt_of_le (by norm_num) noise_lower
  unfold rate
  apply (div_le_iff₀ (by positivity)).2
  linarith [decay_squared.2]

theorem prediction_endpoints :
    |q - artifactQ| ≤ 11 / 10 ^ 18 ∧
      |(a ^ 2 + q) - (artifactF ^ 2 + artifactQ)| ≤ 11 / 10 ^ 18 := by
  unfold q artifactF artifactQ
  constructor
  · rw [abs_sub_le_iff]
    constructor <;> linarith [decay_squared.1, decay_squared.2]
  · rw [abs_sub_le_iff]
    constructor <;> linarith

theorem coefficient_step_error :
    (11 / 10 ^ 18) / ((q + 1) * (artifactQ + 1)) ≤ 32 / 10 ^ 19 := by
  have hq : 0 < q := lt_of_lt_of_le (by norm_num) noise_lower
  unfold artifactQ
  apply (div_le_iff₀ (by positivity)).2
  linarith [noise_lower]

/-- Only the two transition coefficients are replaced by their decoded
binary64 values. The prior is arbitrary and all operations are over ℝ. -/
theorem decoded_variance_bound {v : ℝ} (hv : 0 ≤ v) (n : ℕ) :
    |(step a q)^[n] (update v) - (step artifactF artifactQ)^[n] (update v)| ≤
      1 / (3 * 10 ^ 17) := by
  have hq : 0 ≤ q := le_trans (by norm_num) noise_lower
  have hr : 0 ≤ artifactQ := by norm_num [artifactQ]
  refine (perturbed_bound hq hr hv prediction_endpoints.1 prediction_endpoints.2
    contraction_factor (by norm_num) n).trans ?_
  exact (div_le_div_of_nonneg_right coefficient_step_error (by norm_num)).trans (by norm_num)

/-- Conditional arithmetic estimate for an externally supplied sequence.
The residual is measured against exact real arithmetic on the decoded inputs. -/
theorem residual_bound {v δ : ℝ} (hv : 0 ≤ v) (z : ℕ → ℝ)
    (n : ℕ) (hz : ∀ k < n, z k ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ k < n, |step artifactF artifactQ (z k) - z (k + 1)| ≤ δ) :
    |(step a q)^[n] (update v) - z n| ≤
      (1 / 25) ^ n * |update v - z 0| +
      (32 / 10 ^ 19 + δ) / (1 - 1 / 25) * (1 - (1 / 25) ^ n) := by
  have hq : 0 ≤ q := le_trans (by norm_num) noise_lower
  have hr : 0 ≤ artifactQ := by norm_num [artifactQ]
  refine tracking_bound hq (update_mem hv).1 z n (fun k hk => (hz k hk).1)
    contraction_factor (by norm_num) ?_
  intro k hk
  refine (abs_sub_le _ (step artifactF artifactQ (z k)) _).trans ?_
  exact add_le_add ((parameter_bound hq hr (hz k hk) prediction_endpoints.1
    prediction_endpoints.2).trans coefficient_step_error) (hδ k hk)

/-- An exact rational tolerance for any finite variance record passing these
local checks. No assumption is made about entries beyond the last observation. -/
theorem record_bound {v : ℝ} (hv : 0 ≤ v) (z : ℕ → ℝ) (n : ℕ)
    (hinit : |update v - z 0| ≤ 1 / 10 ^ 16)
    (hz : ∀ k < n, z k ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ k < n, |step artifactF artifactQ (z k) - z (k + 1)| ≤ 1 / 10 ^ 16) :
    |(step a q)^[n] (update v) - z n| ≤ 11 / 10 ^ 17 := by
  refine (residual_bound hv z n hz hδ).trans ?_
  have h := mul_le_mul_of_nonneg_left hinit (by positivity : (0 : ℝ) ≤ (1 / 25) ^ n)
  linarith [show (0 : ℝ) ≤ (1 / 25) ^ n by positivity]

end Q7

end

end OUVariance
