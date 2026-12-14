import PreferenceChannel

/-!
# Parity reports with arbitrary independent flip probability

The hidden bit is fair. A fair first report and its parity with the hidden
bit determine the second report before a flip with probability e. Each
single-report preference is fair. The joint preference must be positive
at every report pair because the forecast is uniform even at e = 0 or 1.
All costs are measured in nats.
-/

namespace VariableChannel
open FEP FEP.FiniteInformation
open PreferenceChannel (fair kernel forecast cost)
noncomputable section

/-- Mutual information between the hidden bit and the report pair. -/
def signal (e : ℝ) := Real.log 2 + e * Real.log e + (1 - e) * Real.log (1 - e)

variable (e : ℝ) (he : e ∈ Set.Icc (0 : ℝ) 1)

/-- The two admissible parities have total conditional masses 1 - e and e. -/
def reports (x : Bool) : FiniteLaw (Bool × Bool) where
  mass yz := if (yz.1 == yz.2) = (!x) then (1 - e) / 2 else e / 2
  nonneg _ := by split <;> linarith [he.1, he.2]
  sum_one := by
    cases x <;> norm_num [Fintype.sum_prod_type, Fintype.sum_bool] <;> ring

theorem fair_first (x : Bool) : (reports e he x).fstMarginal = fair := by
  apply FiniteLaw.ext_mass
  funext y
  cases x <;> cases y <;>
    norm_num [FiniteLaw.fstMarginal, Fintype.sum_bool, reports, fair] <;> ring

theorem fair_second (x : Bool) : (reports e he x).sndMarginal = fair := by
  apply FiniteLaw.ext_mass
  funext z
  cases x <;> cases z <;>
    norm_num [FiniteLaw.sndMarginal, Fintype.sum_bool, reports, fair] <;> ring

theorem uniform_pair (yz : Bool × Bool) : forecast (reports e he) yz = 1 / 4 := by
  obtain ⟨y,z⟩ := yz
  unfold forecast
  rw [FiniteKernel.predictive_mass]
  cases y <;> cases z <;> norm_num [kernel, fair, reports, Fintype.sum_bool] <;> ring

/-- Separate costs minus the joint cost, with the same cost functional as
the fixed-noise channel. -/
def delta (p : FiniteLaw (Bool × Bool)) : ℝ :=
  cost (fun x => (reports e he x).fstMarginal) fair +
  cost (fun x => (reports e he x).sndMarginal) fair - cost (reports e he) p

private theorem single_cost : cost (fun _ => fair) fair = entropy fair := by
  have H : forecast (fun _ => fair) = fair := by
    apply FiniteLaw.ext_mass
    funext y
    change FiniteKernel.predictive fair (kernel (fun _ => fair)) y = fair y
    rw [FiniteKernel.predictive_mass]
    norm_num [kernel, fair, Fintype.sum_bool]
  rw [cost, H, finiteKL_self]
  simp only [zero_add, ← Finset.sum_mul, fair.sum_one, one_mul]

/-- The weight cancels the logarithm at zero. No interior-noise assumption. -/
private theorem half_log (r : ℝ) :
    r / 2 * Real.log (r / 2) = r / 2 * (Real.log r - Real.log 2) := by
  by_cases h : r = 0
  · simp [h]
  · rw [Real.log_div h (by norm_num)]

theorem conditional_entropy (x : Bool) :
    entropy (reports e he x) = Real.log 2 - e * Real.log e - (1-e) * Real.log (1-e) := by
  cases x <;>
    simp only [entropy, Real.negMulLog_eq_neg, Fintype.sum_prod_type, Fintype.sum_bool,
      reports, Bool.not_false, Bool.not_true] <;>
    norm_num <;> simp only [half_log] <;> ring

theorem forecast_entropy : entropy (forecast (reports e he)) = 2 * Real.log 2 := by
  simp only [entropy, Real.negMulLog_eq_neg, Fintype.sum_prod_type, Fintype.sum_bool,
    uniform_pair]
  have l4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  norm_num [Real.log_div, Real.log_inv, l4]
  ring

/-- The entropy reduction of the hidden bit read through the joint report. -/
theorem signal_eq :
    signal e = entropy (forecast (reports e he)) - ∑ x, fair x * entropy (reports e he x) := by
  simp only [forecast_entropy, conditional_entropy, ← Finset.sum_mul, fair.sum_one, signal]
  ring

/-- Noise changes only the information term. The separate reports are fair,
and the joint forecast is fixed. -/
theorem delta_eq (p : FiniteLaw (Bool × Bool)) :
    delta e he p = signal e - finiteKL (forecast (reports e he)) p := by
  have h : entropy fair = Real.log 2 := by
    norm_num [entropy, Real.negMulLog_eq_neg, fair, Fintype.sum_bool, Real.log_div, Real.log_inv]
    ring
  simp only [delta, fair_first, fair_second, single_cost, h]
  rw [cost, signal_eq e he, forecast_entropy]
  ring

/-- The exact cost difference for any positive joint preference. The
product is the product of the four preference-to-forecast ratios. -/
theorem four_delta_law (p : FiniteLaw (Bool × Bool)) (hp : ∀ u, 0 < p u) :
    delta e he p = signal e + Real.log ((4 * p (false,false)) * (4 * p (false,true)) *
      (4 * p (true,false)) * (4 * p (true,true))) / 4 := by
  have pos (u : Bool × Bool) : 0 < 4 * p u := mul_pos (by norm_num) (hp u)
  have h4 : (4:ℝ) ≠ 0 := by norm_num
  have l4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [delta_eq, finiteKL_eq_crossEntropy_sub_entropy _ _ hp, forecast_entropy]
  rw [Real.log_mul (mul_pos (mul_pos (pos _) (pos _)) (pos _)).ne' (pos _).ne',
      Real.log_mul (mul_pos (pos _) (pos _)).ne' (pos _).ne',
      Real.log_mul (pos _).ne' (pos _).ne']
  simp only [crossEntropy, Fintype.sum_prod_type, Fintype.sum_bool, uniform_pair,
    Real.log_mul h4 (hp _).ne', l4]
  ring

theorem quarter_reports (h : (1 : ℝ) / 4 ∈ Set.Icc (0 : ℝ) 1) :
    reports (1 / 4) h = PreferenceChannel.reports := by
  funext x
  apply FiniteLaw.ext_mass
  funext yz
  simp only [reports, PreferenceChannel.reports]
  split <;> norm_num

/-- Replacing the noise by a quarter gives the original channel exactly. -/
theorem quarter_delta (h : (1 : ℝ) / 4 ∈ Set.Icc (0 : ℝ) 1)
    (p : FiniteLaw (Bool × Bool)) :
    delta (1 / 4) h p = PreferenceChannel.delta p := by
  simp only [delta, quarter_reports, PreferenceChannel.delta]

end
end VariableChannel
