module
public import FepSketches.compositions.nonlinear_sensor
public import FepSketches.compositions.average_control

@[expose] public section

/-!
# An exact average EFE for a nonlinear partially observed plant

The posterior need never be rounded. Under square-root feedback, its
expected distance from the interval [1/4,3/4] falls by a factor of 3/20.
This gives a finite bound on the *total* expected divergence from the
preferred fair report, uniform over every horizon and initial law.
-/

namespace FEPComposed.NonlinearAverage

open FEP FEP.FiniteInformation FEPComposed.NonlinearSensor
open FEPComposed.BeliefPOMDP FEPComposed.ContinuousGate FEPComposed.AverageControl
open FEPComposed.DiscountedControl (Policy feedback)
open Filter
open scoped Topology

noncomputable section

/-- The discount field is unused in the undiscounted recursion. -/
def plant := process (system 0 le_rfl zero_lt_one)

def gain : ℝ := entropy (sensor.row true)

def potential (b : Belief Bool) : ℝ := 4/85 * band b

theorem band_bounds (b : Belief Bool) : band b ∈ Set.Icc (0:ℝ) (1/4) := by
  have h : b.val true ∈ Set.Icc (0:ℝ) 1 := (law b).mass_mem_Icc true
  refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
  rw [sub_le_iff_le_add, abs_le]
  constructor <;> linarith [h.1, h.2]

theorem potential_bounds (b : Belief Bool) : potential b ∈ Set.Icc (0:ℝ) (1/85) := by
  unfold potential
  constructor <;> linarith [(band_bounds b).1, (band_bounds b).2]

theorem high (p : ℝ) (h : 0 < 1 + 2*p) :
    (1/4+p/2) * (3*p/(1+2*p)-3/4) = 3/8*(p-1/2) := by
  rw [show 1/4+p/2 = 1/4 * (1+2*p) by ring, mul_assoc, mul_sub, mul_div_cancel₀ _ h.ne']
  ring

theorem low (p : ℝ) (h : 0 < 3 - 2*p) :
    (1-(1/4+p/2)) * (p/(3-2*p)-1/4) = 3/8*(p-1/2) := by
  rw [show 1-(1/4+p/2) = 1/4 * (3-2*p) by ring, mul_assoc, mul_sub, mul_div_cancel₀ _ h.ne']
  ring

theorem weighted_band (p : ℝ) (lo : 1/5 ≤ p) (hi : p ≤ 4/5) :
    (1/4+p/2) * max 0 (|readout true p - 1/2| - 1/4) +
    (1-(1/4+p/2)) * max 0 (|readout false p - 1/2| - 1/4) =
      3/8*|p-1/2| := by
  have hp : 0 < 1 + 2*p := by linarith
  have hn : 0 < 3 - 2*p := by linarith
  have h₁ : 1/4 ≤ 3*p/(1+2*p) := (le_div_iff₀ hp).mpr (by linarith)
  have h₀ : p/(3-2*p) ≤ 3/4 := (div_le_iff₀ hn).mpr (by linarith)
  have h (x : ℝ) (hx : 1/4 ≤ x) :
      max 0 (|x-1/2| - 1/4) = max 0 (x-3/4) := by
    rcases le_total x (1/2) with k|k
    · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
    rw [abs_of_nonneg (by linarith), show x-1/2-1/4 = x-3/4 by ring]
  have k (x : ℝ) (hx : x ≤ 3/4) :
      max 0 (|x-1/2| - 1/4) = max 0 (-(x-1/4)) := by
    rw [show |x-1/2| = |(1-x)-1/2| by rw [show 1-x-1/2 = -(x-1/2) by ring, abs_neg],
      h (1-x) (by linarith), show 1-x-3/4 = -(x-1/4) by ring]
  simp only [readout, ite_true, Bool.false_eq_true, ite_false]
  rw [h _ h₁, k _ h₀, mul_max_of_nonneg _ _ (by linarith : 0 ≤ 1/4+p/2),
    mul_max_of_nonneg _ _ (by linarith : 0 ≤ 1-(1/4+p/2)),
    mul_zero, mul_zero, mul_neg, high p hp, low p hn]
  rcases le_total p (1/2) with ht|ht
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonpos (by linarith)]
    ring
  rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonneg (by linarith)]
  ring

theorem expected_band (b : Belief Bool) (u : Intensity) :
    expect plant band b u = 3/8*|signal b u - 1/2| := by
  rw [expect, Fintype.sum_bool]
  simp only [plant, process, band, report_true, report_false, bayes, response]
  exact weighted_band _ (signal_bounds b u).1 (signal_bounds b u).2

theorem band_decay (b : Belief Bool) :
    expect plant band b (myopic b) = 3/20 * band b := by
  rw [expected_band, displacement]
  ring

theorem entropy_penalty (q : ℝ) (hq : 0 < q) (hl : q < 1) :
    q * Real.log (2*q) + (1-q)*Real.log (2*(1-q)) ≤ (2*q-1)^2 := by
  have a1 : q * Real.log (2*q) ≤ q*(2*q-1) := by
    have a := Real.log_le_sub_one_of_pos (by linarith : 0 < 2*q)
    exact mul_le_mul_of_nonneg_left a hq.le
  have a2 := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (by linarith : 0 < 2*(1-q))) (sub_nonneg.mpr hl.le)
  linarith only [a1, a2]

theorem floor_cost (b : Belief Bool) (u : Intensity) : gain ≤ plant.stage b u := by
  rw [plant, stage_kl]
  exact le_add_of_nonneg_left (finiteKL_nonneg _ _)

theorem excess (b : Belief Bool) (u : Intensity) :
    plant.stage b u - gain ≤ |signal b u - 1/2|^2 := by
  obtain ⟨hl,hu⟩ := response_bounds b u
  have ha : 0 < response b u := by linarith
  have hb : response b u < 1 := by linarith
  have h := entropy_penalty _ ha hb
  rw [Real.log_mul (by norm_num) ha.ne', Real.log_mul (by norm_num) (sub_pos.mpr hb).ne',
    show 2*response b u-1 = signal b u - 1/2 by unfold response; ring] at h
  rw [plant, stage_formula, gain, add_sub_cancel_right, sq_abs]
  unfold Real.negMulLog
  linarith only [h]

theorem allowance (d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 1/4) :
    (2/5*d)^2 + 4/85*(3/20*d) ≤ 4/85*d := by
  have h := mul_le_mul_of_nonneg_left hd' hd
  nlinarith [sq_nonneg d]

theorem drift (b : Belief Bool) :
    step plant potential b (myopic b) ≤ gain + potential b := by
  have h := excess b (myopic b)
  rw [displacement] at h
  have he : expect plant potential b (myopic b) = 4/85 * (3/20 * band b) := by
    rw [← band_decay, expect, expect, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun y _ ↦ mul_left_comm _ _ _)
  rw [step, he, potential]
  linarith only [h, allowance _ (band_bounds b).1 (band_bounds b).2]

theorem history_floor (π : Policy (Belief Bool) Intensity Bool) (n : ℕ) (b : Belief Bool) :
    n*gain ≤ total plant π n b := by
  have h : ∀ b a, gain + (0 : Belief Bool → ℝ) b ≤ step plant 0 b a := by
    intro b a
    simpa [step, expect] using floor_cost b a
  simpa using lower plant gain 0 0 (fun _ ↦ le_rfl) h π n b

theorem cumulative (n : ℕ) (b : Belief Bool) :
    total plant (feedback myopic) n b ≤ n*gain + potential b := by
  simpa only [sub_zero] using upper plant gain 0 potential
    (fun x ↦ (potential_bounds x).1) (feedback myopic) (fun _ x ↦ drift x) n b

theorem uniform_regret (π : Policy (Belief Bool) Intensity Bool) (n : ℕ) (b : Belief Bool) :
    total plant (feedback myopic) n b - total plant π n b ≤ 1/85 := by
  linarith only [cumulative n b, history_floor π n b, (potential_bounds b).2]

theorem exact_in_band (b : Belief Bool) (h : band b = 0) (n : ℕ) :
    total plant (feedback myopic) n b = n * gain := by
  apply le_antisymm _ (history_floor _ n b)
  simpa [potential, h] using cumulative n b

theorem optimal (b : Belief Bool) :
    Tendsto (average plant (feedback myopic) b) atTop (𝓝 gain) :=
  limit_of_bounds plant gain 0 (potential b) _ b
    (fun n ↦ by rw [add_zero]; exact history_floor _ _ _) (fun n ↦ cumulative n b)

theorem unbeatable (b : Belief Bool) (r : ℝ) (hr : r < gain) :
    ∀ᶠ n : ℕ in atTop, ∀ π : Policy (Belief Bool) Intensity Bool,
      r < average plant π b n := by
  filter_upwards [(affine_limit gain 0).eventually (lt_mem_nhds hr)] with n hn
  intro π
  exact lt_of_lt_of_le hn (div_le_div_of_nonneg_right
    ((add_zero _).trans_le (history_floor π n b)) (Nat.cast_nonneg n))

end

end FEPComposed.NonlinearAverage
