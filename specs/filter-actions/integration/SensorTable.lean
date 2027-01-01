import BeliefTable
import MemorySensor
import PriceCutoff

/-!
# A finite controller for the continuing sensor

Initialize a grid index once, then look up both the nonlinear command and
the vector forecast, changing the index on each report. Compare its true
expected cost with the optimum among all history-dependent joint policies.
The table stores real actions. Its existence does not give a numerical
algorithm for solving the bias equation.
-/

namespace FilterActions.SensorTable

open FEPComposed FEPComposed.AverageControl FEPComposed.ContinuousGate
open FEPComposed.DiscountedControl (Policy)
open FilterActions.ForecastChoice FilterActions.BeliefTable
open FilterActions.Examples FilterActions.MemorySensor
open Filter
open scoped Topology NNReal

noncomputable section

abbrev Act := Intensity × (Bool → ℝ)
abbrev Device (n : ℕ) := Table (Fin (n+1)) Act Bool

def radius (n : ℕ) : ℝ := (49/38)/(n:ℝ)

def error (w K : ℝ) (n : ℕ) : ℝ := 2*K*radius n + w*(radius n)^2

theorem balance (n : ℕ) :
    30/49 * radius n + 1/(2*(n:ℝ)) = radius n := by
  unfold radius
  by_cases h : n = 0
  · simp [h]
  field_simp
  ring

theorem start (n : ℕ) (hn : 0 < n) (b : State) :
    dist b (point n hn (index n b)) ≤ radius n := by
  apply (round_bound n hn b).trans
  unfold radius
  have hp : 0 < (n:ℝ) := by positivity
  rw [div_le_div_iff₀ (by positivity) hp]
  linarith

theorem joint_contract (w : ℝ) (b c : State) (a : Act) (y : Bool) :
    dist ((PriceSolution.joint w).update b a y) ((PriceSolution.joint w).update c a y)
      ≤ 30/49 * dist b c := contract w b c a.1 y

theorem centered_bound (K : ℝ≥0) (v : State → ℝ) (hz : v SensorLimit.center = 0)
    (hv : LipschitzWith K v) (b : State) : |v b| ≤ (K:ℝ)/2 := by
  have ht := hv.dist_le_mul b SensorLimit.center
  rw [hz, Real.dist_eq,sub_zero,SensorStability.belief_dist] at ht
  have hd : |b.val true - SensorLimit.center.val true| ≤ 1/2 := by
    have hm : b.val true ∈ Set.Icc (0:ℝ) 1 := (BeliefPOMDP.law b).mass_mem_Icc true
    change |b.val true - 1/2| ≤ 1/2
    rw [abs_le]
    constructor <;> linarith only [hm.1,hm.2]
  exact ht.trans ((mul_le_mul_of_nonneg_left hd K.coe_nonneg).trans_eq (by ring))

def device (w : ℝ) (f : State → Intensity) (n : ℕ) (hn : 0 < n) : Device n :=
  BeliefTable.compile (PriceSolution.joint w) (point n hn) (index n)
    (VectorBelief.paired VectorBelief.feature f)

variable (w : ℝ) (hw : 0 ≤ w)

theorem certificate {g : ℝ} {v : State → ℝ} {f : State → Intensity}
    (hv : LipschitzWith (PriceSolution.bound w hw) v) (P : Solution (charged w) g v f)
    (n : ℕ) (hn : 0 < n) :
    Certificate (device w f n hn) (PriceSolution.joint w)
      (fun b j ↦ dist b (point n hn j) ≤ radius n) v
      (g + error w (PriceSolution.bound w hw) n) := by
  apply certify _ _ _ _ (30/49) _ _ (by norm_num) (balance n).le
    (round_bound n hn) (joint_contract w)
  intro b c h
  rw [joint_step]
  have ht := feedback_error _ (PriceSolution.stable w hw) hv P b c
  have hk := (PriceSolution.bound w hw).coe_nonneg
  have hl := mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hk)
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h 2) hw
  unfold error
  linarith only [ht,hl,hs]

/-- One table per resolution suffices for every horizon and initial law.
The comparison permits a different competing policy at each horizon. -/
theorem finite_memory :
    let K : ℝ := PriceSolution.bound w hw
    ∃ T : ∀ n : ℕ, 0 < n → Device n, ∀ n hn b t,
      let π : Policy State Act Bool := control (T n hn) (index n b)
      (∀ σ, total (PriceSolution.joint w) π t b - total (PriceSolution.joint w) σ t b ≤
        t * error w K n + K) ∧
      |total (PriceSolution.joint w) π t b - t * PriceCutoff.value w| ≤
        t * error w K n + K := by
  let K := PriceSolution.bound w hw
  obtain ⟨v,g,f,hz,hv,P⟩ := PriceSolution.continuous_solution w hw SensorLimit.center
  obtain ⟨v',f',Q⟩ := PriceCutoff.solved w hw
  have he := unique_gain P SensorLimit.center Q
  have S := PriceSolution.transfer w hw P
  have hL (b : State) := (abs_le.mp (centered_bound K v hz hv b)).1
  have hR (b : State) := (abs_le.mp (centered_bound K v hz hv b)).2
  refine ⟨device w f, ?_⟩
  intro n hn b t
  have H := certificate w hw hv P n hn
  let π : Policy State Act Bool := control (device w f n hn) (index n b)
  have hb := start n hn b
  constructor
  · intro σ
    have h := regret H S hL hR (index n b) b hb σ t
    linarith only [h]
  rw [abs_le,← he]
  have h₁ := lower _ _ _ _ hR S.optimal π t b
  have h₂ := total_bound H (index n b) b hb _ hL t
  have h₃ : 0 ≤ (t:ℝ) * error w K n := by
    unfold error radius
    positivity
  constructor <;> linarith only [h₁,h₂,h₃,hL b,hR b]

theorem error_limit (K : ℝ) : Tendsto (error w K) atTop (𝓝 0) := by
  have ht : Tendsto radius atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  unfold error
  simpa only [mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero]
    using (ht.const_mul (2*K)).add ((ht.pow 2).const_mul w)

include hw in
/-- Resolution and horizon can grow at unrelated rates, and the initial
belief can change along the sequence. -/
theorem simultaneous_limit :
    ∃ T : ∀ n : ℕ, 0 < n → Device n, ∀ (N t : ℕ → ℕ) (hp : ∀ k, 0 < N k),
      Tendsto N atTop atTop → Tendsto t atTop atTop → ∀ b : ℕ → State,
      Tendsto (fun k ↦ average (PriceSolution.joint w)
        (control (T (N k) (hp k)) (index (N k) (b k))) (b k) (t k))
          atTop (𝓝 (PriceCutoff.value w)) := by
  obtain ⟨T,hT⟩ := finite_memory w hw
  refine ⟨T, ?_⟩
  intro N t hp hN ht b
  let K : ℝ := PriceSolution.bound w hw
  have hc := ((error_limit w K).comp hN).add
    ((tendsto_const_div_atTop_nhds_zero_nat K).comp ht)
  rw [add_zero] at hc
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) _ hc
  filter_upwards [ht.eventually (eventually_gt_atTop (0:ℕ))] with k hk
  have hr : (0:ℝ) < t k := by exact_mod_cast hk
  rw [Real.dist_eq,average,div_sub' hr.ne',abs_div,abs_of_pos hr,div_le_iff₀ hr]
  have h := (hT (N k) (hp k) (b k) (t k)).2
  apply h.trans
  simp only [Function.comp_apply]
  field_simp
  linarith

end

end FilterActions.SensorTable
