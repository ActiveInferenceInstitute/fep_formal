import PriceSolution

/-!
# Quantizing the binary posterior for active sensing

Fix the same applied intensity and the same realized report for both
updates. Their distance shrinks by a factor of at most 30/49. This
pathwise estimate differs from the contraction in expectation used to
prove existence of a bounded bias. The rounded posterior also determines
the unrestricted vector forecast and its exact quadratic penalty.
-/

namespace FilterActions.MemorySensor

open FEPComposed FEPComposed.ContinuousGate FEPComposed.BeliefPOMDP
open FEPComposed.NonlinearSensor FEPComposed.SensorStability
open FilterActions.ForecastChoice FilterActions.Examples

noncomputable section

theorem denominator_floor (b : State) (u : Intensity) (y : Bool) :
    7/5 ≤ denominator y (signal b u) := by
  obtain ⟨hl, hr⟩ := signal_bounds b u
  unfold denominator
  split <;> linarith

theorem update_distance (w : ℝ) (b c : State) (u : Intensity) (y : Bool) :
    dist ((charged w).update b u y) ((charged w).update c u y) =
      3 * (2/5 * dist b c) /
        (denominator y (signal b u) * denominator y (signal c u)) := by
  have hb := denominator_pos y b u
  have hc := denominator_pos y c u
  have he : readout y (signal b u) - readout y (signal c u) =
      3 * (signal b u - signal c u) /
        (denominator y (signal b u) * denominator y (signal c u)) := by
    cases y <;> simp only [denominator, readout, Bool.false_eq_true, ite_false, ite_true]
      at hb hc ⊢ <;> rw [div_sub_div _ _ hb.ne' hc.ne'] <;> ring
  rw [belief_dist]
  change |(posterior (system 0 le_rfl zero_lt_one) b u y).val true -
    (posterior (system 0 le_rfl zero_lt_one) c u y).val true| = _
  rw [bayes, bayes, he, abs_div, abs_of_pos (mul_pos hb hc), abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 3), signal_dist]

theorem contract (w : ℝ) (b c : State) (u : Intensity) (y : Bool) :
    dist ((charged w).update b u y) ((charged w).update c u y) ≤ 30/49 * dist b c := by
  rw [update_distance]
  have h := mul_le_mul (denominator_floor b u y) (denominator_floor c u y)
    (by norm_num) (denominator_pos y b u).le
  apply (div_le_div_of_nonneg_left (by positivity) (by norm_num) h).trans_eq
  ring

/-- The one-hot feature errors have opposite signs. Their coupled
quadratic form is exactly the squared distance between beliefs. -/
theorem forecast_quad (b c : State) :
    VectorControl.quad VectorBelief.weight
      (VectorBelief.forecast VectorBelief.feature c -
        VectorBelief.forecast VectorBelief.feature b) = dist b c ^ 2 := by
  rw [belief_dist, sq_abs]
  change _ = (law b true - law c true) ^ 2
  simp [VectorControl.quad, VectorBelief.weight, VectorControl.coupled,
    VectorControl.diagonal, VectorBelief.forecast, VectorControl.mean,
    FEP.VariationalDuality.expectation, VectorBelief.feature, false_mass]
  ring

theorem joint_step (w : ℝ) (v : State → ℝ) (f : State → Intensity) (b c : State) :
    AverageControl.step (PriceSolution.joint w) v b (VectorBelief.paired VectorBelief.feature f c) =
      AverageControl.step (charged w) v b (f c) + w * dist b c ^ 2 := by
  rw [PriceSolution.separation, ← forecast_quad]
  rfl

def binary (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) : State :=
  ⟨fun y ↦ if y then p else 1 - p, by
    intro y
    cases y
    · exact sub_nonneg.mpr hp.2
    · exact hp.1, by simp⟩

/-- The uniform factor is sharp. Along the zero-intensity, true-report
branch the distance ratio tends to 30/49 at the zero-mass endpoint. -/
theorem sharp (w k : ℝ) (hk : ∀ (b c : State) (u : Intensity) (y : Bool),
    dist ((charged w).update b u y) ((charged w).update c u y) ≤ k * dist b c) :
    30/49 ≤ k := by
  let u : Intensity := ⟨0, by norm_num⟩
  let c := binary 0 (by norm_num)
  have h (x : ℝ) (hx : x ∈ Set.Ioc (0:ℝ) 1) : 30 ≤ k * (49 + 28*x) := by
    let b := binary x ⟨hx.1.le, hx.2⟩
    have hd : dist b c = x := by
      rw [belief_dist]
      change |x - 0| = x
      rw [sub_zero, abs_of_pos hx.1]
    have hs := hk b c u true
    rw [update_distance, hd, div_le_iff₀
      (mul_pos (denominator_pos true b u) (denominator_pos true c u))] at hs
    simp only [denominator, signal, b, c, binary, u, ite_true] at hs
    apply (mul_le_mul_iff_left₀ hx.1).mp
    linarith only [hs]
  have cl : IsClosed {x : ℝ | 30 ≤ k * (49 + 28*x)} :=
    isClosed_le continuous_const (by fun_prop)
  have hz : 0 ∈ closure (Set.Ioc (0:ℝ) 1) := by rw [closure_Ioc zero_ne_one]; norm_num
  have hn : 30 ≤ k * (49 + 28*0) := closure_minimal (fun x hx ↦ h x hx) cl hz
  linarith only [hn]

def point (n : ℕ) (hn : 0 < n) (i : Fin (n+1)) : State :=
  binary ((i.val : ℝ) / n) ⟨by positivity,
    (div_le_one (by positivity : (0:ℝ) < n)).mpr (by exact_mod_cast Nat.le_of_lt_succ i.isLt)⟩

/-- Round to the nearest index, with half-integers rounded up. -/
def index (n : ℕ) (b : State) : Fin (n+1) :=
  ⟨⌊b.val true * n + 1/2⌋₊, by
    have h : b.val true ≤ 1 := (law b).mass_le_one true
    apply (Nat.floor_lt' (Nat.succ_ne_zero n)).mpr
    push_cast
    linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n : (0:ℝ) ≤ n)]⟩

theorem round_bound (n : ℕ) (hn : 0 < n) (b : State) :
    dist b (point n hn (index n b)) ≤ 1 / (2 * (n:ℝ)) := by
  have hb : 0 ≤ b.val true := (law b).nonneg true
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  let x : ℝ := b.val true * n + 1/2
  have hl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by unfold x; positivity)
  have hr := Nat.lt_floor_add_one x
  rw [belief_dist]
  change |b.val true - (⌊x⌋₊ : ℝ) / n| ≤ _
  rw [sub_div' hp.ne', abs_div, abs_of_pos hp, show 1 / (2 * (n:ℝ)) = (1 / 2) / n by ring]
  apply div_le_div_of_nonneg_right _ hp.le
  rw [abs_le]
  unfold x at *
  constructor <;> linarith

theorem grid_half (n : ℕ) (hn : 0 < n) :
    ∃ (point : Fin (n+1) → State) (index : State → Fin (n+1)),
      ∀ b, dist b (point (index b)) ≤ 1 / (2 * (n:ℝ)) :=
  ⟨point n hn, index n, round_bound n hn⟩

theorem grid (n : ℕ) (hn : 0 < n) :
    ∃ (point : Fin (n+1) → State) (index : State → Fin (n+1)),
      ∀ b, dist b (point (index b)) ≤ 1 / (n:ℝ) := by
  obtain ⟨p, i, h⟩ := grid_half n hn
  exact ⟨p, i, fun b ↦ (h b).trans (one_div_le_one_div_of_le (by positivity) (by linarith))⟩

end

end FilterActions.MemorySensor
