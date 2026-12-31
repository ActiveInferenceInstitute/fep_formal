import FepSketches.composed

/-!
# A continuing sensor and the distinction between total and average cost

For every fixed positive horizon, the undiscounted optimum has a unique
first action. This follows by letting the discount approach one with the
horizon fixed. The long-run average allows any finite initial deviation.
-/

namespace FilterActions.ContinuingSensor

open FEP FEPComposed.DiscountedControl FEPComposed.AverageControl
open FEPComposed.BeliefPOMDP FEPComposed.ContinuousGate
open FEPComposed.NonlinearSensor FEPComposed.NonlinearAverage
open FEPComposed.VanishingDiscount (reprice)
open Filter
open Finset (mul_sum sum_congr sum_le_sum sum_add_distrib sum_mul)
open scoped Topology

noncomputable section

/-- At fixed depth, finite branching suffices. Neither the control space nor
the state space needs a topology. Terminal costs and histories are arbitrary. -/
theorem fixed_horizon {B U Y ι : Type*} [Fintype Y] (M : Model B U Y)
    (π : Policy B U Y) (v : B → ℝ) (n : ℕ) (h : List (B × U × Y)) (b : B)
    {l : Filter ι} (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (hl : ∀ i, d i < 1)
    (ht : Tendsto d l (𝓝 1)) :
    Tendsto (fun i ↦ rollout (reprice M (d i) (hd i) (hl i)) π v n h b)
      l (𝓝 (bill M M.stage π v n h b)) := by
  induction n generalizing h b with
  | zero => exact tendsto_const_nhds
  | succ n ih =>
    let a := π h b
    have hs : Tendsto
        (fun i ↦ ∑ y, M.observation b a y *
          rollout (reprice M (d i) (hd i) (hl i)) π v n (h ++ [(b,a,y)]) (M.update b a y))
        l (𝓝 (∑ y, M.observation b a y *
          bill M M.stage π v n (h ++ [(b,a,y)]) (M.update b a y))) :=
      tendsto_finsetSum _ fun y _ ↦ (ih _ _).const_mul _
    have hk := (ht.mul hs).const_add (M.stage b a)
    rw [one_mul] at hk
    exact hk

abbrev Strategy := Policy (Belief Bool) Intensity Bool

/-- A policy cannot make back its first EFE disadvantage with later
adaptation, even with perfect memory of all past actions and reports. -/
theorem total_penalty (π : Strategy) (b : Belief Bool) (n : ℕ) :
    plant.stage b (π [] b) - plant.stage b (myopic b) ≤
      total plant π (n+1) b - total plant (feedback myopic) (n+1) b := by
  let d := fun k : ℕ ↦ (k : ℝ) / (k + 1)
  have hd : ∀ k, 0 ≤ d k := by intro k; unfold d; positivity
  have hl : ∀ k, d k < 1 := by
    intro k
    exact (div_lt_one (by positivity : (0:ℝ) < k + 1)).mpr (by linarith)
  have ht : Tendsto d atTop (𝓝 1) := tendsto_natCast_div_add_atTop 1
  have h (σ : Strategy) := fixed_horizon plant σ 0 (n+1) [] b d hd hl ht
  refine ge_of_tendsto ((h π).sub (h (feedback myopic))) (Eventually.of_forall fun k ↦ ?_)
  exact FEPComposed.NonlinearFeedback.finite_penalty (d k) (hd k) (hl k) π b n

theorem finite_optimal (π : Strategy) (b : Belief Bool) (n : ℕ) :
    total plant (feedback myopic) n b ≤ total plant π n b := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    exact sub_nonneg.mp
      ((sub_nonneg.mpr (myopic_min 0 le_rfl zero_lt_one b (π [] b))).trans (total_penalty π b n))

theorem finite_strict (π : Strategy) (b : Belief Bool) (n : ℕ) (hne : π [] b ≠ myopic b) :
    total plant (feedback myopic) (n+1) b < total plant π (n+1) b := by
  have hs := lt_of_le_of_ne (myopic_min 0 le_rfl zero_lt_one b (π [] b))
    (fun he ↦ hne ((myopic_unique 0 le_rfl zero_lt_one b (π [] b)).mp he.symm))
  exact sub_pos.mp ((sub_pos.mpr hs).trans_le (total_penalty π b n))

/-- Uniform one-step allowance even for an arbitrary action. The true
signal lies in [1/5,4/5], so the EFE excess is at most 9/100 and the
expected next potential is at most 9/1700. -/
theorem deviation (b : Belief Bool) (u : Intensity) :
    step plant potential b u ≤ gain + potential b + 81 / 850 := by
  obtain ⟨hl,hr⟩ := signal_bounds b u
  have ha : |signal b u - 1 / 2| ≤ 3 / 10 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hs := pow_le_pow_left₀ (abs_nonneg _) ha 2
  have he : expect plant potential b u = 4 / 85 * (3 / 8 * |signal b u - 1 / 2|) := by
    rw [← expected_band, expect, expect, mul_sum]
    exact sum_congr rfl (fun y _ ↦ mul_left_comm _ _ _)
  rw [step, he]
  linarith only [excess b u, (potential_bounds b).1, ha, hs]

/-- The first k decisions can depend on the entire available history.
After that prefix, only the current belief is used. -/
def Resumes (π : Strategy) (k : ℕ) : Prop :=
  ∀ h b, k ≤ h.length → π h b = myopic b

theorem prefix_bound (π : Strategy) (k : ℕ) (hπ : Resumes π k)
    (n : ℕ) (h : List (Belief Bool × Intensity × Bool)) (b : Belief Bool) :
    bill plant plant.stage π 0 n h b ≤
      n * gain + potential b + ((k - h.length : ℕ) : ℝ) * (81 / 850) := by
  induction n generalizing h b with
  | zero =>
    simp only [bill, Pi.zero_apply, Nat.cast_zero, zero_mul, zero_add]
    exact add_nonneg (potential_bounds b).1 (by positivity)
  | succ n ih =>
    let a := π h b
    let j := k - (h.length + 1)
    have hs : step plant potential b a + (j:ℝ) * (81 / 850) ≤
        gain + potential b + ((k - h.length : ℕ) : ℝ) * (81 / 850) := by
      by_cases hk : k ≤ h.length
      · have hj : j = 0 := by unfold j; omega
        rw [hj, Nat.sub_eq_zero_of_le hk]
        exact add_le_add_left (by rw [show a = myopic b from hπ h b hk]; exact drift b) _
      · have hj : k - h.length = j + 1 := by unfold j; omega
        rw [hj, Nat.cast_add, Nat.cast_one]
        linarith only [deviation b a]
    have ht (y : Bool) :
        bill plant plant.stage π 0 n (h ++ [(b,a,y)]) (plant.update b a y) ≤
          n * gain + potential (plant.update b a y) + (j:ℝ) * (81 / 850) := by
      simpa only [List.length_append, List.length_singleton, j] using
        ih (h ++ [(b,a,y)]) (plant.update b a y)
    rw [bill]
    refine (add_le_add_right (sum_le_sum fun y _ ↦
      mul_le_mul_of_nonneg_left (ht y) ((plant.observation b a).nonneg y)) _).trans ?_
    simp only [mul_add, sum_add_distrib, ← sum_mul, FiniteLaw.sum_one, one_mul, Nat.cast_succ]
    unfold step expect at hs
    unfold a at *
    linarith only [hs]

theorem average_after_prefix (π : Strategy) (k : ℕ) (hπ : Resumes π k) (b : Belief Bool) :
    Tendsto (average plant π b) atTop (𝓝 gain) := by
  apply limit_of_bounds plant gain 0 (potential b + k * (81 / 850))
  · intro n
    rw [add_zero]
    exact history_floor π n b
  · intro n
    simpa only [total, List.length_nil, Nat.sub_zero, add_assoc] using prefix_bound π k hπ n [] b

/-- Pick u once, then apply the same square-root feedback forever. -/
def once (u : Intensity) : Strategy := fun h b ↦ if h.isEmpty then u else myopic b

theorem one_deviation (u : Intensity) (b : Belief Bool) (hu : u ≠ myopic b) :
    (∀ n : ℕ, total plant (feedback myopic) (n+1) b < total plant (once u) (n+1) b) ∧
    Tendsto (average plant (once u) b) atTop (𝓝 gain) := by
  refine ⟨fun n ↦ finite_strict _ b n (by simpa [once] using hu),
    average_after_prefix _ 1 ?_ b⟩
  intro h c hh
  have hn : h ≠ [] := by intro he; simp [he] at hh
  simp [once, hn]

def certainFalse : Belief Bool := embed (FiniteLaw.pointMass false)

def idle : Intensity := ⟨0, le_rfl, zero_le_one⟩

/-- At a certain-false prior, the optimal action is 1. Idling once
strictly worsens every nonempty finite total, yet both policies achieve
the same best long-run average. -/
theorem distinct_optima :
    (myopic certainFalse : ℝ) = 1 ∧
    (∀ n : ℕ, total plant (feedback myopic) (n+1) certainFalse <
      total plant (once idle) (n+1) certainFalse) ∧
    Tendsto (average plant (once idle) certainFalse) atTop (𝓝 gain) ∧
    Tendsto (average plant (feedback myopic) certainFalse) atTop (𝓝 gain) := by
  have h : (myopic certainFalse : ℝ) = 1 := by
    have hs : (myopic certainFalse : ℝ)^2 = 1 := by
      rw [myopic_sq]
      norm_num [certainFalse, embed, FiniteLaw.pointMass]
    nlinarith [(myopic certainFalse).property.1]
  have hn : idle ≠ myopic certainFalse := by
    intro he
    rw [← he] at h
    norm_num [idle] at h
  obtain ⟨hf,ha⟩ := one_deviation idle certainFalse hn
  exact ⟨h,hf,ha,optimal certainFalse⟩

end

end FilterActions.ContinuingSensor
