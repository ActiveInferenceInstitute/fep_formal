import Acquisition
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# How much can more readings save?

At each split the sum of the two geometric means of the joint masses is
the old geometric mean times the affinity of the two sensor rows. This
bounds the gain from continuing past a finite budget, even at zero fee.
-/

namespace FilterActions.Acquisition.Hellinger

open Filter Topology

variable (p c : ℝ)

noncomputable def affinity : ℝ := 2 * Real.sqrt (p * (1-p))

noncomputable def tail (n : ℕ) (x y : ℝ) : ℝ :=
  Real.sqrt (x*y) * affinity p ^ n

theorem affinity_nonneg : 0 ≤ affinity p := by
  unfold affinity
  positivity

theorem affinity_lt (hne : p ≠ 1/2) : affinity p < 1 := by
  have h : Real.sqrt (p*(1-p)) < 1/2 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1/2)]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  unfold affinity
  linarith

theorem tail_zero (x y : ℝ) (hne : p ≠ 1/2) :
    Tendsto (fun n ↦ tail p n x y) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (affinity_nonneg p) (affinity_lt p hne)
  simpa only [tail, mul_zero] using h.const_mul (Real.sqrt (x*y))

theorem geometric_mean (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min x y ≤ Real.sqrt (x*y) := by
  rw [Real.le_sqrt (le_min hx hy) (mul_nonneg hx hy), sq]
  exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min hx hy) hx

theorem split (hp : p ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (x y : ℝ) :
    tail p n (p*x) ((1-p)*y) + tail p n ((1-p)*x) (p*y) =
      tail p (n+1) x y := by
  have h := mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
  unfold tail
  rw [show p*x*((1-p)*y) = p*(1-p)*(x*y) by ring,
    show (1-p)*x*(p*y) = p*(1-p)*(x*y) by ring,
    Real.sqrt_mul h, pow_succ]
  unfold affinity
  ring

variable (hp : p ∈ Set.Icc (0 : ℝ) 1) (hc : 0 ≤ c)

/-- Both children can use the entire extra budget. Their fees for the
first reading are identical in the two problems and cancel. -/
theorem branch (n m : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp' : p ∈ Set.Icc (0 : ℝ) 1)
    (ih : ∀ u v, 0 ≤ u → 0 ≤ v →
      value p c n u v - value p c (n+m) u v ≤ tail p n u v) :
    buy p c n x y - buy p c (n+m) x y ≤ tail p (n+1) x y := by
  have hq := sub_nonneg.mpr hp'.2
  rw [← split p hp']
  unfold buy
  linarith only [ih _ _ (mul_nonneg hp'.1 hx) (mul_nonneg hq hy),
    ih _ _ (mul_nonneg hq hx) (mul_nonneg hp'.1 hy)]

include hp hc

/-- The bound holds uniformly over the additional depth m. -/
theorem truncation (n m : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    value p c n x y - value p c (n+m) x y ≤
      Real.sqrt (x*y) * (2 * Real.sqrt (p*(1-p)))^n := by
  change _ ≤ tail p n x y
  induction n generalizing x y with
  | zero =>
    rw [Nat.zero_add, value, tail, pow_zero, mul_one]
    obtain ⟨a, _, ha⟩ := attained p c m x y
    exact (sub_le_self _ ((loss_nonneg p c a hp hc x y hx hy).trans_eq ha)).trans
      (geometric_mean x y hx hy)
  | succ n ih =>
    rw [Nat.succ_add]
    change min (min x y) (buy p c n x y) - min (min x y) (buy p c (n+m) x y) ≤ _
    rcases le_total (min x y) (buy p c (n+m) x y) with h | h
    · rw [min_eq_left h]
      apply (sub_nonpos.mpr (min_le_left _ _)).trans
      unfold tail
      exact mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (affinity_nonneg p) _)
    rw [min_eq_right h]
    exact (sub_le_sub (min_le_right _ _) le_rfl).trans (branch p c n m x y hx hy hp ih)

/-- Read now with n further readings allowed. An arbitrary extension
of this continuation improves its cost by at most the (n+1)-step bound. -/
theorem buy_bound (n m : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    buy p c n x y - buy p c (n+m) x y ≤ tail p (n+1) x y :=
  branch p c n m x y hx hy hp (truncation p c hp hc n m)

/-- The finite-depth lower bound applies to every competing finite plan,
including plans with a smaller reading budget. -/
theorem lower (n : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (a : Plan) :
    value p c n x y - tail p n x y ≤ loss p c a x y := by
  have h : value p c n x y - value p c (n+depth a) x y ≤ tail p n x y :=
    truncation p c hp hc n (depth a) x y hx hy
  exact (sub_le_comm.mp h).trans (optimum p c a _ (Nat.le_add_left _ _) x y)

/-- The infimum over all finite budgets obeys the same estimate. -/
theorem limit_error (n : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    value p c n x y - (⨅ m : ℕ, value p c m x y) ≤ tail p n x y := by
  apply sub_le_comm.mpr
  apply le_ciInf
  intro m
  obtain ⟨a, _, ha⟩ := attained p c m x y
  exact (lower p c hp hc n x y hx hy a).trans_eq ha

theorem buy_lower (n m : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    buy p c n x y - tail p (n+1) x y ≤ buy p c m x y := by
  apply (sub_le_comm.mp (buy_bound p c hp hc n m x y hx hy)).trans
  exact add_le_add (add_le_add le_rfl (horizon p c _ _ (Nat.le_add_left _ _) _ _))
    (horizon p c _ _ (Nat.le_add_left _ _) _ _)

/-- A single comparison certifies stopping at every finite budget. -/
theorem stop (n : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (cert : min x y ≤ buy p c n x y - tail p (n+1) x y) (m : ℕ) :
    value p c m x y = min x y := by
  cases m with
  | zero => rfl
  | succ m => exact min_eq_left (cert.trans (buy_lower p c hp hc n m x y hx hy))

/-- For an informative sensor the test is eventually decisive whenever
stopping has a uniform strict advantage over buying. -/
theorem strict_stop_iff (hne : p ≠ 1/2) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∃ n, min x y < buy p c n x y - tail p (n+1) x y) ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ m, min x y + ε ≤ buy p c m x y := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨_, sub_pos.mpr hn, fun m ↦ ?_⟩
    rw [add_sub_cancel]
    exact buy_lower p c hp hc n m x y hx hy
  rintro ⟨ε, he, h⟩
  have ht := (tail_zero p x y hne).comp (tendsto_add_atTop_nat 1)
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds he)).exists
  change tail p (n+1) x y < ε at hn
  exact ⟨n, by linarith only [hn, h n]⟩

/-- A sensor with accuracy below one half can be useful after flipping
the labels. The exact price for ruling out strict benefit at every prior
and horizon is symmetric about one half. The fair prior attains it. -/
theorem universal_stop_iff :
    (∀ n x y, 0 ≤ x → 0 ≤ y → value p c n x y = min x y) ↔ |p-1/2| ≤ c := by
  constructor
  · intro h
    have he := h 1 (1/2) (1/2) (by norm_num) (by norm_num)
    have hb : min (1/2 : ℝ) (1/2) ≤ buy p c 0 (1/2) (1/2) := he ▸
      (show value p c 1 (1/2) (1/2) ≤ buy p c 0 (1/2) (1/2) from min_le_right _ _)
    simp only [buy, value, min_self] at hb
    rw [abs_le]
    have hl := min_le_left (p * (1/2)) ((1-p) * (1/2))
    have hr := min_le_right (p * (1/2)) ((1-p) * (1/2))
    rw [min_comm ((1-p) * (1/2))] at hb
    constructor <;> linarith only [hl, hr, hb]
  intro fee n x y hx hy
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    have hq := sub_nonneg.mpr hp.2
    rw [value, ih _ _ (mul_nonneg hp.1 hx) (mul_nonneg hq hy),
      ih _ _ (mul_nonneg hq hx) (mul_nonneg hp.1 hy)]
    apply min_eq_left
    have h₀ := mul_nonneg hc (add_nonneg hx hy)
    have h₁ := mul_le_mul_of_nonneg_right (abs_le.mp fee).1 (add_nonneg hx hy)
    have h₂ := mul_le_mul_of_nonneg_right (abs_le.mp fee).2 (add_nonneg hx hy)
    have h₃ := min_le_left x y
    have h₄ := min_le_right x y
    rw [add_min (c*(x+y)), min_add, add_min, add_min]
    exact le_min
      (le_min (by linarith only [h₀, h₃]) (by linarith only [h₁, h₃, h₄]))
      (le_min (by linarith only [h₂, h₃, h₄]) (by linarith only [h₀, h₄]))

end FilterActions.Acquisition.Hellinger
