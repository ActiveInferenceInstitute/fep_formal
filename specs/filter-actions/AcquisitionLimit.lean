import Acquisition
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Error bounds for paid observations with no preset horizon

The benchmark is the infimum over all finite contingent plans. The error
estimate is uniform in the extra depth and requires no probability law on
infinite plans. A strictly positive fee also gives uniqueness of the
nonnegative Bellman solution on the nonnegative mass cone.
-/

namespace FilterActions.Acquisition

open Filter Topology

variable (p c : ℝ)

/-- Infimum over finite reading budgets, with no assumption of attainment. -/
noncomputable def limitValue (x y : ℝ) : ℝ := ⨅ n, value p c n x y

/-- Buy now and use the given continuation value in each branch. -/
noncomputable def continuation (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  c * (x+y) + u (p*x) ((1-p)*y) + u ((1-p)*x) (p*y)

theorem twice_value_le (n : ℕ) (x y : ℝ) : 2 * value p c n x y ≤ x + y := by
  have h := stop_bound p c n x y
  linarith only [h.trans (min_le_left _ _), h.trans (min_le_right _ _)]

variable (hp : p ∈ Set.Icc (0 : ℝ) 1) (hc : 0 ≤ c)
include hp hc

theorem value_nonneg (n : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ value p c n x y := by
  obtain ⟨a, _, ha⟩ := attained p c n x y
  exact (loss_nonneg p c a hp hc x y hx hy).trans_eq ha

/-- Compare stopping at depth n with an arbitrary nonnegative terminal
cost backed up through n Bellman steps. -/
theorem truncation_aux (u : ℕ → ℝ → ℝ → ℝ)
    (hn : ∀ n x y, 0 ≤ x → 0 ≤ y → 0 ≤ u n x y)
    (hs : ∀ n x y, 0 ≤ x → 0 ≤ y →
      u (n+1) x y = min (min x y) (continuation p c (u n) x y))
    (n : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2*c*n * (value p c n x y - u n x y) ≤ u n x y := by
  induction n generalizing x y with
  | zero => simpa using hn 0 x y hx hy
  | succ n ih =>
    have hq := sub_nonneg.mpr hp.2
    have hxl := mul_nonneg hp.1 hx
    have hyl := mul_nonneg hq hy
    have hxr := mul_nonneg hq hx
    have hyr := mul_nonneg hp.1 hy
    have hk : 0 ≤ 2*c*((n:ℝ)+1) := by positivity
    rw [Nat.cast_succ, hs n x y hx hy]
    rcases le_total (min x y) (continuation p c (u n) x y) with stop | sense
    · rw [min_eq_left stop]
      exact (mul_nonpos_of_nonneg_of_nonpos hk
        (sub_nonpos.mpr (stop_bound p c (n+1) x y))).trans (le_min hx hy)
    rw [min_eq_right sense]
    have hshort : value p c (n+1) x y ≤ continuation p c (value p c n) x y :=
      min_le_right _ _
    apply (mul_le_mul_of_nonneg_left (sub_le_sub hshort (le_refl (continuation p c (u n) x y))) hk).trans
    have hbudget : 2 * (continuation p c (value p c n) x y -
        continuation p c (u n) x y) ≤ x+y := by
      unfold continuation
      linarith only [twice_value_le p c n (p*x) ((1-p)*y),
        twice_value_le p c n ((1-p)*x) (p*y),
        hn n _ _ hxl hyl, hn n _ _ hxr hyr]
    have hcharge := mul_le_mul_of_nonneg_left hbudget hc
    unfold continuation at hcharge ⊢
    linarith only [hcharge, ih _ _ hxl hyl, ih _ _ hxr hyr]

/-- Uniform in m. Even an arbitrarily long extension can improve on the
n-step policy only by the stated fraction of the longer policy's loss. -/
theorem truncation (n m : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2*c*n * (value p c n x y - value p c (n+m) x y) ≤ value p c (n+m) x y := by
  apply truncation_aux p c hp hc (fun k ↦ value p c (k+m)) _ _ n x y hx hy
  · exact fun k ↦ value_nonneg p c hp hc (k+m)
  · intro k a b _ _
    rw [Nat.succ_add]
    rfl

theorem value_tendsto (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Tendsto (fun n ↦ value p c n x y) atTop (𝓝 (limitValue p c x y)) := by
  apply tendsto_atTop_ciInf (fun _ _ h ↦ horizon p c _ _ h x y)
  exact ⟨0, Set.forall_mem_range.mpr fun n ↦ value_nonneg p c hp hc n x y hx hy⟩

theorem limit_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ limitValue p c x y :=
  ge_of_tendsto' (value_tendsto p c hp hc x y hx hy)
    (fun n ↦ value_nonneg p c hp hc n x y hx hy)

theorem bellman (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    limitValue p c x y =
      min (min x y) (continuation p c (limitValue p c) x y) := by
  have hq := sub_nonneg.mpr hp.2
  have hl := value_tendsto p c hp hc _ _ (mul_nonneg hp.1 hx) (mul_nonneg hq hy)
  have hr := value_tendsto p c hp hc _ _ (mul_nonneg hq hx) (mul_nonneg hp.1 hy)
  have ht := (value_tendsto p c hp hc x y hx hy).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique ht (tendsto_const_nhds.min
    ((tendsto_const_nhds.add hl).add hr))

theorem limit_le_value (n : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    limitValue p c x y ≤ value p c n x y :=
  le_of_tendsto (value_tendsto p c hp hc x y hx hy)
    (eventually_atTop.2 ⟨n, fun m h ↦ horizon p c n m h x y⟩)

theorem limit_le_loss (a : Plan) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    limitValue p c x y ≤ loss p c a x y :=
  (limit_le_value p c hp hc (depth a) x y hx hy).trans
    (optimum p c a _ le_rfl x y)

/-- Every strict improvement on a target is witnessed by some finite plan. -/
theorem limit_lt_iff (x y t : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    limitValue p c x y < t ↔ ∃ a : Plan, loss p c a x y < t := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := ((value_tendsto p c hp hc x y hx hy).eventually
      (gt_mem_nhds h)).exists
    obtain ⟨a, _, ha⟩ := attained p c n x y
    exact ⟨a, ha.trans_lt hn⟩
  · rintro ⟨a, ha⟩
    exact (limit_le_loss p c hp hc a x y hx hy).trans_lt ha

theorem limit_truncation (n : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2*c*n * (value p c n x y - limitValue p c x y) ≤ limitValue p c x y :=
  truncation_aux p c hp hc (fun _ ↦ limitValue p c)
    (fun _ ↦ limit_nonneg p c hp hc) (fun _ ↦ bellman p c hp hc) n x y hx hy

/-- Uniform on normalized priors since min x y ≤ 1/2 if x+y = 1. -/
theorem truncation_error (n : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ value p c n x y - limitValue p c x y ∧
    value p c n x y - limitValue p c x y ≤ min x y / (1 + 2*c*n) := by
  refine ⟨sub_nonneg.mpr (limit_le_value p c hp hc n x y hx hy),
    (le_div_iff₀ (by positivity : 0 < 1 + 2*c*n)).mpr ?_⟩
  linarith only [limit_truncation p c hp hc n x y hx hy, stop_bound p c n x y]

/-- Two-sided bounds on the first reading's total cost. The first fee
is paid at either horizon and therefore incurs no approximation error. -/
theorem continuation_bounds (n : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    c*(x+y) + 2*c*n * buy p c n x y ≤
        (1 + 2*c*n) * continuation p c (limitValue p c) x y ∧
    continuation p c (limitValue p c) x y ≤ buy p c n x y := by
  have hq := sub_nonneg.mpr hp.2
  have hxl := mul_nonneg hp.1 hx
  have hyl := mul_nonneg hq hy
  have hxr := mul_nonneg hq hx
  have hyr := mul_nonneg hp.1 hy
  unfold continuation buy
  constructor
  · linarith only [limit_truncation p c hp hc n _ _ hxl hyl,
      limit_truncation p c hp hc n _ _ hxr hyr]
  · exact add_le_add (add_le_add le_rfl (limit_le_value p c hp hc n _ _ hxl hyl))
      (limit_le_value p c hp hc n _ _ hxr hyr)

/-- This finite test includes equality. No amount of extra branching
can improve strictly on the better immediate guess. -/
theorem stop_certificate (n : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : (1 + 2*c*n) * min x y ≤ c*(x+y) + 2*c*n * buy p c n x y) :
    limitValue p c x y = min x y := by
  rw [bellman p c hp hc x y hx hy]
  exact min_eq_left (le_of_mul_le_mul_left
    (h.trans (continuation_bounds p c hp hc n x y hx hy).1) (by positivity))

/-- A strict decision to stop always has a finite strict certificate
when the fee is positive. Ties need not have one. -/
theorem strict_stop_iff (hc' : 0 < c) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min x y < continuation p c (limitValue p c) x y ↔
      ∃ n : ℕ, (1 + 2*c*n) * min x y < c*(x+y) + 2*c*n * buy p c n x y := by
  constructor
  · intro h
    have hpos := mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) hc') (sub_pos.mpr h)
    obtain ⟨n, hn⟩ := exists_nat_gt ((min x y - c*(x+y)) /
      (2*c * (continuation p c (limitValue p c) x y - min x y)))
    rw [div_lt_iff₀ hpos] at hn
    have hu := mul_le_mul_of_nonneg_left (continuation_bounds p c hp hc n x y hx hy).2
      (show 0 ≤ 2*c*n by positivity)
    exact ⟨n, by linarith only [hn, hu]⟩
  · rintro ⟨n, hn⟩
    exact lt_of_mul_lt_mul_left (hn.trans_le
      (continuation_bounds p c hp hc n x y hx hy).1) (by positivity)

/-- For a strict preference to read, an ordinary finite horizon suffices. -/
theorem strict_buy_iff (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    continuation p c (limitValue p c) x y < min x y ↔
      ∃ n : ℕ, buy p c n x y < min x y := by
  constructor
  · intro h
    have hq := sub_nonneg.mpr hp.2
    have hl := value_tendsto p c hp hc _ _ (mul_nonneg hp.1 hx) (mul_nonneg hq hy)
    have hr := value_tendsto p c hp hc _ _ (mul_nonneg hq hx) (mul_nonneg hp.1 hy)
    have ht : Tendsto (fun n ↦ buy p c n x y) atTop
        (𝓝 (continuation p c (limitValue p c) x y)) :=
      (tendsto_const_nhds.add hl).add hr
    exact (ht.eventually (gt_mem_nhds h)).exists
  · rintro ⟨n, hn⟩
    exact (continuation_bounds p c hp hc n x y hx hy).2.trans_lt hn

/-- The positive reading fee rules out a spurious cheaper nonnegative
solution, without any regularity or boundedness assumption on u. -/
theorem bellman_unique (hc' : 0 < c) (u : ℝ → ℝ → ℝ)
    (hn : ∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ u x y)
    (hs : ∀ x y, 0 ≤ x → 0 ≤ y → u x y = min (min x y) (continuation p c u x y))
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    limitValue p c x y = u x y := by
  apply le_antisymm
  · by_contra! h
    have hpos := mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) hc') (sub_pos.mpr h)
    obtain ⟨n, hnat⟩ := exists_nat_gt (u x y / (2*c * (limitValue p c x y - u x y)))
    rw [div_lt_iff₀ hpos] at hnat
    have hu := truncation_aux p c hp hc (fun _ ↦ u) (fun _ ↦ hn) (fun _ ↦ hs)
      n x y hx hy
    have hl := mul_le_mul_of_nonneg_left (limit_le_value p c hp hc n x y hx hy)
      (show 0 ≤ 2*c*n by positivity)
    linarith only [hnat, hu, hl]
  · apply ge_of_tendsto' (value_tendsto p c hp hc x y hx hy)
    intro n
    induction n generalizing x y with
    | zero =>
      rw [hs x y hx hy]
      exact min_le_left _ _
    | succ n ih =>
      rw [hs x y hx hy]
      have hq := sub_nonneg.mpr hp.2
      exact min_le_min le_rfl (add_le_add (add_le_add le_rfl
        (ih _ _ (mul_nonneg hp.1 hx) (mul_nonneg hq hy)))
        (ih _ _ (mul_nonneg hq hx) (mul_nonneg hp.1 hy)))

end FilterActions.Acquisition
