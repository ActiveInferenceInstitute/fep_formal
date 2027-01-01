import AcquisitionLimit
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Attaining the finite-plan infimum by adaptive stopping

A policy may use the full observation history. All quantities below are
sums of joint masses over finite prefixes. Depth n accounts for decisions
after 0 through n-1 readings. Paths with n readings await their next decision.
-/

namespace FilterActions.AdaptiveStop

open Filter Topology FilterActions.Acquisition

inductive Decision where
  | left
  | right
  | sense

abbrev Policy := List Bool → ℝ → ℝ → Decision

structure Totals where
  active : ℝ
  resolved : ℝ
  reads : ℝ
  errors : ℝ

def Totals.cost (a : Totals) (c : ℝ) : ℝ := c * a.reads + a.errors

def join (mass : ℝ) (l r : Totals) : Totals :=
  ⟨l.active + r.active, l.resolved + r.resolved,
   mass + l.reads + r.reads, l.errors + r.errors⟩

variable (p c : ℝ)

/-- No normalization is required, including at zero-mass children. -/
def totals (π : Policy) : ℕ → List Bool → ℝ → ℝ → Totals
  | 0, _, x, y => ⟨x+y, 0, 0, 0⟩
  | n+1, h, x, y =>
    match π h x y with
    | .left => ⟨0, x+y, 0, y⟩
    | .right => ⟨0, x+y, 0, x⟩
    | .sense => join (x+y)
        (totals π n (h ++ [false]) (p*x) ((1-p)*y))
        (totals π n (h ++ [true]) ((1-p)*x) (p*y))

/-- Stop on ties with the continuation cost. Guess right at equal masses. -/
noncomputable def greedy : Policy := fun _ x y ↦
  if min x y ≤ continuation p c (limitValue p c) x y then
    if x ≤ y then .right else .left
  else .sense

theorem join_cost (mass : ℝ) (l r : Totals) :
    (join mass l r).cost c = c * mass + l.cost c + r.cost c := by
  simp only [Totals.cost, join]
  ring

/-- The extra reading is paid precisely on nodes that choose to continue. -/
theorem reads_step (π : Policy) (n : ℕ) (h : List Bool) (x y : ℝ) :
    (totals p π (n+1) h x y).reads =
      (totals p π n h x y).reads + (totals p π (n+1) h x y).active := by
  induction n generalizing h x y with
  | zero =>
    cases he : π h x y <;> simp [totals, he, join]
    ring
  | succ n ih =>
    rw [totals]
    conv_rhs => lhs; rw [totals]
    cases π h x y <;> simp only [join, add_zero]
    rw [ih, ih]
    ring

theorem reads_sum (π : Policy) (n : ℕ) (h : List Bool) (x y : ℝ) :
    ∑ i ∈ Finset.range n, (totals p π (i+1) h x y).active =
      (totals p π n h x y).reads := by
  induction n with
  | zero => simp [totals]
  | succ n ih => rw [Finset.sum_range_succ, ih, reads_step]

variable (hp : p ∈ Set.Icc (0 : ℝ) 1)
include hp

/-- Every unresolved path has paid for all n readings. -/
theorem accounting (π : Policy) (n : ℕ) (h : List Bool) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let a := totals p π n h x y
    0 ≤ a.active ∧ 0 ≤ a.resolved ∧ a.active + a.resolved = x+y ∧
      0 ≤ a.errors ∧ n * a.active ≤ a.reads := by
  induction n generalizing h x y with
  | zero => simp [totals, add_nonneg hx hy]
  | succ n ih =>
    cases he : π h x y with
    | left => simp [totals, he, hy, add_nonneg hx hy]
    | right => simp [totals, he, hx, add_nonneg hx hy]
    | sense =>
      have hq := sub_nonneg.mpr hp.2
      obtain ⟨al, rl, ml, el, nl⟩ :=
        ih (h ++ [false]) _ _ (mul_nonneg hp.1 hx) (mul_nonneg hq hy)
      obtain ⟨ar, rr, mr, er, nr⟩ :=
        ih (h ++ [true]) _ _ (mul_nonneg hq hx) (mul_nonneg hp.1 hy)
      simp only [totals, he, join, Nat.cast_succ]
      exact ⟨add_nonneg al ar, add_nonneg rl rr, by linarith only [ml, mr],
        add_nonneg el er, by linarith only [ml, mr, nl, nr, rl, rr]⟩

/-- A forced guess on the unresolved branches costs at most half their
mass. This estimate applies even to a policy that never stops. -/
theorem forced_stop (π : Policy) (n : ℕ) (h : List Bool) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    value p c n x y ≤ (totals p π n h x y).cost c + (totals p π n h x y).active / 2 := by
  induction n generalizing h x y with
  | zero =>
    simp only [totals, Totals.cost, mul_zero, zero_add]
    linarith only [twice_value_le p c 0 x y]
  | succ n ih =>
    cases he : π h x y with
    | left =>
      simpa [totals, he, Totals.cost] using (stop_bound p c (n+1) x y).trans (min_le_right _ _)
    | right =>
      simpa [totals, he, Totals.cost] using (stop_bound p c (n+1) x y).trans (min_le_left _ _)
    | sense =>
      have hq := sub_nonneg.mpr hp.2
      have hl := ih (h ++ [false]) _ _ (mul_nonneg hp.1 hx) (mul_nonneg hq hy)
      have hr := ih (h ++ [true]) _ _ (mul_nonneg hq hx) (mul_nonneg hp.1 hy)
      rw [totals, he, join_cost]
      apply (show value p c (n+1) x y ≤ buy p c n x y from min_le_right _ _).trans
      unfold buy
      simp only [join]
      linarith only [hl, hr]

variable (hc : 0 ≤ c)
include hc

/-- Every properly terminating policy with a finite limiting cost pays
at least the infimum over finite plans. -/
theorem competitor (π : Policy) (x y r : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (proper : Tendsto (fun n ↦ (totals p π n [] x y).active) atTop (𝓝 0))
    (paid : Tendsto (fun n ↦ (totals p π n [] x y).cost c) atTop (𝓝 r)) :
    limitValue p c x y ≤ r := by
  have h := le_of_tendsto_of_tendsto' (value_tendsto p c hp hc x y hx hy)
    (paid.add (proper.div_const 2)) (fun n ↦ forced_stop p c hp π n [] x y hx hy)
  simpa using h

/-- The Bellman policy never spends more than its value, even with
arbitrarily deep branches. -/
theorem budget (n : ℕ) (h : List Bool) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (totals p (greedy p c) n h x y).cost c ≤ limitValue p c x y := by
  induction n generalizing h x y with
  | zero =>
    simpa [totals, Totals.cost] using limit_nonneg p c hp hc x y hx hy
  | succ n ih =>
    rw [totals, bellman p c hp hc x y hx hy]
    by_cases stop : min x y ≤ continuation p c (limitValue p c) x y
    · rw [min_eq_left stop]
      simp only [greedy, ite_eq_left stop]
      by_cases side : x ≤ y
      · simp [side, Totals.cost]
      · simp [side, Totals.cost, min_eq_right (le_of_not_ge side)]
    · have hq := sub_nonneg.mpr hp.2
      have he : greedy p c h x y = .sense := by simp [greedy, stop]
      rw [min_eq_right (le_of_not_ge stop), he, join_cost]
      exact add_le_add (add_le_add le_rfl
        (ih _ _ _ (mul_nonneg hp.1 hx) (mul_nonneg hq hy)))
        (ih _ _ _ (mul_nonneg hq hx) (mul_nonneg hp.1 hy))

/-- Unpaid cost is bounded by the error of a forced terminal guess. -/
theorem residual (n : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let a := totals p (greedy p c) n [] x y
    0 ≤ limitValue p c x y - a.cost c ∧ limitValue p c x y - a.cost c ≤ a.active / 2 := by
  refine ⟨sub_nonneg.mpr (budget p c hp hc n [] x y hx hy), ?_⟩
  exact sub_le_iff_le_add'.mpr ((limit_le_value p c hp hc n x y hx hy).trans
    (forced_stop p c hp (greedy p c) n [] x y hx hy))

theorem tail_bound (n : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let a := totals p (greedy p c) n [] x y
    c*n*a.active ≤ c*a.reads ∧ c*a.reads ≤ limitValue p c x y := by
  obtain ⟨_, _, _, he, hn⟩ := accounting p hp (greedy p c) n [] x y hx hy
  exact ⟨by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hn hc,
    (le_add_of_nonneg_right he).trans (budget p c hp hc n [] x y hx hy)⟩

omit hc in
/-- Tail-sum formula for the total number of readings. For a normalized
prior the sum is the expected count, bounded by min x y / c. -/
theorem expected_reads (hfee : 0 < c) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ limitValue p c x y / c ∧ r ≤ min x y / c ∧
      Tendsto (fun n ↦ (totals p (greedy p c) n [] x y).reads) atTop (𝓝 r) ∧
      HasSum (fun n ↦ (totals p (greedy p c) (n+1) [] x y).active) r := by
  let f := fun n ↦ (totals p (greedy p c) n [] x y).reads
  have hmono : Monotone f := by
    apply monotone_nat_of_le_succ
    intro n
    unfold f
    rw [reads_step]
    exact le_add_of_nonneg_right (accounting p hp (greedy p c) (n+1) [] x y hx hy).1
  have hub (n) : f n ≤ limitValue p c x y / c := by
    rw [le_div_iff₀ hfee, mul_comm]
    exact (tail_bound p c hp hfee.le n x y hx hy).2
  have ht := tendsto_atTop_ciSup hmono
    ⟨_, Set.forall_mem_range.mpr hub⟩
  have hr := le_of_tendsto' ht hub
  have hv := (limit_le_value p c hp hfee.le 0 x y hx hy).trans (stop_bound p c 0 x y)
  refine ⟨_, ge_of_tendsto' ht (fun n ↦ hmono (Nat.zero_le n)), hr,
    hr.trans (div_le_div_of_nonneg_right hv hfee.le), ht, ?_⟩
  rw [hasSum_iff_tendsto_nat_of_nonneg
    (fun n ↦ (accounting p hp (greedy p c) (n+1) [] x y hx hy).1)]
  simpa only [reads_sum] using ht

omit hc in
theorem active_vanishes (hfee : 0 < c) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Tendsto (fun n ↦ (totals p (greedy p c) n [] x y).active) atTop (𝓝 0) := by
  obtain ⟨_, _, _, _, _, hs⟩ := expected_reads p c hp hfee x y hx hy
  exact (tendsto_add_atTop_iff_nat 1).mp hs.summable.tendsto_atTop_zero

omit hc in
/-- All initial mass resolves into terminal guesses. -/
theorem terminates (hfee : 0 < c) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Tendsto (fun n ↦ (totals p (greedy p c) n [] x y).resolved) atTop (𝓝 (x+y)) := by
  have ht := (active_vanishes p c hp hfee x y hx hy).const_sub (x+y)
  rw [sub_zero] at ht
  apply ht.congr'
  exact Eventually.of_forall fun n ↦
    (eq_sub_of_add_eq' (accounting p hp (greedy p c) n [] x y hx hy).2.2.1).symm

omit hc in
/-- The same policy at every depth attains the finite-plan infimum. -/
theorem cost_limit (hfee : 0 < c) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Tendsto (fun n ↦ (totals p (greedy p c) n [] x y).cost c)
      atTop (𝓝 (limitValue p c x y)) := by
  have ht := ((active_vanishes p c hp hfee x y hx hy).div_const 2).const_sub
    (limitValue p c x y)
  rw [zero_div, sub_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
    (fun n ↦ sub_le_comm.mp (residual p c hp hfee.le n x y hx hy).2)
    (fun n ↦ budget p c hp hfee.le n [] x y hx hy)

end FilterActions.AdaptiveStop
