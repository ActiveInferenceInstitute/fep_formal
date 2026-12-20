import Replanning
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Infinite discounted losses under online replanning

The loss at time n sees the state and the entire reported history at time n.
The first loss is evaluated before any new action. Expectations are defined
through finite rollouts. Infinite sums are justified by geometric domination.
-/

namespace FEP.DiscountedControl
open AdaptiveRecovery PolicyTrees Replanning MixtureRecovery
noncomputable section

variable {β : ℝ} {f g b : ℕ → ℝ}

def value (β : ℝ) (f : ℕ → ℝ) : ℝ := ∑' n : ℕ, β ^ n * f n

def prefixValue (β : ℝ) (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, β ^ n * f n

def UnitRange (f : ℕ → ℝ) : Prop := ∀ n, f n ∈ Set.Icc (0 : ℝ) 1

theorem summable (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hf : UnitRange f) :
    Summable (fun n => β ^ n * f n) :=
  .of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg hβ.1 n) (hf n).1)
    (fun n => mul_le_of_le_one_right (pow_nonneg hβ.1 n) (hf n).2)
    (summable_geometric_of_lt_one hβ.1 hβ.2)

theorem tail_bound (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hf : UnitRange f) (N : ℕ) :
    value β f - prefixValue β f N ∈ Set.Icc (0 : ℝ) (β ^ N / (1 - β)) := by
  unfold value prefixValue
  rw [← (summable hβ hf).sum_add_tsum_nat_add N, add_sub_cancel_left]
  constructor
  · exact tsum_nonneg fun n => mul_nonneg (pow_nonneg hβ.1 _) (hf (n + N)).1
  · have hg := summable_geometric_of_lt_one hβ.1 hβ.2
    rw [div_eq_mul_inv, ← tsum_geometric_of_lt_one hβ.1 hβ.2, ← tsum_mul_left]
    refine ((summable_nat_add_iff N).mpr (summable hβ hf)).tsum_le_tsum
      (fun n => ?_) (hg.mul_left _)
    rw [Nat.add_comm n N, pow_add]
    exact mul_le_of_le_one_right (mul_nonneg (pow_nonneg hβ.1 _) (pow_nonneg hβ.1 _))
      (hf _).2

/-- Only one geometric tail is needed, even for a signed difference. -/
theorem gap_tail (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hf : UnitRange f) (hg : UnitRange g)
    (N : ℕ) :
    |(value β f - value β g) - (prefixValue β f N - prefixValue β g N)| ≤
      β ^ N / (1 - β) := by
  obtain ⟨f₁,f₂⟩ := tail_bound hβ hf N
  obtain ⟨g₁,g₂⟩ := tail_bound hβ hg N
  rw [abs_le]
  constructor <;> linarith

theorem value_gap (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hf : UnitRange f) (hg : UnitRange g)
    (hb : UnitRange b) (he : ∀ n, |f n - g n| ≤ b n) :
    |value β f - value β g| ≤ value β b := by
  have dir (u v : ℕ → ℝ) (hu : UnitRange u) (hv : UnitRange v)
      (h : ∀ n, u n - v n ≤ b n) : value β u - value β v ≤ value β b := by
    unfold value
    rw [← (summable hβ hu).tsum_sub (summable hβ hv)]
    refine ((summable hβ hu).sub (summable hβ hv)).tsum_le_tsum (fun n => ?_) (summable hβ hb)
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (h n) (pow_nonneg hβ.1 n)
  exact abs_sub_le_iff.mpr ⟨dir f g hf hg (fun n => (abs_sub_le_iff.mp (he n)).1),
    dir g f hg hf (fun n => (abs_sub_le_iff.mp (he n)).2)⟩

variable {S A Y Z : Type*} [Fintype S] [Fintype A] [Fintype Y] [Fintype Z]
variable (T : A → FiniteKernel S S) (K : A → FiniteKernel S Y)
  (G : A → FiniteKernel Y Z) (P Q : History A Y → FiniteLaw A)
  (loss : ℕ → History A Y → S → ℝ) (h : History A Y) (p : FiniteLaw S)

/-- Expected running loss after exactly n actions, computed from the initial law. -/
def stage (sim : Bool) (n : ℕ) : ℝ :=
  mean p (rollout T K G P Q (loss n) sim n h p)

def gap (β : ℝ) : ℝ :=
  value β (stage T K G P Q loss h p false) - value β (stage T K G P Q loss h p true)

def budgets (n : ℕ) : ℝ := bound T K G P Q n h p

variable (hl : ∀ n h x, loss n h x ∈ Set.Icc (0 : ℝ) 1)
include hl in
theorem stage_range (sim : Bool) : UnitRange (stage T K G P Q loss h p sim) :=
  fun n => mean_range p _ (in_range T K G P Q (loss n) (hl n) sim n h p)

theorem budgets_range : UnitRange (budgets T K G P Q h p) :=
  fun n => bound_range T K G P Q n h p

include hl in
theorem discounted_bound (hβ : β ∈ Set.Ico (0 : ℝ) 1) :
    |gap T K G P Q loss h p β| ≤ value β (budgets T K G P Q h p) :=
  value_gap hβ (stage_range T K G P Q loss h p hl false)
    (stage_range T K G P Q loss h p hl true) (budgets_range T K G P Q h p)
    (fun n => replanning_bound T K G P Q (loss n) (hl n) n h p)

include hl in
theorem truncation (hβ : β ∈ Set.Ico (0 : ℝ) 1) (N : ℕ) :
    |gap T K G P Q loss h p β| ≤
      prefixValue β (budgets T K G P Q h p) N + β ^ N / (1 - β) :=
  (discounted_bound T K G P Q loss h p hl hβ).trans (by
    linarith only [(tail_bound hβ (budgets_range T K G P Q h p) N).2])

/-- A scalar budget. The cap is applied at every step. -/
def envelope (ρ c : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => min 1 (1 - ρ + ρ * c + ρ * envelope ρ c n)

variable {ρ c : ℝ}

theorem envelope_range (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hc : 0 ≤ c) :
    UnitRange (envelope ρ c) := by
  intro n
  induction n with
  | zero => simp [envelope]
  | succ n ih =>
    rw [envelope]
    exact ⟨le_min zero_le_one (add_nonneg
      (add_nonneg (sub_nonneg.mpr hρ.2) (mul_nonneg hρ.1 hc)) (mul_nonneg hρ.1 ih.1)),
      min_le_left _ _⟩

/-- Zero sensing charge yields a geometric survival probability. -/
theorem envelope_zero (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    envelope ρ 0 n = 1 - ρ ^ n := by
  induction n with
  | zero => simp [envelope]
  | succ n ih =>
    rw [envelope, ih, show 1 - ρ + ρ * 0 + ρ * (1 - ρ ^ n) = 1 - ρ ^ (n+1) by ring]
    exact min_eq_right (sub_le_self _ (pow_nonneg hρ.1 _))

/-- Exact normalized discounted value when errors accumulate as 1 - ρ^n. -/
theorem geometric_gap (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    (1 - β) * value β (fun n => 1 - ρ ^ n) = β * (1 - ρ) / (1 - β * ρ) := by
  have h₁ : 0 ≤ β * ρ := mul_nonneg hβ.1 hρ.1
  have h₂ : β * ρ < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hβ.1 hρ.2) hβ.2
  simp only [value, mul_sub, mul_one, ← mul_pow]
  rw [(summable_geometric_of_lt_one hβ.1 hβ.2).tsum_sub (summable_geometric_of_lt_one h₁ h₂),
    tsum_geometric_of_lt_one hβ.1 hβ.2, tsum_geometric_of_lt_one h₁ h₂]
  have h₃ := sub_pos.mpr hβ.2
  have h₄ := sub_pos.mpr h₂
  field_simp
  ring

theorem envelope_value (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hc : 0 ≤ c) :
    (1 - β) * value β (envelope ρ c) ≤
      min β (β * (1 - ρ + ρ * c) / (1 - β * ρ)) := by
  have hr := envelope_range hρ hc
  have hpos := sub_pos.mpr hβ.2
  refine le_min ?_ ?_
  · have h := (tail_bound hβ hr 1).2
    simp only [prefixValue, Finset.sum_range_one, envelope, mul_zero, sub_zero, pow_one] at h
    rw [mul_comm]
    exact (le_div_iff₀ hpos).mp h
  let d := 1 - ρ + ρ * c
  let u := fun n : ℕ => β ^ n * envelope ρ c n
  have hu : Summable u := summable hβ hr
  have hg := (summable_geometric_of_lt_one hβ.1 hβ.2).mul_right d
  have step : value β (envelope ρ c) ≤
      β * ((1 - β)⁻¹ * d + ρ * value β (envelope ρ c)) := by
    change (∑' n, u n) ≤ β * ((1 - β)⁻¹ * d + ρ * ∑' n, u n)
    conv_lhs => rw [hu.tsum_eq_zero_add, show u 0 = 0 by simp [u, envelope], zero_add]
    rw [← tsum_geometric_of_lt_one hβ.1 hβ.2, ← tsum_mul_right, ← tsum_mul_left,
      ← hg.tsum_add (hu.mul_left ρ), ← tsum_mul_left]
    refine ((summable_nat_add_iff 1).mpr hu).tsum_le_tsum (fun n => ?_)
      ((hg.add (hu.mul_left ρ)).mul_left β)
    change β ^ (n+1) * envelope ρ c (n+1) ≤ β * (β ^ n * d + ρ * u n)
    refine (mul_le_mul_of_nonneg_left (show envelope ρ c (n+1) ≤
      d + ρ * envelope ρ c n from min_le_right _ _) (pow_nonneg hβ.1 _)).trans_eq ?_
    unfold u
    ring
  have hden : 0 < 1 - β * ρ :=
    sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_right hβ.1 hρ.2) hβ.2)
  rw [le_div_iff₀ hden]
  have h := mul_le_mul_of_nonneg_left step hpos.le
  have hi : (1 - β) * (1 - β)⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
  change _ ≤ β * d
  linarith only [h, congrArg (fun t => β * (t * d)) hi]

/-- Local assumptions restricted to a region closed under common actions
and positive nominal fine reports. The charge inequality is averaged over
matched actions and uses no division by the probability of a match. -/
structure Region (R : History A Y → FiniteLaw S → Prop) (ρ c : ℝ) : Prop where
  overlap_le : ∀ h p, R h p → ρ ≤ overlap (P h) (Q h)
  charge_le : ∀ h p, R h p →
    ∑ a, min (P h a) (Q h a) * charge ((T a).predictive p) (K a) (G a) ≤
      overlap (P h) (Q h) * c
  closed : ∀ h p, R h p → ∀ a y, 0 < min (P h a) (Q h a) →
    let q := (T a).predictive p
    0 < (K a).predictive q y → R ((a,y)::h) (sensedBelief q (K a) y q)

variable {R : History A Y → FiniteLaw S → Prop}

theorem bound_le_envelope (loc : Region T K G P Q R ρ c) (hr : R h p) (hρ : 0 ≤ ρ) (n : ℕ) :
    bound T K G P Q n h p ≤ envelope ρ c n := by
  induction n generalizing h p with
  | zero => simp [bound, envelope]
  | succ n ih =>
    let w := fun a => min (P h a) (Q h a)
    let q := fun a => (T a).predictive p
    let e := envelope ρ c n
    have h₁ := (bound_range T K G P Q (n+1) h p).2
    rw [envelope]
    refine le_min h₁ ?_
    by_cases hc : 1 ≤ c + e
    · change _ ≤ 1 - ρ + ρ * c + ρ * e
      linarith only [h₁, mul_le_mul_of_nonneg_left hc hρ]
    have step (a : A) :
        w a * min 1 (conditional T K G (bound T K G P Q n) h p a) ≤
          w a * (charge (q a) (K a) (G a) + e) := by
      have hw : 0 ≤ w a := le_min ((P h).nonneg a) ((Q h).nonneg a)
      rcases hw.eq_or_lt with hz | hp
      · simp [← hz]
      refine mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ?_) hw
      unfold conditional
      dsimp only
      refine add_le_add le_rfl ?_
      let m := (K a).predictive (q a)
      calc
        _ ≤ ∑ y, m y * e := by
          refine Finset.sum_le_sum fun y _ => ?_
          rcases (m.nonneg y).eq_or_lt with hz | hy
          · change m y * _ ≤ _
            rw [← hz, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (ih _ _ (loc.closed h p hr a y hp hy)) hy.le
        _ = e := by rw [← Finset.sum_mul, m.sum_one, one_mul]
    rw [bound]
    refine (add_le_add le_rfl (Finset.sum_le_sum (fun a _ => step a))).trans ?_
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    change 1 - overlap (P h) (Q h) + ((∑ a, min (P h a) (Q h a) *
      charge ((T a).predictive p) (K a) (G a)) + overlap (P h) (Q h) * e) ≤
      1 - ρ + ρ * c + ρ * e
    linarith only [loc.charge_le h p hr, mul_nonneg (sub_nonneg.mpr (loc.overlap_le h p hr))
      (sub_nonneg.mpr (le_of_not_ge hc))]

include hl in
theorem uniform_discounted_bound (loc : Region T K G P Q R ρ c) (hr : R h p)
    (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hc : 0 ≤ c) :
    (1 - β) * |gap T K G P Q loss h p β| ≤
      min β (β * (1 - ρ + ρ * c) / (1 - β * ρ)) := by
  refine le_trans ?_ (envelope_value hβ hρ hc)
  refine mul_le_mul_of_nonneg_left ((discounted_bound T K G P Q loss h p hl hβ).trans ?_)
    (sub_nonneg.mpr hβ.2.le)
  exact (summable hβ (budgets_range T K G P Q h p)).tsum_le_tsum (fun n =>
    mul_le_mul_of_nonneg_left (bound_le_envelope T K G P Q h p loc hr hρ.1 n) (pow_nonneg hβ.1 n))
    (summable hβ (envelope_range hρ hc))

end
end FEP.DiscountedControl
