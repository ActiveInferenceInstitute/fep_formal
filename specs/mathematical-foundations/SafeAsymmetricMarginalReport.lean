import SafeMarginalReport
import SafeAsymmetricReport

/-!
# Safe asymmetric decisions under fixed-report-marginal contamination

Combine two extensions of the safe binary report: false positives and false
negatives have different costs `c01`, `c10 > 0`, and the contaminant keeps the
nominal report marginal while choosing an arbitrary within-report state law
`ρ y` at every report. The exact contaminated saving is the retained nominal
asymmetric saving plus a report-margin-weighted conditional contrast sum. The
worst conditional law puts all replacement mass on the baseline label, so the
worst saving pays a weighted sum—not a peak—over reports. At each report the
net balance compares the retained asymmetric edge with the charged baseline
class cost times the report margin; clipping its positive part yields the exact
maximin over randomized challengers and a deterministic switching rule that
keeps the baseline on ties.
-/

namespace FEP.SafeAsymmetricMarginalReport
open FEP FEP.SafeReport FEP.SafeMarginalReport FEP.SafeAsymmetricReport
noncomputable section

variable {Y : Type*}

/-- Signed asymmetric contrast of one within-report law under the baseline
reversal at report `y`. -/
def acontrast (c01 c10 : ℝ) (b : Y → Bool) (y : Y) (σ : FiniteLaw Bool) : ℝ :=
  ∑ x, σ.mass x * (aloss c01 c10 x (b y) - aloss c01 c10 x (!(b y)))

/-- Every within-report law pays at least the baseline-class cost under reversal. -/
theorem acontrast_ge (c01 c10 : ℝ) (h01 : 0 < c01) (h10 : 0 < c10)
    (b : Y → Bool) (y : Y) (σ : FiniteLaw Bool) :
    -acost c01 c10 b y ≤ acontrast c01 c10 b y σ := by
  have hsum : σ.mass true + σ.mass false = 1 := by
    simpa [Fintype.sum_bool] using σ.sum_one
  cases hb : b y <;> simp [acontrast, aloss, acost, hb]
  · nlinarith [σ.nonneg true, h01, h10, hsum]
  · nlinarith [σ.nonneg false, h01, h10, hsum]

/-- The point law at the baseline label attains the lower contrast bound. -/
theorem acontrast_pointMass (c01 c10 : ℝ) (b : Y → Bool) (y : Y) :
    acontrast c01 c10 b y (FiniteLaw.pointMass (b y)) =
      -acost c01 c10 b y := by
  cases hb : b y <;>
    simp [acontrast, aloss, acost, FiniteLaw.pointMass, hb]

/-- Weighted report-marginal charge `∑ y, margin μ y * arate c01 c10 b q y`. -/
def apenalty [Fintype Y] (c01 c10 : ℝ) (μ : Bool → Y → ℝ) (b : Y → Bool)
    (q : FiniteKernel Y Bool) : ℝ :=
  ∑ y, margin μ y * arate c01 c10 b q y

/-- The marginal contaminant is affine in the nominal mass at each report. -/
theorem aedge_marginal [Fintype Y] (c01 c10 : ℝ) (μ : Bool → Y → ℝ)
    (b : Y → Bool) (t : ℝ) (ρ : Y → FiniteLaw Bool) (y : Y) :
    aedge c01 c10 (marginal μ t ρ) b y =
      (1 - t) * aedge c01 c10 μ b y +
        t * margin μ y * acontrast c01 c10 b y (ρ y) := by
  unfold aedge acontrast marginal margin
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Exact contaminated asymmetric saving expanded over the contamination laws. -/
theorem asaving_marginal [Fintype Y] (c01 c10 : ℝ) (μ : Bool → Y → ℝ)
    (b : Y → Bool) (q : FiniteKernel Y Bool) (t : ℝ)
    (ρ : Y → FiniteLaw Bool) :
    asaving c01 c10 (marginal μ t ρ) b q =
      (1 - t) * asaving c01 c10 μ b q +
        t * ∑ y, margin μ y * rate b q y *
          acontrast c01 c10 b y (ρ y) := by
  rw [asaving_eq, asaving_eq, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  rw [aedge_marginal]
  ring

/-- Placing every replacement on the baseline label attains the worst saving. -/
theorem asaving_marginal_attack [Fintype Y] (c01 c10 : ℝ) (μ : Bool → Y → ℝ)
    (b : Y → Bool) (q : FiniteKernel Y Bool) (t : ℝ) :
    asaving c01 c10 (marginal μ t (baselineLaw b)) b q =
      (1 - t) * asaving c01 c10 μ b q - t * apenalty c01 c10 μ b q := by
  rw [asaving_marginal]
  have h :
      ∑ y, margin μ y * rate b q y *
          acontrast c01 c10 b y (baselineLaw b y) =
        -apenalty c01 c10 μ b q := by
    rw [apenalty, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro y _
    have hbase : baselineLaw b y = FiniteLaw.pointMass (b y) := rfl
    rw [hbase, acontrast_pointMass]
    unfold arate
    ring
  rw [h, mul_neg]
  ring

/-- Every contaminant family pays at least the baseline-label worst saving. -/
theorem asaving_marginal_lower [Fintype Y] (c01 c10 : ℝ) (h01 : 0 < c01)
    (h10 : 0 < c10) (μ : Bool → Y → ℝ) (b : Y → Bool)
    (q : FiniteKernel Y Bool) {t : ℝ} (ht : 0 ≤ t)
    (hm : ∀ y, 0 ≤ margin μ y) (ρ : Y → FiniteLaw Bool) :
    (1 - t) * asaving c01 c10 μ b q - t * apenalty c01 c10 μ b q ≤
      asaving c01 c10 (marginal μ t ρ) b q := by
  rw [asaving_marginal]
  have hterm (y : Y) :
      -(margin μ y * arate c01 c10 b q y) ≤
        margin μ y * rate b q y * acontrast c01 c10 b y (ρ y) := by
    have hc := acontrast_ge c01 c10 h01 h10 b y (ρ y)
    have hprod : 0 ≤ margin μ y * rate b q y :=
      mul_nonneg (hm y) (rate_mem b q y).1
    have hle := mul_le_mul_of_nonneg_left hc hprod
    calc
      -(margin μ y * arate c01 c10 b q y)
          = (margin μ y * rate b q y) * (-acost c01 c10 b y) := by
            unfold arate
            ring
      _ ≤ (margin μ y * rate b q y) * acontrast c01 c10 b y (ρ y) := hle
      _ = margin μ y * rate b q y * acontrast c01 c10 b y (ρ y) := by ring
  have hsum :
      -apenalty c01 c10 μ b q ≤
        ∑ y, margin μ y * rate b q y * acontrast c01 c10 b y (ρ y) := by
    rw [apenalty, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun y _ => hterm y
  have hscaled := mul_le_mul_of_nonneg_left hsum ht
  linarith

/-- Safety of `q` against every report-marginal contaminant family. -/
def protects [Fintype Y] (c01 c10 : ℝ) (μ : Bool → Y → ℝ) (b : Y → Bool)
    (q : FiniteKernel Y Bool) (t r : ℝ) : Prop :=
  ∀ ρ : Y → FiniteLaw Bool, r ≤ asaving c01 c10 (marginal μ t ρ) b q

/-- Protection against all `ρ` is a single inequality at the baseline-label law. -/
theorem protects_iff [Fintype Y] (c01 c10 : ℝ) (h01 : 0 < c01)
    (h10 : 0 < c10) (μ : Bool → Y → ℝ) (b : Y → Bool)
    (q : FiniteKernel Y Bool) (t : ℝ) (ht : 0 ≤ t)
    (hm : ∀ y, 0 ≤ margin μ y) {r : ℝ} :
    protects c01 c10 μ b q t r ↔
      r ≤ (1 - t) * asaving c01 c10 μ b q - t * apenalty c01 c10 μ b q := by
  constructor
  · intro h
    have hb := h (baselineLaw b)
    rwa [asaving_marginal_attack] at hb
  · intro h ρ
    exact h.trans (asaving_marginal_lower c01 c10 h01 h10 μ b q ht hm ρ)

/-- Per-report net edge after charging the baseline class at the report margin. -/
def balance [Fintype Y] (c01 c10 : ℝ) (μ : Bool → Y → ℝ) (b : Y → Bool)
    (t : ℝ) (y : Y) : ℝ :=
  (1 - t) * aedge c01 c10 μ b y - t * margin μ y * acost c01 c10 b y

/-- Sum of positive per-report net balances. -/
def upside [Fintype Y] (c01 c10 : ℝ) (μ : Bool → Y → ℝ) (b : Y → Bool)
    (t : ℝ) : ℝ :=
  ∑ y, max (balance c01 c10 μ b t y) 0

/-- Deterministic rule that switches exactly where the net balance is strictly
positive. Equality keeps the baseline. -/
def switchRule [Fintype Y] (c01 c10 : ℝ) (μ : Bool → Y → ℝ) (b : Y → Bool)
    (t : ℝ) (y : Y) : Bool :=
  if t * margin μ y * acost c01 c10 b y < (1 - t) * aedge c01 c10 μ b y then
    !(b y)
  else b y

/-- The worst saving of `q` is the rate-weighted sum of per-report balances. -/
theorem guarantee_eq [Fintype Y] (c01 c10 : ℝ) (μ : Bool → Y → ℝ)
    (b : Y → Bool) (q : FiniteKernel Y Bool) (t : ℝ) :
    (1 - t) * asaving c01 c10 μ b q - t * apenalty c01 c10 μ b q =
      ∑ y, rate b q y * balance c01 c10 μ b t y := by
  rw [asaving_eq, apenalty, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  unfold balance arate
  ring

theorem guarantee_le_upside [Fintype Y] (c01 c10 : ℝ) (μ : Bool → Y → ℝ)
    (b : Y → Bool) (q : FiniteKernel Y Bool) (t : ℝ) :
    (1 - t) * asaving c01 c10 μ b q - t * apenalty c01 c10 μ b q ≤
      upside c01 c10 μ b t := by
  rw [guarantee_eq, upside]
  apply Finset.sum_le_sum
  intro y _
  by_cases h : 0 ≤ balance c01 c10 μ b t y
  · rw [max_eq_left h]
    simpa using mul_le_mul_of_nonneg_right (rate_mem b q y).2 h
  · rw [max_eq_right (le_of_not_ge h)]
    exact mul_nonpos_of_nonneg_of_nonpos (rate_mem b q y).1 (le_of_not_ge h)

theorem switch_rate [Fintype Y] (c01 c10 : ℝ) (μ : Bool → Y → ℝ)
    (b : Y → Bool) (t : ℝ) (y : Y) :
    rate b (FiniteKernel.deterministic (switchRule c01 c10 μ b t)) y =
      if 0 < balance c01 c10 μ b t y then 1 else 0 := by
  have hiff : 0 < balance c01 c10 μ b t y ↔
      t * margin μ y * acost c01 c10 b y < (1 - t) * aedge c01 c10 μ b y := by
    unfold balance
    constructor <;> intro h <;> linarith
  by_cases h : 0 < balance c01 c10 μ b t y
  · have hh := hiff.mp h
    simp [rate, FiniteKernel.deterministic, switchRule, h, hh]
  · have hh : ¬ t * margin μ y * acost c01 c10 b y <
        (1 - t) * aedge c01 c10 μ b y := fun h' => h (hiff.mpr h')
    simp [rate, FiniteKernel.deterministic, switchRule, h, hh]

/-- The deterministic switching rule attains the clipped upside exactly. -/
theorem switch_guarantee [Fintype Y] (c01 c10 : ℝ) (μ : Bool → Y → ℝ)
    (b : Y → Bool) (t : ℝ) :
    (1 - t) * asaving c01 c10 μ b
        (FiniteKernel.deterministic (switchRule c01 c10 μ b t)) -
      t * apenalty c01 c10 μ b
        (FiniteKernel.deterministic (switchRule c01 c10 μ b t)) =
        upside c01 c10 μ b t := by
  rw [guarantee_eq, upside]
  apply Finset.sum_congr rfl
  intro y _
  rw [switch_rate]
  by_cases h : 0 < balance c01 c10 μ b t y
  · simp [h, max_eq_left h.le]
  · have hle : balance c01 c10 μ b t y ≤ 0 := le_of_not_gt h
    simp [h, max_eq_right hle]

/-- Exact maximin over all randomized binary challengers. -/
theorem maximin [Fintype Y] (c01 c10 : ℝ) (h01 : 0 < c01) (h10 : 0 < c10)
    (μ : Bool → Y → ℝ) (b : Y → Bool) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hm : ∀ y, 0 ≤ margin μ y) :
    IsGreatest
      {r | ∃ p : FiniteKernel Y Bool, protects c01 c10 μ b p t r}
      (upside c01 c10 μ b t) := by
  constructor
  · refine ⟨FiniteKernel.deterministic (switchRule c01 c10 μ b t), ?_⟩
    rw [protects_iff c01 c10 h01 h10 μ b _ t ht.1 hm]
    exact (switch_guarantee c01 c10 μ b t).ge
  · rintro r ⟨p, hp⟩
    rw [protects_iff c01 c10 h01 h10 μ b p t ht.1 hm] at hp
    exact hp.trans (guarantee_le_upside c01 c10 μ b p t)

/-! ## Recoveries and boundaries -/

theorem balance_zero [Fintype Y] (c01 c10 : ℝ) (μ : Bool → Y → ℝ)
    (b : Y → Bool) (y : Y) :
    balance c01 c10 μ b 0 y = aedge c01 c10 μ b y := by
  unfold balance
  ring

theorem upside_zero [Fintype Y] (c01 c10 : ℝ) (μ : Bool → Y → ℝ)
    (b : Y → Bool) :
    upside c01 c10 μ b 0 = ∑ y, max (aedge c01 c10 μ b y) 0 := by
  unfold upside
  apply Finset.sum_congr rfl
  intro y _
  rw [balance_zero]

theorem upside_zero_profit [Fintype Y] (c01 c10 : ℝ) (μ : Bool → Y → ℝ)
    (b : Y → Bool) :
    upside c01 c10 μ b 0 =
      profit (μ := μ) (b := b) c01 c10 false +
        profit (μ := μ) (b := b) c01 c10 true := by
  rw [upside_zero, ← profit_add μ b c01 c10]

theorem upside_zero_avalue [Fintype Y] (c01 c10 : ℝ) (h01 : 0 < c01)
    (h10 : 0 < c10) (μ : Bool → Y → ℝ) (b : Y → Bool) :
    upside c01 c10 μ b 0 = avalue μ b 0 c01 c10 := by
  let p0 := profit (μ := μ) (b := b) c01 c10 false
  let p1 := profit (μ := μ) (b := b) c01 c10 true
  have hp0 : 0 ≤ p0 := by
    unfold p0 profit
    exact Finset.sum_nonneg fun y _ => by
      split <;> simp
  have hp1 : 0 ≤ p1 := by
    unfold p1 profit
    exact Finset.sum_nonneg fun y _ => by
      split <;> simp
  have hcand0 : cand0 μ b 0 c01 c10 =
      p0 + min 1 (c01 / c10) * p1 := by
    unfold cand0
    ring
  have hcand1 : cand1 μ b 0 c01 c10 =
      p1 + min 1 (c10 / c01) * p0 := by
    unfold cand1
    ring
  have hmax : max (cand0 μ b 0 c01 c10) (cand1 μ b 0 c01 c10) = p0 + p1 := by
    rcases le_total c01 c10 with hle | hle
    · have hm1 : min 1 (c10 / c01) = 1 :=
        min_eq_left ((one_le_div h01).mpr hle)
      have hcand1' : cand1 μ b 0 c01 c10 = p1 + p0 := by
        rw [hcand1, hm1, one_mul]
      have hcand_le : cand0 μ b 0 c01 c10 ≤ p0 + p1 := by
        rw [hcand0]
        have hmin : min 1 (c01 / c10) ≤ 1 := min_le_left _ _
        have hmul : min 1 (c01 / c10) * p1 ≤ 1 * p1 :=
          mul_le_mul_of_nonneg_right hmin hp1
        linarith
      rw [hcand1', max_eq_right (by linarith [hcand_le])]
      ring
    · have hm0 : min 1 (c01 / c10) = 1 :=
        min_eq_left ((one_le_div h10).mpr hle)
      have hcand0' : cand0 μ b 0 c01 c10 = p0 + p1 := by
        rw [hcand0, hm0, one_mul]
      have hcand_le : cand1 μ b 0 c01 c10 ≤ p0 + p1 := by
        rw [hcand1]
        have hmin : min 1 (c10 / c01) ≤ 1 := min_le_left _ _
        have hmul : min 1 (c10 / c01) * p0 ≤ 1 * p0 :=
          mul_le_mul_of_nonneg_right hmin hp0
        linarith
      rw [hcand0', max_eq_left (by linarith [hcand_le])]
  have hval : avalue μ b 0 c01 c10 = p0 + p1 := by
    unfold avalue
    rw [hmax]
    exact max_eq_right (add_nonneg hp0 hp1)
  rw [upside_zero_profit, hval]

theorem upside_one [Fintype Y] (c01 c10 : ℝ) (h01 : 0 < c01)
    (h10 : 0 < c10) (μ : Bool → Y → ℝ) (b : Y → Bool)
    (hm : ∀ y, 0 ≤ margin μ y) :
    upside c01 c10 μ b 1 = 0 := by
  unfold upside
  apply Finset.sum_eq_zero
  intro y _
  have hc := (acost_pos c01 c10 h01 h10 b y).le
  have hterm : 0 ≤ margin μ y * acost c01 c10 b y := mul_nonneg (hm y) hc
  have hb : balance c01 c10 μ b 1 y ≤ 0 := by
    unfold balance
    rw [show (1 - (1 : ℝ)) * aedge c01 c10 μ b y = 0 by ring,
      show (1 : ℝ) * margin μ y * acost c01 c10 b y =
        margin μ y * acost c01 c10 b y by ring]
    linarith
  rw [max_eq_right hb]

theorem apenalty_nonneg [Fintype Y] (c01 c10 : ℝ) (h01 : 0 < c01)
    (h10 : 0 < c10) (μ : Bool → Y → ℝ) (b : Y → Bool)
    (q : FiniteKernel Y Bool) (hm : ∀ y, 0 ≤ margin μ y) :
    0 ≤ apenalty c01 c10 μ b q := by
  unfold apenalty
  exact Finset.sum_nonneg fun y _ =>
    mul_nonneg (hm y) (arate_mem h01 h10 b q y).1

theorem guarantee_one_nonpos [Fintype Y] (c01 c10 : ℝ) (h01 : 0 < c01)
    (h10 : 0 < c10) (μ : Bool → Y → ℝ) (b : Y → Bool)
    (q : FiniteKernel Y Bool) (hm : ∀ y, 0 ≤ margin μ y) :
    (1 - (1 : ℝ)) * asaving c01 c10 μ b q -
      1 * apenalty c01 c10 μ b q ≤ 0 := by
  have hzero : (1 - (1 : ℝ)) * asaving c01 c10 μ b q = 0 := by ring
  have hp := apenalty_nonneg c01 c10 h01 h10 μ b q hm
  linarith

/-- Keeping the baseline guarantees zero saving against every contaminant family. -/
theorem baseline_protects [Fintype Y] (c01 c10 : ℝ) (μ : Bool → Y → ℝ)
    (b : Y → Bool) (t : ℝ) :
    protects c01 c10 μ b (FiniteKernel.deterministic b) t 0 := by
  intro ρ
  rw [asaving_keep (marginal μ t ρ) b c01 c10]

theorem maximin_one [Fintype Y] (c01 c10 : ℝ) (h01 : 0 < c01)
    (h10 : 0 < c10) (μ : Bool → Y → ℝ) (b : Y → Bool)
    (hm : ∀ y, 0 ≤ margin μ y) :
    IsGreatest
      {r | ∃ p : FiniteKernel Y Bool, protects c01 c10 μ b p 1 r} 0 := by
  rw [← upside_one c01 c10 h01 h10 μ b hm]
  exact maximin c01 c10 h01 h10 μ b 1 ⟨by norm_num, by norm_num⟩ hm

/-! ### Equal-cost recovery of the symmetric marginal model -/

theorem asaving_equal [Fintype Y] (c : ℝ) (μ : Bool → Y → ℝ)
    (b : Y → Bool) (q : FiniteKernel Y Bool) :
    asaving c c μ b q = c * saving μ b q := by
  rw [asaving_eq, saving_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [aedge_equal μ b c y]
  ring

theorem balance_equal [Fintype Y] (c : ℝ) (μ : Bool → Y → ℝ)
    (b : Y → Bool) (t : ℝ) (y : Y) :
    balance c c μ b t y = c * SafeMarginalReport.balance μ b t y := by
  unfold balance SafeMarginalReport.balance
  rw [aedge_equal μ b c y]
  have hc : acost c c b y = c := by
    unfold acost
    cases b y <;> simp
  rw [hc]
  ring

theorem upside_equal [Fintype Y] (c : ℝ) (hc : 0 < c) (μ : Bool → Y → ℝ)
    (b : Y → Bool) (t : ℝ) :
    upside c c μ b t = c * SafeMarginalReport.upside μ b t := by
  unfold upside SafeMarginalReport.upside
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [balance_equal c μ b t y]
  by_cases h : 0 ≤ SafeMarginalReport.balance μ b t y
  · rw [max_eq_left (mul_nonneg hc.le h), max_eq_left h]
  · have hn : SafeMarginalReport.balance μ b t y ≤ 0 := le_of_not_ge h
    rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc.le hn), max_eq_right hn]
    ring

/-- Equal positive costs scale the symmetric report-marginal maximin by `c`. -/
theorem maximin_equal [Fintype Y] (c : ℝ) (hc : 0 < c) (μ : Bool → Y → ℝ)
    (b : Y → Bool) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hm : ∀ y, 0 ≤ margin μ y) :
    IsGreatest
      {r | ∃ p : FiniteKernel Y Bool, protects c c μ b p t r}
      (c * SafeMarginalReport.upside μ b t) := by
  rw [← upside_equal c hc μ b t]
  exact maximin c c hc hc μ b t ht hm

/-! ### Zero margin, nonpositive edges, and ties -/

theorem balance_of_margin_zero [Fintype Y] (c01 c10 : ℝ) (μ : Bool → Y → ℝ)
    (b : Y → Bool) (t : ℝ) (y : Y) (hy : margin μ y = 0) :
    balance c01 c10 μ b t y = (1 - t) * aedge c01 c10 μ b y := by
  unfold balance
  rw [hy]
  ring

theorem balance_nonpos_of_aedge_nonpos [Fintype Y] (c01 c10 : ℝ)
    (h01 : 0 < c01) (h10 : 0 < c10) (μ : Bool → Y → ℝ) (b : Y → Bool)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (y : Y)
    (hm : 0 ≤ margin μ y) (he : aedge c01 c10 μ b y ≤ 0) :
    balance c01 c10 μ b t y ≤ 0 := by
  unfold balance
  have hc := acost_pos c01 c10 h01 h10 b y
  have hcoef : 0 ≤ 1 - t := by linarith
  have h1 : (1 - t) * aedge c01 c10 μ b y ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hcoef he
  have h2 : 0 ≤ t * margin μ y * acost c01 c10 b y :=
    mul_nonneg (mul_nonneg ht0 hm) hc.le
  linarith

theorem term_zero_of_aedge_nonpos [Fintype Y] (c01 c10 : ℝ)
    (h01 : 0 < c01) (h10 : 0 < c10) (μ : Bool → Y → ℝ) (b : Y → Bool)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (y : Y)
    (hm : 0 ≤ margin μ y) (he : aedge c01 c10 μ b y ≤ 0) :
    max (balance c01 c10 μ b t y) 0 = 0 := by
  rw [max_eq_right (balance_nonpos_of_aedge_nonpos c01 c10 h01 h10 μ b
    ht0 ht1 y hm he)]

theorem switchRule_of_balance_nonpos [Fintype Y] (c01 c10 : ℝ)
    (μ : Bool → Y → ℝ) (b : Y → Bool) (t : ℝ) (y : Y)
    (h : balance c01 c10 μ b t y ≤ 0) :
    switchRule c01 c10 μ b t y = b y := by
  have hnot : ¬ t * margin μ y * acost c01 c10 b y <
      (1 - t) * aedge c01 c10 μ b y := by
    unfold balance at h
    linarith
  simp [switchRule, hnot]

theorem switchRule_of_balance_pos [Fintype Y] (c01 c10 : ℝ)
    (μ : Bool → Y → ℝ) (b : Y → Bool) (t : ℝ) (y : Y)
    (h : 0 < balance c01 c10 μ b t y) :
    switchRule c01 c10 μ b t y = !(b y) := by
  have hlt : t * margin μ y * acost c01 c10 b y <
      (1 - t) * aedge c01 c10 μ b y := by
    unfold balance at h
    linarith
  simp [switchRule, hlt]

theorem switchRule_of_aedge_nonpos [Fintype Y] (c01 c10 : ℝ)
    (h01 : 0 < c01) (h10 : 0 < c10) (μ : Bool → Y → ℝ) (b : Y → Bool)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (y : Y)
    (hm : 0 ≤ margin μ y) (he : aedge c01 c10 μ b y ≤ 0) :
    switchRule c01 c10 μ b t y = b y :=
  switchRule_of_balance_nonpos c01 c10 μ b t y
    (balance_nonpos_of_aedge_nonpos c01 c10 h01 h10 μ b ht0 ht1 y hm he)

theorem switchRule_tie [Fintype Y] (c01 c10 : ℝ) (μ : Bool → Y → ℝ)
    (b : Y → Bool) (t : ℝ) (y : Y)
    (h : t * margin μ y * acost c01 c10 b y =
      (1 - t) * aedge c01 c10 μ b y) :
    switchRule c01 c10 μ b t y = b y ∧ balance c01 c10 μ b t y = 0 := by
  have hb : balance c01 c10 μ b t y = 0 := by
    unfold balance
    linarith
  exact ⟨switchRule_of_balance_nonpos c01 c10 μ b t y hb.le, hb⟩

end
end FEP.SafeAsymmetricMarginalReport
