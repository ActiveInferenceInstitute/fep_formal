import SafeReport

/-!
# Fixed-report-marginal contamination of a safe binary decision

Replace a fraction `t` of the nominal report distribution, but keep a
contaminant whose mass is proportional to the nominal report marginal and
whose within-report state law `ρ y` is arbitrary. The worst saving then pays
the baseline-reversal rate against that report marginal, and the uniform
maximin becomes a sum of clipped per-report margins.
-/

namespace FEP.SafeMarginalReport
open FEP FEP.SafeReport FEP.DriftReport
noncomputable section

variable {Y : Type*} [Fintype Y] (μ : Bool → Y → ℝ) (b : Y → Bool)
  (q : FiniteKernel Y Bool) (t : ℝ)

/-- Nominal mass of one report, summing over the binary state. -/
def margin (y : Y) : ℝ := μ false y + μ true y

/-- Marginal contamination: retained nominal mass plus report-proportional
replacement drawn from `ρ y` at each report `y`. -/
def marginal (μ : Bool → Y → ℝ) (t : ℝ) (ρ : Y → FiniteLaw Bool) (x : Bool) (y : Y) : ℝ :=
  (1 - t) * μ x y + t * margin μ y * (ρ y).mass x

/-- Worst-case inverse gain over the report marginal. -/
def penalty := ∑ y, margin μ y * rate b q y

/-- Exact saving under marginal contamination. -/
theorem saving_marginal (ρ : Y → FiniteLaw Bool) :
    saving (marginal μ t ρ) b q =
      (1 - t) * saving μ b q +
        t * ∑ y, margin μ y * rate b q y *
          ((ρ y).mass (!(b y)) - (ρ y).mass (b y)) := by
  rw [saving_eq, saving_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  simp only [edge, marginal]
  ring

/-- Point contaminant that puts every report's replacement mass on the
baseline label. -/
def baselineLaw : Y → FiniteLaw Bool := fun y => FiniteLaw.pointMass (b y)

theorem saving_marginal_attack :
    saving (marginal μ t (baselineLaw b)) b q =
      (1 - t) * saving μ b q - t * penalty μ b q := by
  rw [saving_marginal]
  have h :
      ∑ y, margin μ y * rate b q y *
          ((baselineLaw b y).mass (!(b y)) - (baselineLaw b y).mass (b y)) =
        -penalty μ b q := by
    rw [penalty, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro y _
    cases hb : b y <;> simp [baselineLaw, FiniteLaw.pointMass, hb]
  rw [h, mul_neg]
  ring

theorem saving_marginal_lower (ht : 0 ≤ t) (hm : ∀ y, 0 ≤ margin μ y)
    (ρ : Y → FiniteLaw Bool) :
    (1 - t) * saving μ b q - t * penalty μ b q ≤
      saving (marginal μ t ρ) b q := by
  rw [saving_marginal]
  have hterm (y : Y) :
      -(margin μ y * rate b q y) ≤
        margin μ y * rate b q y *
          ((ρ y).mass (!(b y)) - (ρ y).mass (b y)) := by
    have hdiff : -1 ≤ (ρ y).mass (!(b y)) - (ρ y).mass (b y) := by
      linarith [(ρ y).nonneg (!(b y)), (ρ y).mass_le_one (b y)]
    have hprod : 0 ≤ margin μ y * rate b q y :=
      mul_nonneg (hm y) (rate_mem b q y).1
    have h := mul_le_mul_of_nonneg_left hdiff hprod
    simpa using h
  have hsum :
      -penalty μ b q ≤
        ∑ y, margin μ y * rate b q y *
          ((ρ y).mass (!(b y)) - (ρ y).mass (b y)) := by
    rw [penalty, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun y _ => hterm y
  have hscaled := mul_le_mul_of_nonneg_left hsum ht
  linarith

/-- Safety of `q` against every marginal contaminant. -/
def protects (μ : Bool → Y → ℝ) (b : Y → Bool) (q : FiniteKernel Y Bool)
    (t r : ℝ) :=
  ∀ ρ : Y → FiniteLaw Bool, r ≤ saving (marginal μ t ρ) b q

theorem protects_iff (ht : 0 ≤ t) (hm : ∀ y, 0 ≤ margin μ y) {r : ℝ} :
    protects μ b q t r ↔
      r ≤ (1 - t) * saving μ b q - t * penalty μ b q := by
  constructor
  · intro h
    have hb := h (baselineLaw b)
    rwa [saving_marginal_attack] at hb
  · intro h ρ
    exact h.trans (saving_marginal_lower μ b q t ht hm ρ)

/-- Per-report net edge after charging the baseline label at rate `t`. -/
def balance (μ : Bool → Y → ℝ) (b : Y → Bool) (t : ℝ) (y : Y) : ℝ :=
  (1 - t) * edge μ b y - t * margin μ y

/-- Sum of positive net edges. -/
def upside (μ : Bool → Y → ℝ) (b : Y → Bool) (t : ℝ) : ℝ :=
  ∑ y, max (balance μ b t y) 0

/-- Deterministic rule that switches exactly where the net edge is strictly
positive; equality keeps the baseline. -/
def switchRule (μ : Bool → Y → ℝ) (b : Y → Bool) (t : ℝ) (y : Y) : Bool :=
  if t * margin μ y < (1 - t) * edge μ b y then !(b y) else b y

theorem guarantee_eq (q : FiniteKernel Y Bool) :
    (1 - t) * saving μ b q - t * penalty μ b q =
      ∑ y, rate b q y * balance μ b t y := by
  rw [saving_eq, penalty, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  simp only [balance]
  ring

theorem guarantee_le_upside (q : FiniteKernel Y Bool) :
    (1 - t) * saving μ b q - t * penalty μ b q ≤ upside μ b t := by
  rw [guarantee_eq, upside]
  apply Finset.sum_le_sum
  intro y _
  by_cases h : 0 ≤ balance μ b t y
  · rw [max_eq_left h]
    simpa using mul_le_mul_of_nonneg_right (rate_mem b q y).2 h
  · rw [max_eq_right (le_of_not_ge h)]
    exact mul_nonpos_of_nonneg_of_nonpos (rate_mem b q y).1 (le_of_not_ge h)

theorem switch_rate (y : Y) :
    rate b (FiniteKernel.deterministic (switchRule μ b t)) y =
      if 0 < balance μ b t y then 1 else 0 := by
  have hiff : 0 < balance μ b t y ↔ t * margin μ y < (1 - t) * edge μ b y := by
    unfold balance
    constructor <;> intro h <;> linarith
  by_cases h : 0 < balance μ b t y
  · have hh := hiff.mp h
    simp [rate, FiniteKernel.deterministic, switchRule, h, hh]
  · have hh : ¬ t * margin μ y < (1 - t) * edge μ b y := fun h' => h (hiff.mpr h')
    simp [rate, FiniteKernel.deterministic, switchRule, h, hh]

theorem switch_guarantee :
    (1 - t) * saving μ b (FiniteKernel.deterministic (switchRule μ b t)) -
      t * penalty μ b (FiniteKernel.deterministic (switchRule μ b t)) =
        upside μ b t := by
  rw [guarantee_eq, upside]
  apply Finset.sum_congr rfl
  intro y _
  rw [switch_rate]
  by_cases h : 0 < balance μ b t y
  · simp [h, max_eq_left h.le]
  · have hle : balance μ b t y ≤ 0 := le_of_not_gt h
    simp [h, max_eq_right hle]

variable [Nonempty Y]

omit [Nonempty Y] in
/-- Maximum worst-case saving over all randomized binary challengers.
Nonemptiness is not needed: the per-report maximum is explicit. -/
theorem maximin (ht : t ∈ Set.Icc (0 : ℝ) 1) (hm : ∀ y, 0 ≤ margin μ y) :
    IsGreatest
      {r | ∃ p : FiniteKernel Y Bool, protects μ b p t r}
      (upside μ b t) := by
  constructor
  · refine ⟨FiniteKernel.deterministic (switchRule μ b t), ?_⟩
    rw [protects_iff μ b _ t ht.1 hm]
    exact (switch_guarantee μ b t).ge
  · rintro r ⟨p, hp⟩
    rw [protects_iff μ b p t ht.1 hm] at hp
    exact hp.trans (guarantee_le_upside μ b t p)

end
end FEP.SafeMarginalReport
