import DriftReport

/-!
# Safe improvement over a fixed binary decision

For mismatch loss the adversary can put its entire replacement budget on a
report where the new policy departs most from the baseline. This gives a
single charge across all changed reports and an exact maximin policy.
-/

namespace FEP.SafeReport
open FEP FEP.DriftReport
noncomputable section

variable {Y : Type*} [Fintype Y] (μ : Bool → Y → ℝ) (b : Y → Bool)
  (q : FiniteKernel Y Bool) (t : ℝ)

def err (x a : Bool) : ℝ := if x = a then 0 else 1

/-- Signed nominal saving from reversing the baseline at one report. -/
def edge (y : Y) := μ (!(b y)) y - μ (b y) y

def upside := ∑ y, max (edge μ b y) 0

def rate (y : Y) := q y (!(b y))

def saving := gain (FiniteKernel.deterministic b) q err μ

theorem rate_mem (y : Y) : rate b q y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨q.nonneg _ _, (q.row y).mass_le_one _⟩

theorem contrast_eq (x : Bool) (y : Y) :
    contrast (FiniteKernel.deterministic b) q (err x) y =
      if x = b y then -rate b q y else rate b q y := by
  have h := q.sum_one y
  simp at h
  cases x <;> cases hb : b y <;>
    simp [contrast, FiniteKernel.deterministic, rate, err, hb] <;> linarith

theorem saving_eq : saving μ b q = ∑ y, rate b q y * edge μ b y := by
  rw [saving, gain, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  cases hb : b y <;> simp [contrast_eq, edge, hb] <;> ring

theorem upside_nonneg : 0 ≤ upside μ b :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

/-- Replacing the baseline only on profitable reports. -/
def revise (y : Y) := if 0 < edge μ b y then !(b y) else b y

theorem keep : saving μ b (FiniteKernel.deterministic b) = 0 := by
  simp [saving_eq, rate, FiniteKernel.deterministic]

theorem revise_eq : saving μ b (FiniteKernel.deterministic (revise μ b)) = upside μ b := by
  rw [saving_eq, upside]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : 0 < edge μ b y
  · simp [rate, FiniteKernel.deterministic, revise, h, max_eq_left h.le]
  · simp [rate, FiniteKernel.deterministic, revise, h, max_eq_right (le_of_not_gt h)]

theorem ceiling {c : ℝ} (hq : ∀ y, rate b q y ≤ c) :
    saving μ b q ≤ c * upside μ b := by
  rw [saving_eq, upside, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  by_cases h : 0 ≤ edge μ b y
  · rw [max_eq_left h]
    exact mul_le_mul_of_nonneg_right (hq y) h
  · rw [max_eq_right (le_of_not_ge h), mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (rate_mem b q y).1 (le_of_not_ge h)

theorem lower {c : ℝ} (hq : ∀ y, rate b q y ≤ c) (ht : 0 ≤ t)
    (ξ : FiniteLaw (Bool × Y)) :
    (1 - t) * saving μ b q - t * c ≤ saving (contaminate μ t ξ) b q := by
  have h (z : Bool × Y) :
      -c ≤ contrast (FiniteKernel.deterministic b) q (err z.1) z.2 := by
    rw [contrast_eq]
    split <;> linarith [hq z.2, (rate_mem b q z.2).1]
  have he := Finset.sum_le_sum (s := Finset.univ) fun z _ =>
    mul_le_mul_of_nonneg_left (h z) (ξ.nonneg z)
  rw [← Finset.sum_mul, ξ.sum_one, one_mul] at he
  unfold saving
  rw [affine]
  linarith [mul_le_mul_of_nonneg_left he ht]

theorem attack (y : Y) :
    ∃ ξ : FiniteLaw (Bool × Y), saving (contaminate μ t ξ) b q =
      (1 - t) * saving μ b q - t * rate b q y := by
  classical
  refine ⟨FiniteLaw.pointMass (b y, y), ?_⟩
  unfold saving
  rw [affine]
  simp only [FiniteLaw.pointMass, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, contrast_eq]
  simp [sub_eq_add_neg]

/-- Safety includes equality. The test is simultaneous over all reports. -/
def protects (r : ℝ) :=
  ∀ ξ : FiniteLaw (Bool × Y), r ≤ saving (contaminate μ t ξ) b q

variable [Nonempty Y]

theorem peak :
    ∃ y, ∀ z, rate b q z ≤ rate b q y := by
  obtain ⟨y, _, h⟩ := Finset.exists_max_image Finset.univ (rate b q) Finset.univ_nonempty
  exact ⟨y, fun z => h z (Finset.mem_univ _)⟩

theorem protects_iff {r : ℝ} (ht : 0 ≤ t) : protects μ b q t r ↔
    ∀ y, r ≤ (1 - t) * saving μ b q - t * rate b q y := by
  constructor
  · intro h y
    obtain ⟨ξ, he⟩ := attack μ b q t y
    exact (h ξ).trans he.le
  · intro h ξ
    obtain ⟨y, hy⟩ := peak b q
    exact (h y).trans (lower μ b q t hy ht ξ)

theorem worst (ht : 0 ≤ t) :
    ∃ y, IsLeast {r | ∃ ξ, saving (contaminate μ t ξ) b q = r}
      ((1 - t) * saving μ b q - t * rate b q y) := by
  obtain ⟨y, hy⟩ := peak b q
  refine ⟨y, attack μ b q t y, ?_⟩
  rintro _ ⟨ξ, rfl⟩
  exact lower μ b q t hy ht ξ

/-- The cost of any nonempty deterministic change is paid once. -/
theorem hard_iff (a : Y → Bool) (ha : a ≠ b) {r : ℝ} (ht : 0 ≤ t) :
    protects μ b (FiniteKernel.deterministic a) t r ↔
      r ≤ (1 - t) * saving μ b (FiniteKernel.deterministic a) - t := by
  rw [protects_iff μ b _ t ht]
  constructor
  · intro h
    obtain ⟨y, hy⟩ := Function.ne_iff.mp ha
    have he : rate b (FiniteKernel.deterministic a) y = 1 := by
      cases hb : b y <;> cases hc : a y <;>
        simp [rate, FiniteKernel.deterministic, hb, hc] at hy ⊢
    simpa [he] using h y
  · intro h y
    linarith [mul_le_mul_of_nonneg_left (rate_mem b (FiniteKernel.deterministic a) y).2 ht]

def surplus := (1 - t) * upside μ b - t

omit [Nonempty Y] in
theorem break_even :
    0 ≤ surplus μ b t ↔ t ≤ upside μ b / (1 + upside μ b) := by
  have h := upside_nonneg μ b
  rw [le_div_iff₀ (by linarith : 0 < 1 + upside μ b)]
  unfold surplus
  constructor <;> intro <;> linarith

/-- The worst guaranteed saving cannot exceed peak switching times surplus. -/
theorem scaled_upper {r : ℝ} (ht : t ≤ 1) (h : protects μ b q t r) :
    ∃ y, (∀ z, rate b q z ≤ rate b q y) ∧ r ≤ rate b q y * surplus μ b t := by
  obtain ⟨y, hy⟩ := peak b q
  obtain ⟨ξ, he⟩ := attack μ b q t y
  refine ⟨y, hy, ?_⟩
  have hu := ceiling μ b q hy
  unfold surplus
  linarith [h ξ, mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht)]

theorem strict_hold (ht : t ≤ 1) (hs : surplus μ b t < 0)
    (h : protects μ b q t 0) (z : Y) : rate b q z = 0 := by
  obtain ⟨y, hy, hn⟩ := scaled_upper μ b q t ht h
  apply le_antisymm _ (rate_mem b q z).1
  by_contra! hz
  exact (mul_neg_of_pos_of_neg (hz.trans_le (hy z)) hs).not_ge hn

/-- On profitable rows, deviate with probability c. Keep the baseline elsewhere. -/
def temper (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) : FiniteKernel Y Bool where
  mass y a := (1 - c) * FiniteKernel.deterministic b y a +
    c * FiniteKernel.deterministic (revise μ b) y a
  nonneg y a := add_nonneg
    (mul_nonneg (sub_nonneg.mpr hc.2) ((FiniteKernel.deterministic b).nonneg y a))
    (mul_nonneg hc.1 ((FiniteKernel.deterministic (revise μ b)).nonneg y a))
  sum_one y := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      FiniteKernel.sum_one, FiniteKernel.sum_one]
    ring

variable (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1)

omit [Nonempty Y] in
theorem temper_rate (y : Y) :
    rate b (temper μ b c hc) y = if 0 < edge μ b y then c else 0 := by
  by_cases h : 0 < edge μ b y <;> simp [rate, temper, revise, FiniteKernel.deterministic, h]

omit [Nonempty Y] in
theorem temper_eq : saving μ b (temper μ b c hc) = c * upside μ b := by
  rw [saving_eq, upside, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [temper_rate]
  split
  · rename_i h
    rw [max_eq_left h.le]
  · rename_i h
    rw [max_eq_right (le_of_not_gt h), zero_mul, mul_zero]

/-- When some reversal pays, attenuation scales the worst saving by exactly c. -/
theorem temper_iff {r : ℝ} (ht : 0 ≤ t) (he : ∃ y, 0 < edge μ b y) :
    protects μ b (temper μ b c hc) t r ↔ r ≤ c * surplus μ b t := by
  rw [protects_iff μ b _ t ht, temper_eq]
  obtain ⟨z, hz⟩ := he
  unfold surplus
  constructor
  · intro h
    have hu := h z
    rw [temper_rate, ite_eq_left hz] at hu
    linarith
  · intro h y
    rw [temper_rate]
    split <;> linarith [mul_nonneg ht hc.1]

/-- A single deterministic rule maximizes the guarantee over randomized challengers. -/
theorem maximin (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {r | ∃ p : FiniteKernel Y Bool, protects μ b p t r}
      (max 0 (surplus μ b t)) := by
  constructor
  · by_cases h : 0 ≤ surplus μ b t
    · rw [max_eq_right h]
      refine ⟨FiniteKernel.deterministic (revise μ b), fun ξ => ?_⟩
      have hu := lower μ b (FiniteKernel.deterministic (revise μ b)) t
        (fun y => (rate_mem _ _ y).2) ht.1 ξ
      rwa [revise_eq, mul_one] at hu
    · rw [max_eq_left (le_of_not_ge h)]
      exact ⟨FiniteKernel.deterministic b, fun ξ => (keep _ _).ge⟩
  · rintro r ⟨p, hp⟩
    obtain ⟨y, _, hy⟩ := scaled_upper μ b p t ht.2 hp
    rcases rate_mem b p y with ⟨hl, hu⟩
    exact hy.trans ((mul_le_mul_of_nonneg_left (le_max_right _ _) hl).trans
      (mul_le_of_le_one_left (le_max_left _ _) hu))

end
end FEP.SafeReport
