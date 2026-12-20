import SafeReport

/-!
# Model error and contamination are different budgets

A source law is only known to lie in a total variation ball of radius ρ.
Afterwards an adversary replaces up to a fraction t of that uncertain law.
The decision and the baseline must be chosen before either change.
The optimal binary guarantee is exactly max 0 ((1-t)(G-2ρ)-t).
-/

namespace FEP.RadiusReport
open FEP FEP.SafeReport FEP.DriftReport
noncomputable section

variable {Y : Type*} [Fintype Y] (μ ν : Bool → Y → ℝ)
  (b : Y → Bool) (q : FiniteKernel Y Bool) (ρ t : ℝ)

structure Law : Prop where
  nonneg : ∀ x y, 0 ≤ μ x y
  total : ∑ x, ∑ y, μ x y = 1

def discrepancy := ∑ y, ∑ x, |ν x y - μ x y|

structure Close : Prop where
  legal : Law ν
  budget : discrepancy μ ν ≤ 2 * ρ

theorem actual (hl : Law μ) (hr : 0 ≤ ρ) : Close μ μ ρ :=
  ⟨hl, by simpa [discrepancy] using hr⟩

/-- Transport mass across the two labels without changing the report. -/
def shift (d : Y → ℝ) (x : Bool) (y : Y) :=
  μ x y + if x = b y then d y else -d y

omit [Fintype Y] in
theorem unchanged (d : Y → ℝ) (y : Y) :
    ∑ x, shift μ b d x y = ∑ x, μ x y := by
  cases h : b y <;> simp [shift, h] <;> ring

theorem shift_legal (hl : Law μ) (d : Y → ℝ)
    (h : ∀ y, 0 ≤ d y ∧ d y ≤ μ (!(b y)) y) :
    Law (shift μ b d) := by
  constructor
  · intro x y
    rcases h y with ⟨hlo, hhi⟩
    have hm := hl.nonneg x y
    cases x <;> cases hb : b y <;>
      simp [shift, hb] at hhi hm ⊢ <;> linarith
  · rw [Finset.sum_comm]
    simp_rw [unchanged]
    rw [Finset.sum_comm]
    exact hl.total

theorem shift_size (d : Y → ℝ) (h : ∀ y, 0 ≤ d y) :
    discrepancy μ (shift μ b d) = 2 * ∑ y, d y := by
  rw [discrepancy, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  cases he : b y <;> simp [shift, he, abs_of_nonneg (h y)] <;> ring

omit [Fintype Y] in
theorem shift_edge (d : Y → ℝ) (y : Y) :
    edge (shift μ b d) b y = edge μ b y - 2 * d y := by
  simp [edge, shift]
  ring

theorem saving_bound :
    saving μ b q - discrepancy μ ν ≤ saving ν b q := by
  rw [saving_eq, saving_eq, discrepancy, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro y _
  have he : edge μ b y - edge ν b y ≤ ∑ x, |ν x y - μ x y| := by
    have hl (x) := (abs_le.mp (le_refl |ν x y - μ x y|))
    cases hb : b y <;> simp [edge, hb] <;> linarith [(hl true).1, (hl true).2,
      (hl false).1, (hl false).2]
  have hn : 0 ≤ ∑ x, |ν x y - μ x y| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rcases rate_mem b q y with ⟨h0, h1⟩
  linarith [mul_le_mul_of_nonneg_left he h0, mul_le_of_le_one_left hn h1]

theorem interpolate {a b r : ℝ} (h : a ≤ r) (g : r ≤ b) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1, a + u * (b - a) = r := by
  rcases (h.trans g).eq_or_lt with he | he
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith⟩
  · have hba := sub_pos.mpr he
    refine ⟨(r - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr h) hba.le,
      (div_le_one hba).mpr (by linarith)⟩, ?_⟩
    rw [div_mul_cancel₀ _ hba.ne']
    ring

/-- A least favorable source can preserve every report frequency. -/
theorem minimum_source (hl : Law μ) (hr : 0 ≤ ρ) :
    ∃ v, Close μ v ρ ∧ (∀ y, ∑ x, v x y = ∑ x, μ x y) ∧
      upside v b = max 0 (upside μ b - 2 * ρ) := by
  have hn := upside_nonneg μ b
  obtain ⟨u, hu, he⟩ := interpolate
    (le_min (show 0 ≤ 2 * ρ by linarith) hn) (min_le_right _ _)
  rw [zero_add, sub_zero] at he
  let d (y : Y) := u * max (edge μ b y) 0 / 2
  have hd (y : Y) : 0 ≤ d y ∧ d y ≤ μ (!(b y)) y := by
    have hp := le_max_right (edge μ b y) 0
    have hm : max (edge μ b y) 0 ≤ μ (!(b y)) y :=
      max_le (sub_le_self _ (hl.nonneg _ _)) (hl.nonneg _ _)
    unfold d
    constructor
    · exact div_nonneg (mul_nonneg hu.1 hp) (by norm_num)
    · linarith [mul_le_of_le_one_left hp hu.2]
  have hs : 2 * (∑ y, d y) = min (2 * ρ) (upside μ b) := by
    rw [← he, upside, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    unfold d
    ring
  refine ⟨shift μ b d, ⟨shift_legal μ b hl d hd, ?_⟩, unchanged μ b d, ?_⟩
  · rw [shift_size _ _ _ (fun y => (hd y).1), hs]
    exact min_le_left _ _
  · have hu' : upside (shift μ b d) b = (1 - u) * upside μ b := by
      rw [upside, upside, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [shift_edge]
      unfold d
      by_cases h : 0 ≤ edge μ b y
      · rw [max_eq_left h]
        have hpos := mul_nonneg (sub_nonneg.mpr hu.2) h
        rw [max_eq_left (by linarith : 0 ≤ edge μ b y - 2 * (u * edge μ b y / 2))]
        ring
      · rw [max_eq_right (le_of_not_ge h)]
        simp [max_eq_right (le_of_not_ge h)]
    rw [hu', sub_mul, one_mul, he]
    rcases le_total (2 * ρ) (upside μ b) with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonneg.mpr h)]
    · rw [min_eq_right h, max_eq_left (sub_nonpos.mpr h), sub_self]

theorem optimal_source (hl : Law μ) (hr : 0 ≤ ρ) :
    IsLeast {u | ∃ v, Close μ v ρ ∧ upside v b = u}
      (max 0 (upside μ b - 2 * ρ)) := by
  obtain ⟨v, hv, _, he⟩ := minimum_source μ b ρ hl hr
  refine ⟨⟨v, hv, he⟩, ?_⟩
  rintro _ ⟨ν, hν, rfl⟩
  let a := FiniteKernel.deterministic (revise μ b)
  have h := saving_bound μ ν b a
  have hu := ceiling ν b a (fun y => (rate_mem _ _ y).2)
  rw [one_mul] at hu
  have hr' : saving μ b a = upside μ b := revise_eq _ _
  exact max_le (upside_nonneg _ _) (by linarith [hν.budget])

def uniform (r : ℝ) :=
  ∀ v, Close μ v ρ → ∀ s ∈ Set.Icc (0 : ℝ) t, protects v b q s r

/-- Optimal uniform improvement over all randomized challengers. -/
theorem robust [Nonempty Y] (hl : Law μ) (hr : 0 ≤ ρ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {r | ∃ a, uniform μ b a ρ t r}
      (max 0 ((1 - t) * (upside μ b - 2 * ρ) - t)) := by
  constructor
  · by_cases h : upside μ b ≤ 2 * ρ
    · rw [max_eq_left (sub_nonpos.mpr (le_trans
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) (sub_nonpos.mpr h)) ht.1))]
      exact ⟨FiniteKernel.deterministic b, fun _ _ _ _ _ => (keep _ _).ge⟩
    rcases le_total ((1 - t) * (upside μ b - 2 * ρ) - t) 0 with hz | hz
    · rw [max_eq_left hz]
      exact ⟨FiniteKernel.deterministic b, fun _ _ _ _ _ => (keep _ _).ge⟩
    rw [max_eq_right hz]
    let a := FiniteKernel.deterministic (revise μ b)
    refine ⟨a, fun v hv s hs ξ => ?_⟩
    have hu := SafeReport.lower v b a s (fun y => (rate_mem _ _ y).2) hs.1 ξ
    have hn : upside μ b - 2 * ρ ≤ saving v b a := by
      have hs' := saving_bound μ v b a
      have hr' : saving μ b a = upside μ b := revise_eq _ _
      linarith [hv.budget]
    have hm := mul_le_mul (sub_le_sub_left hs.2 1) hn
      (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr (hs.2.trans ht.2))
    linarith [hs.2]
  · rintro r ⟨a, ha⟩
    obtain ⟨v, hv, _, he⟩ := minimum_source μ b ρ hl hr
    have hg := (maximin v b t ht).2 (show ∃ q, protects v b q t r from
      ⟨a, ha v hv t ⟨ht.1, le_rfl⟩⟩)
    rw [surplus, he] at hg
    rcases le_total (upside μ b) (2 * ρ) with h | h
    · rw [max_eq_left (sub_nonpos.mpr h), mul_zero, zero_sub,
        max_eq_left (neg_nonpos.mpr ht.1)] at hg
      exact hg.trans (le_max_left _ _)
    · rwa [max_eq_right (sub_nonneg.mpr h)] at hg

/-- Invert the joint guarantee. A strictly positive uniform improvement
requires more than twice the possible source error, even at t = 0. -/
theorem strictly_better [Nonempty Y] (hl : Law μ) (hr : 0 ≤ ρ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (∃ r, 0 < r ∧ ∃ a, uniform μ b a ρ t r) ↔
    2 * ρ < upside μ b ∧ t < (upside μ b - 2 * ρ) / (1 + upside μ b - 2 * ρ) := by
  let g := upside μ b - 2 * ρ
  have hg := robust μ b ρ t hl hr ht
  constructor
  · rintro ⟨r, h, he⟩
    have hp : 0 < (1 - t) * g - t := by
      by_contra! hneg
      have hs : r ≤ max 0 ((1 - t) * g - t) := hg.2 he
      rw [max_eq_left hneg] at hs
      exact h.not_ge hs
    have hpos : 2 * ρ < upside μ b := by
      by_contra! hle
      have hu := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) (sub_nonpos.mpr hle)
      unfold g at hp
      linarith [ht.1]
    refine ⟨hpos, ?_⟩
    rw [lt_div_iff₀ (by linarith : 0 < 1 + upside μ b - 2 * ρ)]
    unfold g at hp
    linarith
  · rintro ⟨hu, hs⟩
    rw [lt_div_iff₀ (by linarith : 0 < 1 + upside μ b - 2 * ρ)] at hs
    exact ⟨_, lt_max_of_lt_right (by linarith), hg.1⟩

/-! ## Exact membership in the composed neighborhood -/

/-- Mass that must leave cells before the replacement step can reach ν. -/
def deficit := ∑ x, ∑ y, max ((1 - t) * μ x y - ν x y) 0

def possible :=
  ∃ v, Close μ v ρ ∧ ∃ s ∈ Set.Icc (0 : ℝ) t,
    ∃ ξ : FiniteLaw (Bool × Y), contaminate v s ξ = ν

theorem twice_deficit (hμ : Law μ) (hν : Law ν) :
    2 * deficit μ ν 0 = discrepancy μ ν := by
  have hh (u v : ℝ) : 2 * max (u - v) 0 = |v - u| + (u - v) := by
    rcases le_total u v with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h), abs_of_nonpos (sub_nonpos.mpr h)]
      ring
  rw [discrepancy, Finset.sum_comm]
  simp only [deficit, sub_zero, one_mul, Finset.mul_sum, hh, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, hμ.total, hν.total, sub_self, add_zero]

theorem required (hμ : Law μ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hp : possible μ ν ρ t) : deficit μ ν t ≤ (1 - t) * ρ := by
  obtain ⟨v, hv, s, hs, ξ, rfl⟩ := hp
  have hb := twice_deficit μ v hμ hv.legal
  have hk := sub_nonneg.mpr ht.2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (show deficit μ v 0 ≤ ρ by linarith [hv.budget]) hk)
  simp only [deficit, sub_zero, one_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  apply max_le
  · unfold contaminate
    linarith [mul_le_mul_of_nonneg_left (le_max_left (μ x y - v x y) 0) hk,
      mul_le_mul_of_nonneg_right hs.2 (hv.legal.nonneg x y), mul_nonneg hs.1 (ξ.nonneg (x, y))]
  · exact mul_nonneg hk (le_max_right _ _)

/-- Trim the excess in each cell, then fill a common fraction of all gaps. -/
theorem project (hμ : Law μ) (hν : Law ν) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hr : 0 ≤ ρ) (h : deficit μ ν t ≤ (1 - t) * ρ) :
    ∃ v, Close μ v ρ ∧ ∀ x y, (1 - t) * v x y ≤ ν x y := by
  rcases ht.2.eq_or_lt with he | he
  · exact ⟨μ, actual μ ρ hμ hr, fun x y => by simpa [he] using hν.nonneg x y⟩
  let k := 1 - t
  have hk : 0 < k := sub_pos.mpr he
  let d (x : Bool) (y : Y) := max (k * μ x y - ν x y) 0
  let e (x : Bool) (y : Y) := max (ν x y - k * μ x y) 0
  have eq (x y) : e x y = ν x y - k * μ x y + d x y := by
    unfold d e
    rcases le_total (k * μ x y) (ν x y) with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), add_zero]
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
  have gap : deficit μ ν t ≤ ∑ x, ∑ y, e x y := by
    simp only [eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hν.total, hμ.total]
    change deficit μ ν t ≤ 1 - (1 - t) * 1 + deficit μ ν t
    linarith [ht.1]
  obtain ⟨u, hu, heq⟩ := interpolate
    (show 0 ≤ deficit μ ν t from Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => le_max_right _ _) gap
  rw [zero_add, sub_zero] at heq
  let v (x : Bool) (y : Y) := (k * μ x y - d x y + u * e x y) / k
  have scaled (x y) : k * v x y = k * μ x y - d x y + u * e x y :=
    mul_div_cancel₀ _ hk.ne'
  have legal : Law v := by
    constructor
    · intro x y
      have hd : d x y ≤ k * μ x y :=
        max_le (sub_le_self _ (hν.nonneg x y)) (mul_nonneg hk.le (hμ.nonneg x y))
      exact div_nonneg (add_nonneg (sub_nonneg.mpr hd)
        (mul_nonneg hu.1 (le_max_right _ _))) hk.le
    · apply mul_left_cancel₀ hk.ne'
      rw [Finset.mul_sum]
      simp only [Finset.mul_sum, scaled, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp only [← Finset.mul_sum, hμ.total, heq]
      change k * 1 - deficit μ ν t + deficit μ ν t = k * 1
      ring
  refine ⟨v, ⟨legal, ?_⟩, ?_⟩
  · have hb : k * deficit μ v 0 ≤ deficit μ ν t := by
      simp only [deficit, sub_zero, one_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      change k * max (μ x y - v x y) 0 ≤ d x y
      rw [mul_max_of_nonneg _ _ hk.le, mul_zero, mul_sub, scaled]
      exact max_le (by linarith [mul_nonneg hu.1 (show 0 ≤ e x y from le_max_right _ _)])
        (le_max_right _ _)
    rw [← twice_deficit μ v hμ legal]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_iff_right₀ hk).mp (hb.trans h)) (by norm_num)
  · intro x y
    change k * v x y ≤ ν x y
    rw [scaled]
    linarith [eq x y, mul_le_of_le_one_left (show 0 ≤ e x y from le_max_right _ _) hu.2]

/-- The full replacement fraction can realize any admissible target. -/
theorem realize (hμ : Law μ) (hν : Law ν) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hr : 0 ≤ ρ) (h : deficit μ ν t ≤ (1 - t) * ρ) :
    ∃ v, Close μ v ρ ∧ ∃ ξ : FiniteLaw (Bool × Y), contaminate v t ξ = ν := by
  rcases ht.1.eq_or_lt with he | he
  · subst t
    rw [sub_zero, one_mul] at h
    have hv : Close μ ν ρ := ⟨hν, by linarith [twice_deficit μ ν hμ hν]⟩
    refine ⟨ν, hv, ⟨fun z => ν z.1 z.2, fun z => hν.nonneg _ _, ?_⟩, ?_⟩
    · rw [Fintype.sum_prod_type]
      exact hν.total
    · ext x y
      simp [contaminate]
  obtain ⟨v, hv, hle⟩ := project μ ν ρ t hμ hν ht hr h
  let f (z : Bool × Y) := (ν z.1 z.2 - (1 - t) * v z.1 z.2) / t
  have total : ∑ z, f z = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [f, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hν.total,
      hv.legal.total, mul_one, sub_sub_cancel, div_self he.ne']
  refine ⟨v, hv, ⟨f, fun z => div_nonneg (sub_nonneg.mpr (hle _ _)) he.le, total⟩, ?_⟩
  ext x y
  change (1 - t) * v x y + t * ((ν x y - (1 - t) * v x y) / t) = ν x y
  rw [mul_div_cancel₀ _ he.ne', add_sub_cancel]

/-- Testing a proposed deployment law only requires its one-sided deficits. -/
theorem possible_iff (hμ : Law μ) (hν : Law ν) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hr : 0 ≤ ρ) :
    possible μ ν ρ t ↔ deficit μ ν t ≤ (1 - t) * ρ := by
  refine ⟨required μ ν ρ t hμ ht, fun h => ?_⟩
  obtain ⟨v, hv, hx⟩ := realize μ ν ρ t hμ hν ht hr h
  exact ⟨v, hv, t, ⟨ht.1, le_rfl⟩, hx⟩

theorem least_radius (hμ : Law μ) (hν : Law ν) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    IsLeast {r | 0 ≤ r ∧ possible μ ν r t} (deficit μ ν t / (1 - t)) := by
  have hk := sub_pos.mpr ht.2
  have hp : 0 ≤ deficit μ ν t / (1 - t) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      le_max_right _ _) hk.le
  refine ⟨⟨hp, (possible_iff _ _ _ _ hμ hν ⟨ht.1, ht.2.le⟩ hp).mpr
    (mul_div_cancel₀ _ hk.ne').ge⟩, ?_⟩
  rintro r ⟨_, hr⟩
  rw [div_le_iff₀ hk, mul_comm]
  exact required μ ν r t hμ ⟨ht.1, ht.2.le⟩ hr

/-- A necessary TV test. The converse can fail even with two labels. -/
theorem outer (hμ : Law μ) (hν : Law ν) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hp : possible μ ν ρ t) : discrepancy μ ν ≤ 2 * (t + (1 - t) * ρ) := by
  have h : deficit μ ν 0 ≤ (∑ x, ∑ y, t * μ x y) + deficit μ ν t := by
    unfold deficit
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro y _
    exact max_le (by linarith [le_max_left ((1 - t) * μ x y - ν x y) 0])
      (add_nonneg (mul_nonneg ht.1 (hμ.nonneg x y)) (le_max_right _ _))
  simp only [← Finset.mul_sum, hμ.total, mul_one] at h
  linarith [twice_deficit μ ν hμ hν, required μ ν ρ t hμ ht hp]

end
end FEP.RadiusReport
