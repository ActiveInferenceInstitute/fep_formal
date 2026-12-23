import SafeReport

/-!
# Safe improvement with asymmetric binary mismatch costs

The state and action are binary. A false positive costs `c01` and a false
negative costs `c10`. For a fixed baseline and challenger the exact worst
nominal saving under common contamination is a linear nominal saving minus a
weighted peak departure, where the weight is the cost of the baseline's own
class. Maximizing over challengers reduces to a one-dimensional concave
piecewise-linear problem whose breakpoints are the two costs.
-/

namespace FEP.SafeAsymmetricReport
open FEP FEP.DriftReport FEP.SafeReport
noncomputable section

variable {Y : Type*} [Fintype Y]

/-- Mismatch loss: `c01 = L(false, true)` and `c10 = L(true, false)`. -/
def aloss (c01 c10 : ℝ) (x a : Bool) : ℝ :=
  if x = a then 0 else if x = false then c01 else c10

/-- Signed nominal saving per unit departure from the baseline at a report. -/
def aedge (c01 c10 : ℝ) (μ : Bool → Y → ℝ) (b : Y → Bool) (y : Y) : ℝ :=
  ∑ x, μ x y * (aloss c01 c10 x (b y) - aloss c01 c10 x (! b y))

/-- The cost paid when the replacement points at the baseline's own state. -/
def acost (c01 c10 : ℝ) (b : Y → Bool) (y : Y) : ℝ :=
  if b y then c10 else c01

/-- Weighted departure rate of a challenger at one report. -/
def arate (c01 c10 : ℝ) (b : Y → Bool) (q : FiniteKernel Y Bool) (y : Y) : ℝ :=
  acost c01 c10 b y * rate b q y

/-- Signed nominal saving in the asymmetric loss. -/
def asaving (c01 c10 : ℝ) (μ : Bool → Y → ℝ) (b : Y → Bool)
    (q : FiniteKernel Y Bool) : ℝ :=
  gain (FiniteKernel.deterministic b) q (aloss c01 c10) μ

omit [Fintype Y] in
theorem aedge_eq (c01 c10 : ℝ) (μ : Bool → Y → ℝ) (b : Y → Bool) (y : Y) :
    aedge c01 c10 μ b y =
      if b y then c01 * μ false y - c10 * μ true y
      else c10 * μ true y - c01 * μ false y := by
  cases h : b y <;> simp [aedge, aloss, h] <;> ring

theorem contrast_aloss (c01 c10 : ℝ) (b : Y → Bool) (q : FiniteKernel Y Bool)
    (x : Bool) (y : Y) :
    contrast (FiniteKernel.deterministic b) q (aloss c01 c10 x) y =
      rate b q y * (aloss c01 c10 x (b y) - aloss c01 c10 x (! b y)) := by
  have h := q.sum_one y
  simp only [Fintype.sum_bool] at h
  have hf : q y false = 1 - q y true := by linarith
  cases x <;> cases hb : b y <;>
    simp [contrast, FiniteKernel.deterministic, rate, aloss, hb, hf]
  ring

theorem asaving_eq (c01 c10 : ℝ) (μ : Bool → Y → ℝ) (b : Y → Bool)
    (q : FiniteKernel Y Bool) :
    asaving c01 c10 μ b q = ∑ y, rate b q y * aedge c01 c10 μ b y := by
  rw [asaving, gain, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp_rw [contrast_aloss]
  rw [aedge, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

omit [Fintype Y] in
theorem acost_pos (c01 c10 : ℝ) (h01 : 0 < c01) (h10 : 0 < c10)
    (b : Y → Bool) (y : Y) : 0 < acost c01 c10 b y := by
  unfold acost
  split <;> assumption

theorem arate_mem (h01 : 0 < c01) (h10 : 0 < c10) (b : Y → Bool)
    (q : FiniteKernel Y Bool) (y : Y) :
    arate c01 c10 b q y ∈ Set.Icc (0 : ℝ) (acost c01 c10 b y) := by
  have hr := rate_mem b q y
  have hc := (acost_pos c01 c10 h01 h10 b y).le
  exact ⟨mul_nonneg hc hr.1, by
    unfold arate
    calc acost c01 c10 b y * rate b q y ≤ acost c01 c10 b y * 1 :=
          mul_le_mul_of_nonneg_left hr.2 hc
      _ = acost c01 c10 b y := mul_one _⟩

variable (μ : Bool → Y → ℝ) (b : Y → Bool) (q : FiniteKernel Y Bool) (t : ℝ)

/-- Safety includes equality. The test is simultaneous over all reports. -/
def aprotects (c01 c10 : ℝ) (t r : ℝ) :=
  ∀ ξ : FiniteLaw (Bool × Y), r ≤ asaving c01 c10 (contaminate μ t ξ) b q

theorem contrast_ge (c01 c10 : ℝ) (h01 : 0 < c01) (h10 : 0 < c10)
    (x : Bool) (y : Y) :
    -arate c01 c10 b q y ≤
      contrast (FiniteKernel.deterministic b) q (aloss c01 c10 x) y := by
  rw [contrast_aloss]
  have hr := rate_mem b q y
  cases hb : b y <;> cases x <;>
    simp [arate, acost, aloss, hb]
  · nlinarith [hr.1, h01, h10]
  · nlinarith [hr.1, h01, h10]
  · nlinarith [hr.1, h01, h10]
  · nlinarith [hr.1, h01, h10]

theorem lower (c01 c10 : ℝ) (h01 : 0 < c01) (h10 : 0 < c10)
    {c : ℝ} (hq : ∀ y, arate c01 c10 b q y ≤ c) (ht : 0 ≤ t)
    (ξ : FiniteLaw (Bool × Y)) :
    (1 - t) * asaving c01 c10 μ b q - t * c ≤
      asaving c01 c10 (contaminate μ t ξ) b q := by
  have h (z : Bool × Y) :
      -c ≤ contrast (FiniteKernel.deterministic b) q (aloss c01 c10 z.1) z.2 := by
    have hc := contrast_ge (b := b) (q := q) c01 c10 h01 h10 z.1 z.2
    have hz := hq z.2
    linarith
  have he := Finset.sum_le_sum (s := Finset.univ) fun z _ =>
    mul_le_mul_of_nonneg_left (h z) (ξ.nonneg z)
  rw [← Finset.sum_mul, ξ.sum_one, one_mul] at he
  unfold asaving
  rw [affine]
  linarith [mul_le_mul_of_nonneg_left he ht]

theorem attack (c01 c10 : ℝ) (y : Y) :
    ∃ ξ : FiniteLaw (Bool × Y),
      asaving c01 c10 (contaminate μ t ξ) b q =
        (1 - t) * asaving c01 c10 μ b q - t * arate c01 c10 b q y := by
  classical
  refine ⟨FiniteLaw.pointMass (b y, y), ?_⟩
  unfold asaving
  rw [affine]
  simp only [FiniteLaw.pointMass, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, contrast_aloss]
  simp [arate, rate, acost, aloss, sub_eq_add_neg]
  cases hb : b y <;> simp [mul_comm]

variable [Nonempty Y]

theorem peak_arate (c01 c10 : ℝ) :
    ∃ y, ∀ z, arate c01 c10 b q z ≤ arate c01 c10 b q y := by
  obtain ⟨y, _, h⟩ :=
    Finset.exists_max_image Finset.univ (arate c01 c10 b q) Finset.univ_nonempty
  exact ⟨y, fun z => h z (Finset.mem_univ _)⟩

theorem aprotects_iff (c01 c10 : ℝ) (h01 : 0 < c01) (h10 : 0 < c10)
    {r : ℝ} (ht : 0 ≤ t) :
    aprotects (μ := μ) (b := b) (q := q) (c01 := c01) (c10 := c10) (t := t) r ↔
      ∀ y, r ≤ (1 - t) * asaving c01 c10 μ b q - t * arate c01 c10 b q y := by
  constructor
  · intro h y
    obtain ⟨ξ, he⟩ := attack (μ := μ) (b := b) (q := q) (t := t) c01 c10 y
    exact (h ξ).trans he.le
  · intro h ξ
    obtain ⟨y, hy⟩ := peak_arate (b := b) (q := q) c01 c10
    exact (h y).trans
      (lower (μ := μ) (b := b) (q := q) (t := t) c01 c10 h01 h10 hy ht ξ)

theorem worst (c01 c10 : ℝ) (h01 : 0 < c01) (h10 : 0 < c10) (ht : 0 ≤ t) :
    ∃ y, IsLeast {r | ∃ ξ : FiniteLaw (Bool × Y),
      asaving c01 c10 (contaminate μ t ξ) b q = r}
      ((1 - t) * asaving c01 c10 μ b q - t * arate c01 c10 b q y) := by
  obtain ⟨y, hy⟩ := peak_arate (b := b) (q := q) c01 c10
  refine ⟨y, attack (μ := μ) (b := b) (q := q) (t := t) c01 c10 y, ?_⟩
  rintro _ ⟨ξ, rfl⟩
  exact lower (μ := μ) (b := b) (q := q) (t := t) c01 c10 h01 h10 hy ht ξ

end

/-- One-dimensional concave envelope between two cost breakpoints. -/
private theorem scalar_bound (a b pa pb t m : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) (ht : 0 ≤ t) (hm : 0 ≤ m) :
    (1 - t) * (pa * min 1 (m / a) + pb * min 1 (m / b)) - t * m ≤
      max 0 (max ((1 - t) * (pa + (a / b) * pb) - t * a)
        ((1 - t) * (pb + pa) - t * b)) := by
  set ca := (1 - t) * (pa + (a / b) * pb) - t * a
  set cb := (1 - t) * (pb + pa) - t * b
  set M := max 0 (max ca cb)
  have hca : ca ≤ M := (le_max_left ca cb).trans (le_max_right 0 (max ca cb))
  have hcb : cb ≤ M := (le_max_right ca cb).trans (le_max_right 0 (max ca cb))
  have hM : 0 ≤ M := le_max_left 0 (max ca cb)
  by_cases h1 : m ≤ a
  · have hma : min 1 (m / a) = m / a :=
      min_eq_right ((div_le_one ha).mpr h1)
    have hmb : min 1 (m / b) = m / b :=
      min_eq_right ((div_le_one hb).mpr (h1.trans hab))
    rw [hma, hmb]
    have hid : (1 - t) * (pa * (m / a) + pb * (m / b)) - t * m =
        (m / a) * ca := by
      unfold ca
      field_simp [ha.ne', hb.ne']
    have hx0 : 0 ≤ m / a := div_nonneg hm ha.le
    have hx1 : m / a ≤ 1 := (div_le_one ha).mpr h1
    rw [hid]
    calc
      (m / a) * ca ≤ (m / a) * M := mul_le_mul_of_nonneg_left hca hx0
      _ ≤ 1 * M := mul_le_mul_of_nonneg_right hx1 hM
      _ = M := one_mul M
  · have h1' : a < m := lt_of_not_ge h1
    by_cases h2 : m ≤ b
    · have hma : min 1 (m / a) = 1 :=
        min_eq_left ((one_le_div ha).mpr h1'.le)
      have hmb : min 1 (m / b) = m / b :=
        min_eq_right ((div_le_one hb).mpr h2)
      rw [hma, hmb]
      have hba : 0 < b - a := by linarith
      have hid : (1 - t) * (pa * 1 + pb * (m / b)) - t * m =
          ((b - m) / (b - a)) * ca + ((m - a) / (b - a)) * cb := by
        unfold ca cb
        field_simp [ha.ne', hb.ne', hba.ne']
        ring
      have hx : 0 ≤ (b - m) / (b - a) := div_nonneg (by linarith) hba.le
      have hy : 0 ≤ (m - a) / (b - a) := div_nonneg (by linarith) hba.le
      have hxy : (b - m) / (b - a) + (m - a) / (b - a) = 1 := by
        field_simp [hba.ne']
        ring
      rw [hid]
      have hxle := mul_le_mul_of_nonneg_left (le_max_left ca cb) hx
      have hyle := mul_le_mul_of_nonneg_left (le_max_right ca cb) hy
      have hcomb : ((b - m) / (b - a)) * max ca cb +
          ((m - a) / (b - a)) * max ca cb = max ca cb := by
        rw [← add_mul, hxy, one_mul]
      linarith [hxle, hyle, hcomb, le_max_right 0 (max ca cb)]
    · have h2' : b < m := lt_of_not_ge h2
      have hma : min 1 (m / a) = 1 :=
        min_eq_left ((one_le_div ha).mpr (by linarith))
      have hmb : min 1 (m / b) = 1 :=
        min_eq_left ((one_le_div hb).mpr h2'.le)
      rw [hma, hmb]
      have htm : t * b ≤ t * m := mul_le_mul_of_nonneg_left h2'.le ht
      have hle : (1 - t) * (pa * 1 + pb * 1) - t * m ≤ cb := by
        unfold cb
        linarith
      exact hle.trans hcb

noncomputable section

variable {Y : Type*} [Fintype Y]
variable (μ : Bool → Y → ℝ) (b : Y → Bool) (t : ℝ)

/-- Sum of positive nominal edges whose baseline action is `a`. -/
def profit (c01 c10 : ℝ) (a : Bool) : ℝ :=
  ∑ y, if b y = a then max (aedge c01 c10 μ b y) 0 else 0

/-- Value guaranteed at the `c01` cost breakpoint. -/
def cand0 (c01 c10 : ℝ) : ℝ :=
  (1 - t) * (profit (μ := μ) (b := b) c01 c10 false +
    min 1 (c01 / c10) * profit (μ := μ) (b := b) c01 c10 true) - t * c01

/-- Value guaranteed at the `c10` cost breakpoint. -/
def cand1 (c01 c10 : ℝ) : ℝ :=
  (1 - t) * (profit (μ := μ) (b := b) c01 c10 true +
    min 1 (c10 / c01) * profit (μ := μ) (b := b) c01 c10 false) - t * c10

/-- Closed-form maximin value over all randomized challengers. -/
def avalue (c01 c10 : ℝ) : ℝ := max 0 (max (cand0 μ b t c01 c10) (cand1 μ b t c01 c10))

theorem profit_add (c01 c10 : ℝ) :
    profit (μ := μ) (b := b) c01 c10 false + profit (μ := μ) (b := b) c01 c10 true =
      ∑ y, max (aedge c01 c10 μ b y) 0 := by
  unfold profit
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  cases b y <;> simp

variable (q : FiniteKernel Y Bool)

theorem nominal_le (c01 c10 : ℝ) (h01 : 0 < c01) (h10 : 0 < c10)
    {m : ℝ} (hm0 : 0 ≤ m) (hm : ∀ y, arate c01 c10 b q y ≤ m) :
    asaving c01 c10 μ b q ≤
      profit (μ := μ) (b := b) c01 c10 false * min 1 (m / c01) +
        profit (μ := μ) (b := b) c01 c10 true * min 1 (m / c10) := by
  have step (y : Y) :
      rate b q y * aedge c01 c10 μ b y ≤
        (if b y = false then max (aedge c01 c10 μ b y) 0 * min 1 (m / c01)
         else max (aedge c01 c10 μ b y) 0 * min 1 (m / c10)) := by
    have hr := rate_mem b q y
    have hcost := hm y
    cases hb : b y
    · have hrm : rate b q y ≤ min 1 (m / c01) := by
        apply le_min hr.2
        exact (le_div_iff₀ h01).mpr (by
          simpa [arate, acost, hb, mul_comm] using hcost)
      have hmin : 0 ≤ min 1 (m / c01) :=
        le_min zero_le_one (div_nonneg hm0 h01.le)
      simp
      rcases le_total 0 (aedge c01 c10 μ b y) with hg | hg
      · calc
          rate b q y * aedge c01 c10 μ b y ≤
              min 1 (m / c01) * aedge c01 c10 μ b y :=
            mul_le_mul_of_nonneg_right hrm hg
          _ = max (aedge c01 c10 μ b y) 0 * min 1 (m / c01) := by
            rw [max_eq_left hg]
            ring
      · rw [max_eq_right hg]
        have hnonpos : rate b q y * aedge c01 c10 μ b y ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hr.1 hg
        simpa using hnonpos
    · have hrm : rate b q y ≤ min 1 (m / c10) := by
        apply le_min hr.2
        exact (le_div_iff₀ h10).mpr (by
          simpa [arate, acost, hb, mul_comm] using hcost)
      have hmin : 0 ≤ min 1 (m / c10) :=
        le_min zero_le_one (div_nonneg hm0 h10.le)
      simp
      rcases le_total 0 (aedge c01 c10 μ b y) with hg | hg
      · calc
          rate b q y * aedge c01 c10 μ b y ≤
              min 1 (m / c10) * aedge c01 c10 μ b y :=
            mul_le_mul_of_nonneg_right hrm hg
          _ = max (aedge c01 c10 μ b y) 0 * min 1 (m / c10) := by
            rw [max_eq_left hg]
            ring
      · rw [max_eq_right hg]
        have hnonpos : rate b q y * aedge c01 c10 μ b y ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hr.1 hg
        simpa using hnonpos
  rw [asaving_eq]
  calc
    ∑ y, rate b q y * aedge c01 c10 μ b y ≤
        ∑ y, (if b y = false then max (aedge c01 c10 μ b y) 0 * min 1 (m / c01)
          else max (aedge c01 c10 μ b y) 0 * min 1 (m / c10)) :=
      Finset.sum_le_sum fun y _ => step y
    _ = (∑ y, (if b y = false then max (aedge c01 c10 μ b y) 0 else 0)) *
          min 1 (m / c01) +
        (∑ y, (if b y = true then max (aedge c01 c10 μ b y) 0 else 0)) *
          min 1 (m / c10) := by
      have hdecomp : (∑ y,
          if b y = false then max (aedge c01 c10 μ b y) 0 * min 1 (m / c01)
          else max (aedge c01 c10 μ b y) 0 * min 1 (m / c10)) =
          ∑ y, ((if b y = false then max (aedge c01 c10 μ b y) 0 else 0) *
              min 1 (m / c01) +
            (if b y = true then max (aedge c01 c10 μ b y) 0 else 0) *
              min 1 (m / c10)) := by
        apply Finset.sum_congr rfl
        intro y _
        cases b y <;> simp
      rw [hdecomp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    _ = profit (μ := μ) (b := b) c01 c10 false * min 1 (m / c01) +
        profit (μ := μ) (b := b) c01 c10 true * min 1 (m / c10) := by
      rfl

theorem scalar_le (c01 c10 : ℝ) (h01 : 0 < c01) (h10 : 0 < c10)
    (ht : 0 ≤ t) {m : ℝ} (hm0 : 0 ≤ m) :
    (1 - t) * (profit (μ := μ) (b := b) c01 c10 false * min 1 (m / c01) +
        profit (μ := μ) (b := b) c01 c10 true * min 1 (m / c10)) -
        t * m ≤ avalue μ b t c01 c10 := by
  obtain hab | hba := le_total c01 c10
  · have hm : min 1 (c10 / c01) = 1 := min_eq_left ((one_le_div h01).mpr hab)
    have hm' : min 1 (c01 / c10) = c01 / c10 :=
      min_eq_right ((div_le_one h10).mpr hab)
    have h := scalar_bound c01 c10
      (profit (μ := μ) (b := b) c01 c10 false)
      (profit (μ := μ) (b := b) c01 c10 true) t m h01 h10 hab ht hm0
    simpa [avalue, cand0, cand1, hm, hm'] using h
  · have hm : min 1 (c01 / c10) = 1 := min_eq_left ((one_le_div h10).mpr hba)
    have hm' : min 1 (c10 / c01) = c10 / c01 :=
      min_eq_right ((div_le_one h01).mpr hba)
    have h := scalar_bound c10 c01
      (profit (μ := μ) (b := b) c01 c10 true)
      (profit (μ := μ) (b := b) c01 c10 false) t m h10 h01 hba ht hm0
    simpa [avalue, cand0, cand1, hm, hm', max_comm, add_comm] using h

private theorem mul_min_div_le {c m : ℝ} (hc : 0 < c) :
    c * min 1 (m / c) ≤ m := by
  by_cases h : m / c ≤ 1
  · rw [min_eq_right h]
    field_simp [hc.ne']
    linarith
  · rw [min_eq_left (le_of_not_ge h)]
    have h1 : 1 ≤ m / c := le_of_not_ge h
    have := (le_div_iff₀ hc).mp h1
    linarith

/-- Binary kernel with departure probability `s y` from the baseline. -/
def probKernel (b : Y → Bool) (s : Y → ℝ) (hs : ∀ y, s y ∈ Set.Icc (0 : ℝ) 1) :
    FiniteKernel Y Bool where
  mass y a := if a = b y then 1 - s y else s y
  nonneg y a := by
    have h := hs y
    split <;> linarith [h.1, h.2]
  sum_one y := by
    rw [Fintype.sum_bool]
    cases b y <;> simp

theorem rate_probKernel (b : Y → Bool) (s : Y → ℝ)
    (hs : ∀ y, s y ∈ Set.Icc (0 : ℝ) 1) (y : Y) :
    rate b (probKernel b s hs) y = s y := by
  unfold rate probKernel
  simp

/-- Departure used at a target weighted peak `m`. -/
def tdegree (c01 c10 : ℝ) (μ : Bool → Y → ℝ) (b : Y → Bool) (m : ℝ) (y : Y) : ℝ :=
  if 0 < aedge c01 c10 μ b y then min 1 (m / acost c01 c10 b y) else 0

omit [Fintype Y] in
theorem tdegree_mem (c01 c10 : ℝ) (μ : Bool → Y → ℝ) (b : Y → Bool)
    (h01 : 0 < c01) (h10 : 0 < c10) {m : ℝ} (hm : 0 < m) (y : Y) :
    tdegree c01 c10 μ b m y ∈ Set.Icc (0 : ℝ) 1 := by
  unfold tdegree
  split
  · have hc := acost_pos c01 c10 h01 h10 b y
    have hdiv : 0 ≤ m / acost c01 c10 b y := div_nonneg hm.le hc.le
    exact ⟨le_min zero_le_one hdiv, min_le_left _ _⟩
  · norm_num

variable [Nonempty Y]

/-- Structured randomized challenger for a target weighted peak `m > 0`. -/
def mKernel (c01 c10 : ℝ) (h01 : 0 < c01) (h10 : 0 < c10)
    {m : ℝ} (hm : 0 < m) : FiniteKernel Y Bool :=
  probKernel b (tdegree c01 c10 μ b m) (tdegree_mem c01 c10 μ b h01 h10 hm)

omit [Nonempty Y] in
theorem rate_mKernel (c01 c10 : ℝ) (h01 : 0 < c01) (h10 : 0 < c10)
    {m : ℝ} (hm : 0 < m) (y : Y) :
    rate b (mKernel (μ := μ) (b := b) c01 c10 h01 h10 hm) y =
      tdegree c01 c10 μ b m y :=
  rate_probKernel b _ _ y

omit [Nonempty Y] in
theorem asaving_mKernel (c01 c10 : ℝ) (h01 : 0 < c01) (h10 : 0 < c10)
    {m : ℝ} (hm : 0 < m) :
    asaving c01 c10 μ b (mKernel (μ := μ) (b := b) c01 c10 h01 h10 hm) =
      profit (μ := μ) (b := b) c01 c10 false * min 1 (m / c01) +
        profit (μ := μ) (b := b) c01 c10 true * min 1 (m / c10) := by
  rw [asaving_eq]
  have step (y : Y) :
      rate b (mKernel (μ := μ) (b := b) c01 c10 h01 h10 hm) y *
        aedge c01 c10 μ b y =
      (if b y = false then max (aedge c01 c10 μ b y) 0 * min 1 (m / c01)
       else max (aedge c01 c10 μ b y) 0 * min 1 (m / c10)) := by
    rw [rate_mKernel]
    unfold tdegree
    cases hb : b y
    · by_cases hg : 0 < aedge c01 c10 μ b y
      · simp [hg, acost, hb, max_eq_left hg.le, mul_comm]
      · simp [hg, max_eq_right (le_of_not_gt hg)]
    · by_cases hg : 0 < aedge c01 c10 μ b y
      · simp [hg, acost, hb, max_eq_left hg.le, mul_comm]
      · simp [hg, max_eq_right (le_of_not_gt hg)]
  calc
    ∑ y, rate b (mKernel (μ := μ) (b := b) c01 c10 h01 h10 hm) y *
        aedge c01 c10 μ b y =
      ∑ y, (if b y = false then max (aedge c01 c10 μ b y) 0 * min 1 (m / c01)
        else max (aedge c01 c10 μ b y) 0 * min 1 (m / c10)) :=
      Finset.sum_congr rfl fun y _ => step y
    _ = (∑ y, (if b y = false then max (aedge c01 c10 μ b y) 0 else 0)) *
          min 1 (m / c01) +
        (∑ y, (if b y = true then max (aedge c01 c10 μ b y) 0 else 0)) *
          min 1 (m / c10) := by
      have hdecomp : (∑ y,
          if b y = false then max (aedge c01 c10 μ b y) 0 * min 1 (m / c01)
          else max (aedge c01 c10 μ b y) 0 * min 1 (m / c10)) =
          ∑ y, ((if b y = false then max (aedge c01 c10 μ b y) 0 else 0) *
              min 1 (m / c01) +
            (if b y = true then max (aedge c01 c10 μ b y) 0 else 0) *
              min 1 (m / c10)) := by
        apply Finset.sum_congr rfl
        intro y _
        cases b y <;> simp
      rw [hdecomp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    _ = profit (μ := μ) (b := b) c01 c10 false * min 1 (m / c01) +
        profit (μ := μ) (b := b) c01 c10 true * min 1 (m / c10) := rfl

omit [Nonempty Y] in
theorem arate_mKernel_le (c01 c10 : ℝ) (h01 : 0 < c01) (h10 : 0 < c10)
    {m : ℝ} (hm : 0 < m) (y : Y) :
    arate c01 c10 b (mKernel (μ := μ) (b := b) c01 c10 h01 h10 hm) y ≤ m := by
  unfold arate
  rw [rate_mKernel]
  unfold tdegree
  by_cases hg : 0 < aedge c01 c10 μ b y
  · simp only [hg, ite_true]
    exact mul_min_div_le (acost_pos c01 c10 h01 h10 b y)
  · simpa [hg] using hm.le

theorem protects_mKernel (c01 c10 : ℝ) (h01 : 0 < c01) (h10 : 0 < c10)
    (ht : 0 ≤ t) {m : ℝ} (hm : 0 < m) :
    aprotects (μ := μ) (b := b)
      (q := mKernel (μ := μ) (b := b) c01 c10 h01 h10 hm)
      (c01 := c01) (c10 := c10) (t := t)
      ((1 - t) * (profit (μ := μ) (b := b) c01 c10 false * min 1 (m / c01) +
        profit (μ := μ) (b := b) c01 c10 true * min 1 (m / c10)) - t * m) := by
  rw [aprotects_iff (μ := μ) (b := b)
    (q := mKernel (μ := μ) (b := b) c01 c10 h01 h10 hm) (c01 := c01) (c10 := c10)
    (h01 := h01) (h10 := h10) (t := t) (ht := ht)]
  intro y
  rw [asaving_mKernel]
  have hle := arate_mKernel_le (μ := μ) (b := b) c01 c10 h01 h10 hm y
  have htle := mul_le_mul_of_nonneg_left hle ht
  linarith

omit [Nonempty Y] in
theorem asaving_keep (c01 c10 : ℝ) :
    asaving c01 c10 μ b (FiniteKernel.deterministic b) = 0 := by
  rw [asaving_eq]
  apply Finset.sum_eq_zero
  intro y _
  simp [rate, FiniteKernel.deterministic]

theorem baseline_protects (c01 c10 : ℝ) (h01 : 0 < c01) (h10 : 0 < c10)
    {t : ℝ} (ht : 0 ≤ t) :
    aprotects (μ := μ) (b := b)
      (q := FiniteKernel.deterministic b) (c01 := c01) (c10 := c10) (t := t) 0 := by
  rw [aprotects_iff (μ := μ) (b := b)
    (q := FiniteKernel.deterministic b) (c01 := c01) (c10 := c10)
    (h01 := h01) (h10 := h10) (t := t) (ht := ht)]
  intro y
  rw [asaving_keep]
  have hrate : rate b (FiniteKernel.deterministic b) y = 0 := by
    simp [rate, FiniteKernel.deterministic]
  simp [arate, hrate]

theorem protects_cand0 (c01 c10 : ℝ) (h01 : 0 < c01) (h10 : 0 < c10)
    {t : ℝ} (ht : 0 ≤ t) :
    aprotects (μ := μ) (b := b)
      (q := mKernel (μ := μ) (b := b) c01 c10 h01 h10 h01)
      (c01 := c01) (c10 := c10) (t := t) (cand0 μ b t c01 c10) := by
  have hp := protects_mKernel (μ := μ) (b := b) (t := t) c01 c10 h01 h10 ht
    (m := c01) h01
  convert hp using 2
  unfold cand0
  rw [div_self h01.ne']
  simp [min_self, mul_comm]

theorem protects_cand1 (c01 c10 : ℝ) (h01 : 0 < c01) (h10 : 0 < c10)
    {t : ℝ} (ht : 0 ≤ t) :
    aprotects (μ := μ) (b := b)
      (q := mKernel (μ := μ) (b := b) c01 c10 h01 h10 h10)
      (c01 := c01) (c10 := c10) (t := t) (cand1 μ b t c01 c10) := by
  have hp := protects_mKernel (μ := μ) (b := b) (t := t) c01 c10 h01 h10 ht
    (m := c10) h10
  convert hp using 2
  unfold cand1
  rw [div_self h10.ne']
  simp [min_self, add_comm, mul_comm]

/-- Closed-form maximin over all randomized challengers. -/
theorem maximin (c01 c10 : ℝ) (h01 : 0 < c01) (h10 : 0 < c10)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {r | ∃ p : FiniteKernel Y Bool,
      aprotects (μ := μ) (b := b) (q := p)
        (c01 := c01) (c10 := c10) (t := t) r}
      (avalue μ b t c01 c10) := by
  constructor
  · by_cases hmax : max (cand0 μ b t c01 c10) (cand1 μ b t c01 c10) ≤ 0
    · refine ⟨FiniteKernel.deterministic b, ?_⟩
      have hv : avalue μ b t c01 c10 = 0 := by
        unfold avalue
        exact max_eq_left hmax
      rw [hv]
      exact baseline_protects (μ := μ) (b := b) c01 c10 h01 h10 ht.1
    · have hpos : 0 < max (cand0 μ b t c01 c10) (cand1 μ b t c01 c10) :=
        not_le.mp hmax
      have hv : avalue μ b t c01 c10 =
          max (cand0 μ b t c01 c10) (cand1 μ b t c01 c10) := by
        unfold avalue
        exact max_eq_right hpos.le
      rw [hv]
      rcases le_total (cand0 μ b t c01 c10) (cand1 μ b t c01 c10) with hle | hle
      · refine ⟨mKernel (μ := μ) (b := b) c01 c10 h01 h10 h10, ?_⟩
        rw [max_eq_right hle]
        exact protects_cand1 (μ := μ) (b := b) c01 c10 h01 h10 ht.1
      · refine ⟨mKernel (μ := μ) (b := b) c01 c10 h01 h10 h01, ?_⟩
        rw [max_eq_left hle]
        exact protects_cand0 (μ := μ) (b := b) c01 c10 h01 h10 ht.1
  · rintro r ⟨p, hp⟩
    obtain ⟨y, hy⟩ := peak_arate (b := b) (q := p) c01 c10
    have hr := (aprotects_iff (μ := μ) (b := b) (q := p)
      (c01 := c01) (c10 := c10) (h01 := h01) (h10 := h10)
      (t := t) (r := r) (ht := ht.1)).mp hp y
    have hm0 : 0 ≤ arate c01 c10 b p y := (arate_mem h01 h10 b p y).1
    have hnom := nominal_le (μ := μ) (b := b) (q := p) c01 c10 h01 h10 hm0 hy
    have hsc := scalar_le (μ := μ) (b := b) (t := t) c01 c10 h01 h10 ht.1 hm0
    have hcoef : 0 ≤ 1 - t := by linarith [ht.2]
    have hmul := mul_le_mul_of_nonneg_left hnom hcoef
    have hmid : (1 - t) * asaving c01 c10 μ b p - t * arate c01 c10 b p y ≤
        (1 - t) * (profit (μ := μ) (b := b) c01 c10 false * min 1 (arate c01 c10 b p y / c01) +
          profit (μ := μ) (b := b) c01 c10 true * min 1 (arate c01 c10 b p y / c10)) -
          t * arate c01 c10 b p y := by
      linarith
    exact hr.trans (hmid.trans hsc)

/-! ## Recovery of the symmetric SafeReport model -/

theorem aloss_equal (c : ℝ) (x a : Bool) : aloss c c x a = c * err x a := by
  cases x <;> cases a <;> simp [aloss, err]

omit [Fintype Y] [Nonempty Y] in
theorem aedge_equal (c : ℝ) (y : Y) :
    aedge c c μ b y = c * edge μ b y := by
  rw [aedge_eq]
  unfold edge
  cases b y <;> simp <;> ring

omit [Nonempty Y] in
theorem arate_equal (c : ℝ) (y : Y) :
    arate c c b q y = c * rate b q y := by
  unfold arate acost
  cases b y <;> simp

omit [Nonempty Y] in
theorem asaving_equal (c : ℝ) :
    asaving c c μ b q = c * saving μ b q := by
  rw [asaving_eq, saving_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [aedge_equal]
  ring

omit [Nonempty Y] in
theorem worst_equal (c : ℝ) (y : Y) :
    (1 - t) * asaving c c μ b q - t * arate c c b q y =
      c * ((1 - t) * saving μ b q - t * rate b q y) := by
  rw [asaving_equal, arate_equal]
  ring

omit [Nonempty Y] in
theorem profit_equal (c : ℝ) (hc : 0 < c) :
    profit (μ := μ) (b := b) c c false + profit (μ := μ) (b := b) c c true =
      c * upside μ b := by
  rw [profit_add (μ := μ) (b := b), upside, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [aedge_equal]
  by_cases he : 0 ≤ edge μ b y
  · rw [max_eq_left he, max_eq_left (mul_nonneg hc.le he)]
  · have hn : edge μ b y ≤ 0 := le_of_not_ge he
    rw [max_eq_right hn, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc.le hn), mul_zero]

omit [Nonempty Y] in
theorem avalue_equal (c : ℝ) (hc : 0 < c) :
    avalue μ b t c c = c * max 0 (surplus μ b t) := by
  have hcc : c / c = 1 := div_self hc.ne'
  have hp := profit_equal (μ := μ) (b := b) c hc
  have hcand0 : cand0 μ b t c c = c * surplus μ b t := by
    unfold cand0 surplus
    rw [hcc]
    simp only [min_self, one_mul]
    rw [hp]
    ring
  have hcand1 : cand1 μ b t c c = c * surplus μ b t := by
    unfold cand1 surplus
    rw [hcc]
    simp only [min_self, one_mul]
    rw [add_comm (profit (μ := μ) (b := b) c c true)
      (profit (μ := μ) (b := b) c c false), hp]
    ring
  unfold avalue
  rw [hcand0, hcand1, max_self]
  by_cases hs : 0 ≤ surplus μ b t
  · have hcs : 0 ≤ c * surplus μ b t := mul_nonneg hc.le hs
    rw [max_eq_right hcs, max_eq_right hs]
  · have hn : surplus μ b t ≤ 0 := le_of_not_ge hs
    have hcn : c * surplus μ b t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le hn
    rw [max_eq_left hcn, max_eq_left hn, mul_zero]

end
end FEP.SafeAsymmetricReport

#print axioms FEP.SafeAsymmetricReport.aedge_eq
#print axioms FEP.SafeAsymmetricReport.contrast_aloss
#print axioms FEP.SafeAsymmetricReport.asaving_eq
#print axioms FEP.SafeAsymmetricReport.acost_pos
#print axioms FEP.SafeAsymmetricReport.arate_mem
#print axioms FEP.SafeAsymmetricReport.contrast_ge
#print axioms FEP.SafeAsymmetricReport.lower
#print axioms FEP.SafeAsymmetricReport.attack
#print axioms FEP.SafeAsymmetricReport.aprotects_iff
#print axioms FEP.SafeAsymmetricReport.worst
#print axioms FEP.SafeAsymmetricReport.peak_arate
#print axioms FEP.SafeAsymmetricReport.profit_add
#print axioms FEP.SafeAsymmetricReport.nominal_le
#print axioms FEP.SafeAsymmetricReport.scalar_le
#print axioms FEP.SafeAsymmetricReport.rate_probKernel
#print axioms FEP.SafeAsymmetricReport.tdegree_mem
#print axioms FEP.SafeAsymmetricReport.rate_mKernel
#print axioms FEP.SafeAsymmetricReport.asaving_mKernel
#print axioms FEP.SafeAsymmetricReport.arate_mKernel_le
#print axioms FEP.SafeAsymmetricReport.protects_mKernel
#print axioms FEP.SafeAsymmetricReport.asaving_keep
#print axioms FEP.SafeAsymmetricReport.baseline_protects
#print axioms FEP.SafeAsymmetricReport.protects_cand0
#print axioms FEP.SafeAsymmetricReport.protects_cand1
#print axioms FEP.SafeAsymmetricReport.maximin
#print axioms FEP.SafeAsymmetricReport.aloss_equal
#print axioms FEP.SafeAsymmetricReport.aedge_equal
#print axioms FEP.SafeAsymmetricReport.arate_equal
#print axioms FEP.SafeAsymmetricReport.asaving_equal
#print axioms FEP.SafeAsymmetricReport.worst_equal
#print axioms FEP.SafeAsymmetricReport.profit_equal
#print axioms FEP.SafeAsymmetricReport.avalue_equal
