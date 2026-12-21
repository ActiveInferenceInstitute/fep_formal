import SwitchReport

/-!
# Transfer with randomized action rules

Weight a changed joint mass by the total variation between action distributions.
For contamination with an arbitrary joint law, exact worst regret reduces to
one state, one report and one action. The rival can reoptimize after the shift.
-/

namespace FEP.DriftReport

open FEP FEP.FiniteActions
noncomputable section

variable {X Y A : Type*} [Fintype X] [Fintype Y] [Fintype A]
  (p q : FiniteKernel Y A)

def tv (y : Y) := (∑ a, |p y a - q y a|) / 2

def contrast (f : A → ℝ) (y : Y) := ∑ a, (p y a - q y a) * f a

theorem tv_zero_iff (y : Y) : tv p q y = 0 ↔ ∀ a, p y a = q y a := by
  simp [tv, Finset.sum_eq_zero_iff_of_nonneg (fun a _ => abs_nonneg (p y a - q y a)),
    sub_eq_zero]

theorem tv_bound (y : Y) : tv p q y ≤ 1 := by
  rw [tv, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ ∑ a, (p y a + q y a) := Finset.sum_le_sum fun a _ => by
      simpa [abs_of_nonneg (p.nonneg y a), abs_of_nonneg (q.nonneg y a)] using
        (abs_sub (p y a) (q y a))
    _ = _ := by rw [Finset.sum_add_distrib, p.sum_one, q.sum_one]; norm_num

theorem center (f : A → ℝ) (y : Y) (t : ℝ) :
    contrast p q f y = contrast p q (fun a => f a - t) y := by
  simp only [contrast, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_one, q.sum_one,
    sub_self, zero_mul, sub_zero]

theorem variation [Nonempty A] (f : A → ℝ) (y : Y) {M : ℝ}
    (h : ∀ a b, |f a - f b| ≤ M) : |contrast p q f y| ≤ tv p q y * M := by
  obtain ⟨b, hb⟩ := best_attained f
  have hc (a : A) : |f a - (f b + M / 2)| ≤ M / 2 := by
    have hl := best_le f a
    rw [hb] at hl
    exact abs_le.mpr ⟨by linarith, by linarith [(abs_le.mp (h a b)).2]⟩
  rw [center p q f y (f b + M / 2)]
  unfold contrast
  calc
    _ ≤ ∑ a, |(p y a - q y a) * (f a - (f b + M / 2))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, |p y a - q y a| * (M / 2) := Finset.sum_le_sum fun a _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hc a) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, tv]; ring

/-- The best unit-range row contrast attains TV. No smaller universal row weight works. -/
theorem attains (y : Y) :
    ∃ f : A → ℝ, (∀ a, f a = 0 ∨ f a = 1) ∧ contrast p q f y = tv p q y := by
  let f (a : A) := if q y a ≤ p y a then (1 : ℝ) else 0
  refine ⟨f, fun a => by unfold f; split <;> simp, ?_⟩
  rw [center p q f y (1 / 2), tv, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  dsimp only [f]
  split
  · rename_i h
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  · rename_i h
    rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]
    ring

variable (loss : X → A → ℝ) (μ ν : X → Y → ℝ)

def gain := ∑ x, ∑ y, μ x y * contrast p q (loss x) y

def charge := ∑ x, ∑ y, |ν x y - μ x y| * tv p q y

theorem realized (π : FiniteLaw X) (K : FiniteKernel X Y) :
    gain p q loss (SwitchReport.mass π K) =
      ruleRisk loss π K p - ruleRisk loss π K q := by
  unfold gain ruleRisk
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  simp only [contrast, SwitchReport.mass, jointRisk, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => by ring

theorem transfer [Nonempty A] {M : ℝ} (h : ∀ x a b, |loss x a - loss x b| ≤ M) :
    |gain p q loss ν - gain p q loss μ| ≤ charge p q μ ν * M := by
  simp only [gain, charge, ← Finset.sum_sub_distrib, ← sub_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro x _
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro y _
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (variation p q (loss x) y (h x)) (abs_nonneg _)

section Deterministic

variable [DecidableEq A] (a b : Y → A)

theorem hard_gain :
    gain (FiniteKernel.deterministic a) (FiniteKernel.deterministic b) loss μ =
      SwitchReport.gain loss μ a b := by
  simp [gain, contrast, FiniteKernel.deterministic, sub_mul, Finset.sum_sub_distrib,
    SwitchReport.gain]

theorem hard_tv (y : Y) :
    tv (FiniteKernel.deterministic a) (FiniteKernel.deterministic b) y =
      if a y = b y then 0 else 1 := by
  by_cases h : a y = b y
  · simp [tv, FiniteKernel.deterministic, h]
  · let d (i : A) := if i = a y then (1 : ℝ) else 0
    let e (i : A) := if i = b y then (1 : ℝ) else 0
    have he i : |d i - e i| = d i + e i := by
      by_cases hi : i = a y
      · subst i
        simp [d, e, h]
      · by_cases hj : i = b y
        · subst i
          simp [d, e, hi]
        · simp [d, e, hi, hj]
    change (∑ i, |d i - e i|) / 2 = _
    simp only [he, Finset.sum_add_distrib]
    norm_num [h, d, e]

theorem hard_charge :
    charge (FiniteKernel.deterministic a) (FiniteKernel.deterministic b) μ ν =
      SwitchReport.disagreement μ ν a b := by
  unfold charge SwitchReport.disagreement
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [hard_tv]
  split <;> simp

end Deterministic

/-- Joint mass change weighted by action TV and a state-specific loss range. -/
def marginCharge (B : X → ℝ) :=
  ∑ x, ∑ y, |ν x y - μ x y| * tv p q y * B x

theorem localized [Nonempty A] {B : X → ℝ}
    (h : ∀ x a b, |loss x a - loss x b| ≤ B x) :
    |gain p q loss ν - gain p q loss μ| ≤ marginCharge p q μ ν B := by
  simp only [gain, marginCharge, ← Finset.sum_sub_distrib, ← sub_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro x _
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro y _
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (variation p q (loss x) y (h x)) (abs_nonneg _)

variable [Nonempty A] (π : FiniteLaw X) (K : FiniteKernel X Y)

def excess := ruleRisk loss π K p - observedRisk loss π K

theorem excess_eq : excess p loss π K =
    ∑ y, ∑ a, p y a * regret loss π K y a :=
  ruleRisk_excess loss π K p

theorem gain_excess : gain p q loss (SwitchReport.mass π K) =
    excess p loss π K - excess q loss π K := by
  rw [realized, excess, excess]
  ring

/-- A target rival with certified excess is enough. The source rival's
suboptimality tightens the certificate, including on a shifted prior. -/
theorem excess_transfer (π' : FiniteLaw X) (K' : FiniteKernel X Y)
    {B : X → ℝ} (h : ∀ x a b, |loss x a - loss x b| ≤ B x) :
    excess p loss π' K' ≤ excess p loss π K + excess q loss π' K' - excess q loss π K +
      marginCharge p q (SwitchReport.mass π K) (SwitchReport.mass π' K') B := by
  have ht := (abs_le.mp (localized p q loss (SwitchReport.mass π K)
    (SwitchReport.mass π' K') h)).2
  rw [gain_excess, gain_excess] at ht
  linarith

/-- Pointwise excess cost of the policy relative to one action. -/
def margin (x : X) (y : Y) (a : A) := (∑ b, p y b * loss x b) - loss x a

omit [Nonempty A] [Fintype X] in
theorem margin_eq (x : X) (y : Y) :
    ∑ a, q y a * margin p loss x y a = contrast p q (loss x) y := by
  simp only [margin, contrast, mul_sub, sub_mul, Finset.sum_sub_distrib,
    ← Finset.sum_mul, q.sum_one, one_mul]

variable (t : ℝ)

/-- Contaminate the joint law, allowing mass on previously impossible cells. -/
def contaminate (μ : X → Y → ℝ) (t : ℝ) (ξ : FiniteLaw (X × Y)) (x : X) (y : Y) :=
  (1 - t) * μ x y + t * ξ (x, y)

omit [Nonempty A] in
theorem affine (ξ : FiniteLaw (X × Y)) :
    gain p q loss (contaminate μ t ξ) =
      (1 - t) * gain p q loss μ + t * ∑ z, ξ z * contrast p q (loss z.1) z.2 := by
  simp only [gain, contaminate, Fintype.sum_prod_type, add_mul, mul_assoc,
    Finset.sum_add_distrib, Finset.mul_sum]

/-- The rival pays a source penalty only where it overrides a Bayes decision. -/
def score (x : X) (y : Y) (a : A) :=
  (1 - t) * excess p loss π K + t * margin p loss x y a -
    (1 - t) * regret loss π K y a

private theorem average_le {I : Type*} [Fintype I] (w : FiniteLaw I)
    {f : I → ℝ} {r : ℝ} (h : ∀ i, f i ≤ r) : ∑ i, w i * f i ≤ r := by
  calc
    _ ≤ ∑ i, w i * r := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (w.nonneg i)
    _ = r := by rw [← Finset.sum_mul, w.sum_one, one_mul]

theorem against_atom (ht : t ≤ 1) (x : X) (y : Y) :
    (1 - t) * gain p q loss (SwitchReport.mass π K) + t * contrast p q (loss x) y ≤
      ∑ a, q y a * score p loss π K t x y a := by
  have he : ∑ a, q y a * regret loss π K y a ≤ excess q loss π K := by
    rw [excess_eq]
    exact Finset.single_le_sum (f := fun z => ∑ a, q z a * regret loss π K z a)
      (fun z _ => Finset.sum_nonneg fun a _ =>
        mul_nonneg (q.nonneg z a) (regret_nonneg loss π K z a)) (Finset.mem_univ y)
  rw [gain_excess, ← margin_eq]
  simp only [score, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, q.sum_one, one_mul]
  simp_rw [mul_left_comm (q y _) t, mul_left_comm (q y _) (1 - t)]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  linarith [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr ht)]

theorem upper {r : ℝ} (ht : t ≤ 1)
    (h : ∀ x y a, score p loss π K t x y a ≤ r) (ξ : FiniteLaw (X × Y)) :
    gain p q loss (contaminate (SwitchReport.mass π K) t ξ) ≤ r := by
  have hl (z : X × Y) :
      (1 - t) * gain p q loss (SwitchReport.mass π K) +
      t * contrast p q (loss z.1) z.2 ≤ r :=
    (against_atom p q loss π K t ht _ _).trans (average_le (q.row z.2) (h z.1 z.2))
  have hr := average_le ξ hl
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ξ.sum_one, one_mul] at hr
  simp_rw [mul_left_comm (ξ _) t] at hr
  rwa [affine, Finset.mul_sum]

/-- Override one report and preserve a source minimizer at all others. -/
theorem witness (x : X) (y : Y) (a : A) :
    ∃ ξ : FiniteLaw (X × Y), ∃ q : FiniteKernel Y A,
      gain p q loss (contaminate (SwitchReport.mass π K) t ξ) =
        score p loss π K t x y a := by
  classical
  obtain ⟨b, hb⟩ := SwitchReport.exists_bayes loss π K
  let c (z : Y) := if z = y then a else b z
  let q := FiniteKernel.deterministic c
  have he : excess q loss π K = regret loss π K y a := by
    rw [excess_eq, Finset.sum_eq_single y]
    · simp [q, FiniteKernel.deterministic, c]
    · intro z _ hz
      simp [q, FiniteKernel.deterministic, c, hz, regret, hb z]
    · simp
  refine ⟨FiniteLaw.pointMass (x, y), q, ?_⟩
  rw [affine, gain_excess, he, score]
  simp only [FiniteLaw.pointMass, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [← margin_eq]
  simp [q, c, FiniteKernel.deterministic]
  ring

/-- An infinite family of contaminants and randomized rivals reduces to finite scores. -/
theorem robust_iff {r : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (∀ (ξ : FiniteLaw (X × Y)) (q : FiniteKernel Y A),
      gain p q loss (contaminate (SwitchReport.mass π K) t ξ) ≤ r) ↔
    ∀ x y a, score p loss π K t x y a ≤ r := by
  constructor
  · intro h x y a
    obtain ⟨ξ, q, he⟩ := witness p loss π K t x y a
    exact he.ge.trans (h ξ q)
  · exact fun h ξ q => upper p q loss π K t ht.2 h ξ

theorem worst [Nonempty X] [Nonempty Y] (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ x y a, IsGreatest {r | ∃ (ξ : FiniteLaw (X × Y)) (q : FiniteKernel Y A),
      gain p q loss (contaminate (SwitchReport.mass π K) t ξ) = r}
        (score p loss π K t x y a) := by
  let f (z : X × Y × A) := score p loss π K t z.1 z.2.1 z.2.2
  obtain ⟨⟨x,y,a⟩, _, hm⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨x,y,a, witness p loss π K t x y a, ?_⟩
  rintro _ ⟨ξ, q, rfl⟩
  exact upper p q loss π K t ht.2 (fun i j b => hm (i,j,b) (Finset.mem_univ _)) ξ

end
end FEP.DriftReport
