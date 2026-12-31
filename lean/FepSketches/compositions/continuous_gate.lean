module
public import FepSketches.compositions.discounted_control
public import FepSketches.intervention

@[expose] public section

/-!
# Choosing a continuous probability of intervention

A controller sets the intensity u in [0,1] and pays a quadratic adjustment
cost. The executed mode and its report are both observed. Future costs
therefore enter the optimization through the two separate conditional laws.
-/

namespace FEPComposed.ContinuousGate

open FEP FEP.Intervention FEPComposed.DiscountedControl Finset

noncomputable section

abbrev Intensity := Set.Icc (0 : ℝ) 1

def project (x : ℝ) : Intensity :=
  ⟨min 1 (max 0 x), le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem project_interval (x u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (min 1 (max 0 x) - x)^2 + (u - min 1 (max 0 x))^2 ≤ (u - x)^2 := by
  rcases le_total x 0 with h | h
  · rw [max_eq_left h, min_eq_right zero_le_one]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hu.1 h]
  rw [max_eq_right h]
  rcases le_total x 1 with h' | h'
  · rw [min_eq_right h']
    simp
  rw [min_eq_left h']
  nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr h')]

theorem gate_square (l r c w u : ℝ) (hc : 0 < c) :
    (1-u)*l + u*r + c*(u-w)^2 =
      l + w*(r-l) - (r-l)^2/(4*c) + c*(u-(w-(r-l)/(2*c)))^2 := by
  field_simp
  ring

def price (l r c w u : ℝ) : ℝ := mix l r u + c*(u-w)^2

def choose (l r c w : ℝ) : Intensity := project (w - (r-l)/(2*c))

theorem quadratic_gap (l r c w : ℝ) (hc : 0 < c) (u : Intensity) :
    price l r c w (choose l r c w) + c*((u:ℝ) - choose l r c w)^2 ≤
      price l r c w u := by
  unfold price mix choose project
  rw [gate_square _ _ _ _ _ hc, gate_square l r c w u hc]
  linarith only [mul_le_mul_of_nonneg_left
    (project_interval (w - (r-l)/(2*c)) u u.property) hc.le]

def tagged {Y : Type*} [Fintype Y] (p : Bool → FiniteLaw Y) (u : Intensity) :
    FiniteLaw (Bool × Y) where
  mass z := (if z.1 then (u:ℝ) else 1-u) * p z.1 z.2
  nonneg z := mul_nonneg (by split; exact u.property.1; exact sub_nonneg.mpr u.property.2)
    ((p _).nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false, ← mul_sum, FiniteLaw.sum_one]
    ring

theorem tagged_mean {Y : Type*} [Fintype Y] (p : Bool → FiniteLaw Y)
    (u : Intensity) (f : Bool → Y → ℝ) :
    ∑ z, tagged p u z * f z.1 z.2 =
      mix (∑ y, p false y * f false y) (∑ y, p true y * f true y) u := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [tagged, ite_true, Bool.false_eq_true, ite_false,
    mul_assoc, ← mul_sum, mix]
  ring

variable {B Y : Type*} [Fintype Y] (M : Model B Bool Y)
  (c : ℝ) (w : B → ℝ)

def control : Model B Intensity (Bool × Y) where
  observation b u := tagged (M.observation b) u
  update b _ z := M.update b z.1 z.2
  stage b u := price (M.stage b false) (M.stage b true) c (w b) u
  discount := M.discount
  nonneg := M.nonneg
  lt_one := M.lt_one

/-- The continuation is weighted by the probability of the executed mode. -/
theorem reduce (v : B → ℝ) (b : B) (u : Intensity) :
    Q (control M c w) v b u =
      price (Q M v b false) (Q M v b true) c (w b) u := by
  simp only [Q, backup, control]
  rw [tagged_mean (M.observation b) u (fun i y ↦ v (M.update b i y))]
  unfold price mix
  ring

def pick (v : B → ℝ) (b : B) : Intensity :=
  choose (Q M v b false) (Q M v b true) c (w b)

variable (hc : 0 < c)
include hc

theorem advantage (v : B → ℝ) (b : B) (u : Intensity) :
    Q (control M c w) v b (pick M c w v b) + c*((u:ℝ) - pick M c w v b)^2 ≤
      Q (control M c w) v b u := by
  rw [reduce, reduce]
  exact quadratic_gap _ _ _ _ hc u

theorem attains : Attained (control M c w) := by
  intro v b
  exact ⟨pick M c w v b, fun u ↦
    (le_add_of_nonneg_right (mul_nonneg hc.le (sq_nonneg _))).trans (advantage M c w hc v b u)⟩

theorem only_minimum (v : B → ℝ) (b : B) (u : Intensity)
    (h : ∀ a, Q (control M c w) v b u ≤ Q (control M c w) v b a) :
    u = pick M c w v b := by
  apply Subtype.ext
  by_contra ne
  have hp := mul_pos hc (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
  linarith only [hp, advantage M c w hc v b u, h (pick M c w v b)]

variable [Fintype B]

theorem stationary_formula (b : B) :
    stationary (control M c w) (attains M c w hc) b =
      pick M c w (optimalValue (control M c w) (attains M c w hc)) b := by
  apply only_minimum M c w hc
  exact fun u ↦ bellman_le _ (attains M c w hc) _ b u

/-- Error in the value estimate controls the actual continuous actuator,
including at either saturation boundary. -/
theorem sensitivity (v z : B → ℝ) (b : B) :
    |(pick M c w v b : ℝ) - pick M c w z b| ≤ M.discount * dist v z / c := by
  have hr := Q_dist M v z b true
  have hl := Q_dist M v z b false
  rw [Real.dist_eq, abs_le] at hr hl
  let x := w b - (Q M v b true - Q M v b false) / (2*c)
  let y := w b - (Q M z b true - Q M z b false) / (2*c)
  have h : |x-y| ≤ M.discount * dist v z / c := by
    rw [abs_le]
    unfold x y
    constructor <;> field_simp <;> linarith
  change |min 1 (max 0 x) - min 1 (max 0 y)| ≤ _
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · simpa using (div_nonneg (mul_nonneg M.nonneg (dist_nonneg (x := v) (y := z))) hc.le)
  · refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ h)
    simpa using (div_nonneg (mul_nonneg M.nonneg (dist_nonneg (x := v) (y := z))) hc.le)

end

end FEPComposed.ContinuousGate
