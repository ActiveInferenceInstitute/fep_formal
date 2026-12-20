import GeometricCalibration

/-!
# A four-state square with a variable radius

A state consists of a coordinate and its sign. Each of the four reports
specifies a preferred sign for each coordinate. The posterior assigns
mass (1 + r)/4 to a state with the preferred sign and (1 − r)/4 otherwise.
Every state has positive probability for 0 ≤ r < 1. The optimal factor is
four for 0 < r ≤ 1, including the endpoint with zeros.
-/
namespace FEP.SquareCalibration
open GeometricCalibration AuditBudget
noncomputable section
abbrev Pair := Bool × Bool

def side (i : Pair) (k : Bool) := if k then i.1 else i.2

def points (r : ℝ) (i x : Pair) : ℝ :=
  if side i x.1 = x.2 then (1+r)/4 else (1-r)/4

def axis (k : Bool) (x : Pair) : ℝ :=
  if k = x.1 then (if x.2 then 1 else -1) else 0

theorem row_sum (r : ℝ) (i : Pair) : ∑ x, points r i x = 1 := by
  rcases i with ⟨u,v⟩
  cases u <;> cases v <;> simp [Fintype.sum_prod_type, points, side] <;> ring

theorem valid {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) (i x : Pair) : 0 ≤ points r i x := by
  rcases hr with ⟨h,h'⟩
  unfold points
  split <;> linarith

theorem interior {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) (i x : Pair) : 0 < points r i x := by
  rcases hr with ⟨h,h'⟩
  unfold points
  split <;> linarith

theorem unit (k : Bool) (x : Pair) : |axis k x| ≤ 1 := by
  unfold axis
  split_ifs <;> norm_num

theorem reading (r : ℝ) (i : Pair) (k : Bool) :
    score (points r) (axis k) i = if side i k then r/2 else -(r/2) := by
  rcases i with ⟨u,v⟩
  cases k <;> cases u <;> cases v <;>
    simp [score, Fintype.sum_prod_type, points, axis, side] <;> ring

theorem component {r : ℝ} (hr : 0 ≤ r) (i j : Pair) (k : Bool) :
    ((∑ t, |points r i (k,t) - points r j (k,t)|) / 2) =
    margin (score (points r) (axis k) i) (score (points r) (axis k) j) +
    margin (score (points r) (axis k) j) (score (points r) (axis k) i) := by
  have hp : 0 ≤ r/2 := by linarith
  have he : (1+r)/4 - (1-r)/4 = r/2 := by ring
  have hn : (1-r)/4 - (1+r)/4 = -(r/2) := by ring
  simp only [Fintype.sum_bool, reading, points, margin]
  cases side i k <;> cases side j k <;>
    simp [he, hn, abs_of_nonneg hp, max_eq_right hp, max_eq_left (neg_nonpos.mpr hp),
      min_eq_left hp, min_eq_right hp]

theorem square_cover {r : ℝ} (hr : 0 ≤ r) (i j : Pair) :
    distance (points r i) (points r j) = ∑ k : Bool,
    (margin (score (points r) (axis k) i) (score (points r) (axis k) j) +
     margin (score (points r) (axis k) j) (score (points r) (axis k) i)) := by
  rw [distance, Fintype.sum_prod_type, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => component hr i j k

theorem upper {Z : Type*} [Fintype Z] {r : ℝ} (hr : 0 ≤ r)
    (q : FiniteLaw Z) (p : Z → FiniteLaw Pair) {t : ℝ}
    (h : ∀ k, increase q p (score (points r) (axis k)) ≤ t) :
    charge (points r) q p ≤ 4*t := by
  refine (averaged (points r) q p (fun k => score (points r) (axis k))
    (fun _ => 1) (fun _ => zero_le_one) (fun i j => ?_)).trans ?_
  · simp only [one_mul]
    exact (square_cover hr i j).le
  · simp only [Fintype.sum_bool, one_mul]
    linarith [h true, h false]

def hi : Pair := (true,true)
def lo : Pair := (false,false)
def east : Pair := (true,false)
def west : Pair := (false,true)

theorem diagonals {r : ℝ} (hr : 0 ≤ r) :
    distance (points r hi) (points r lo) = r ∧ distance (points r east) (points r west) = r := by
  have hp : 0 ≤ r/2 := by linarith
  rw [square_cover hr, square_cover hr]
  simp [reading, side, hi, lo, east, west, margin,
    max_eq_left (neg_nonpos.mpr hp), max_eq_right hp]; ring

theorem paired_abs {u v : ℝ} (hu : |u| ≤ 2) (hv : |v| ≤ 2) :
    |u+v| + |u-v| ≤ 4 := by
  rw [abs_le] at hu hv
  rcases le_total 0 (u+v) with h|h <;> rcases le_total 0 (u-v) with h'|h'
  · rw [abs_of_nonneg h,abs_of_nonneg h']; linarith
  · rw [abs_of_nonneg h,abs_of_nonpos h']; linarith
  · rw [abs_of_nonpos h,abs_of_nonneg h']; linarith
  · rw [abs_of_nonpos h,abs_of_nonpos h']; linarith

def cost (r R : ℝ) (a : Pair → ℝ) :=
  let d := score (points r) a
  dbl 1 R (d hi) (d lo) + dbl 1 R (d east) (d west)

def total (r R : ℝ) :=
  variation 1 R (points r hi) (points r lo) + variation 1 R (points r east) (points r west)

theorem test_cap {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R)
    (a : Pair → ℝ) (ha : ∀ x, |a x| ≤ 1) : cost r R a ≤ 2*r := by
  let d := score (points r) a
  let u := a (true,true) - a (true,false)
  let v := a (false,true) - a (false,false)
  have h₁ : d hi - d lo = r/2*(u+v) := by
    simp [d, u, v, score, points, hi, lo, side, Fintype.sum_prod_type]
    ring
  have h₂ : d east - d west = r/2*(u-v) := by
    simp [d, u, v, score, points, east, west, side, Fintype.sum_prod_type]
    ring
  have lim (x y : Pair) : |a x - a y| ≤ 2 := (abs_sub _ _).trans (by linarith [ha x,ha y])
  have h := paired_abs (lim (true,true) (true,false)) (lim (false,true) (false,false))
  refine (add_le_add (dbl_le zero_le_one hR (d hi) (d lo))
    (dbl_le zero_le_one hR (d east) (d west))).trans ?_
  have hp : 0 ≤ r/2 := by linarith
  rw [one_mul, one_mul, h₁, h₂, abs_mul, abs_mul, abs_of_nonneg hp, ← mul_add]
  exact (mul_le_mul_of_nonneg_left h hp).trans (by linarith)

theorem lower {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L) (h : L < 4)
    (m : Pair → ℝ) (hm : ∀ i, 0 < m i) :
    ∃ R e : ℝ, 1 ≤ R ∧ 0 < e ∧ (∀ i, e*(1+R) < m i) ∧
      ∀ a : Pair → ℝ, (∀ x, |a x| ≤ 1) → L * (e * cost r R a) < e * total r R := by
  let R := max 1 ((L+1)/(4-L))
  have hR : 1 ≤ R := le_max_left _ _
  have hR' := zero_le_one.trans hR
  have hd : 0 < 1 + R := by linarith
  have ht := (div_le_iff₀ (by linarith : 0 < 4-L)).mp
    (show (L+1)/(4-L) ≤ R from le_max_right _ _)
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ m Finset.univ_nonempty
  have he : 0 < m j / 2 / (1+R) := by have := hm j; positivity
  refine ⟨R,_,hR,he,fun i => ?_,fun a ha => ?_⟩
  · rw [div_mul_cancel₀ _ hd.ne']
    linarith [hm j, hj i (Finset.mem_univ _)]
  · rw [mul_left_comm L]
    apply mul_lt_mul_of_pos_left _ he
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (test_cap hr.le hR' a ha) hL) ?_
    rw [total, variation_eq _ hR', variation_eq _ hR', (diagonals hr.le).1, (diagonals hr.le).2,
      mul_one, ← mul_add, ← two_mul]
    exact mul_lt_mul_of_pos_right ((lt_div_iff₀ hd).mpr (by linarith)) (by positivity)

end
end FEP.SquareCalibration
