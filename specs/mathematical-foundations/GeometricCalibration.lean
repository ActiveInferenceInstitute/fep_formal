import SharpCalibration

/-!
# Calibration in arbitrary dimension

Every pair of distinct finite posterior vectors admits a bidirectional
two-column experiment. No normalized comparison can cross more than a
maximum cut. Conversely, on a simplex of pure states the balanced cuts
attain the bound. The index set counts distinct occupied beliefs.
-/
namespace FEP.GeometricCalibration
open AuditBudget SharpCalibration JointRiskMargins
noncomputable section
variable {I X : Type*} [Fintype I] [Fintype X] [DecidableEq I]

def cap (n : ℕ) := n*n/4
def edges (n : ℕ) : ℝ := (n:ℝ)*n-n
def factor (n : ℕ) : ℝ := edges n / cap n

def splitCost (s : Finset I) (i j : I) : ℝ :=
  if i ∈ s then (if j ∈ s then 0 else 1) else (if j ∈ s then 1 else 0)

theorem cut_sum (s : Finset I) :
    ∑ i, ∑ j, splitCost s i j = 2 * (s.card:ℝ) * (Fintype.card I - (s.card:ℝ)) := by
  let v := fun i => if i ∈ s then (1:ℝ) else 0
  have h : ∑ i, v i = (s.card:ℝ) := by
    simp [v]
  have aux (i j : I) : splitCost s i j = v i + v j - 2 * v i * v j := by
    unfold splitCost v
    split_ifs <;> norm_num
  simp only [aux, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, h]
  ring

theorem cap_bound (n k : ℕ) (h : k ≤ n) : k*(n-k) ≤ cap n := by
  rw [cap, Nat.le_div_iff_mul_le (by decide : 0 < 4)]
  have hm := Nat.sub_add_cancel h
  generalize n-k = l at *
  rw [← hm]
  nlinarith [sq_nonneg ((k : ℤ) - l)]

theorem cap_balanced (n : ℕ) : (n/2)*(n-n/2) = cap n := by
  apply le_antisymm (cap_bound _ _ (by omega))
  unfold cap
  obtain h|h : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
  · generalize n/2 = k at *
    subst n
    rw [show 2*k-k=k by omega, show 2*k*(2*k)=4*(k*k) by ring]
    omega
  · generalize n/2 = k at *
    subst n
    rw [show 2*k+1-k=k+1 by omega, show (2*k+1)*(2*k+1)=4*(k*(k+1))+1 by ring]
    omega

theorem cut_le (s : Finset I) :
    ∑ i, ∑ j, splitCost s i j ≤ 2 * (cap (Fintype.card I) : ℝ) := by
  rw [cut_sum, mul_assoc, ← Nat.cast_sub (Finset.card_le_univ s), ← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (cap_bound _ _ (Finset.card_le_univ s))) (by norm_num)

theorem balanced_exists (I : Type*) [Fintype I] [DecidableEq I] :
    ∃ s : Finset I, ∑ i, ∑ j, splitCost s i j = 2 * (cap (Fintype.card I) : ℝ) := by
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset I)) (n := Fintype.card I / 2) (by rw [Finset.card_univ]; omega)
  refine ⟨s,?_⟩
  rw [cut_sum, mul_assoc, ← Nat.cast_sub (Finset.card_le_univ s), ← Nat.cast_mul,
    hs, cap_balanced]

theorem sum_offdiag (c : ℝ) :
    (∑ i : I, ∑ j : I, if i = j then 0 else c) = edges (Fintype.card I) * c := by
  have h (i j : I) : (if i = j then 0 else c) = c - (if i = j then c else 0) := by
    split <;> simp
  simp [h, Finset.sum_sub_distrib, edges]
  ring

def score (b : I → X → ℝ) (a : X → ℝ) (i : I) := ∑ x, b i x * a x

omit [Fintype I] [DecidableEq I] in
theorem finite_lipschitz (b : I → X → ℝ) {a : X → ℝ} (ha : ∀ x, |a x| ≤ 1)
    (i j : I) : |score b a i - score b a j| ≤ 2 * distance (b i) (b j) := by
  unfold score distance
  rw [← Finset.sum_sub_distrib, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (ha x)

def dbl (s R x y : ℝ) := pool s (R*s) x y + pool s (R*s) y x

theorem dbl_le {s R : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ R) (x y : ℝ) :
    dbl s R x y ≤ s * |x-y| := by
  by_cases h : x*y < 0
  · have h' : |x| + |y| = |x-y| := by
      rcases mul_neg_iff.mp h with h|h
      · rw [abs_of_pos h.1, abs_of_neg h.2, abs_of_nonneg (by linarith)]
        ring
      · rw [abs_of_neg h.1, abs_of_pos h.2, abs_of_nonpos (by linarith)]
        ring
    rw [← h', mul_add]
    exact add_le_add (pool_small hs (mul_nonneg hr hs) _ _) (pool_small hs (mul_nonneg hr hs) _ _)
  · rw [dbl, pool_zero hs (mul_nonneg hr hs) (not_lt.mp h),
      pool_zero hs (mul_nonneg hr hs) (by rw [mul_comm]; exact not_lt.mp h), add_zero]
    exact mul_nonneg hs (abs_nonneg _)

def scale (b : I → X → ℝ) (i j : I) := (distance (b i) (b j))⁻¹

omit [Fintype I] [DecidableEq I] in
theorem scale_nonneg (b : I → X → ℝ) (i j : I) : 0 ≤ scale b i j :=
  inv_nonneg.mpr (div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num))

theorem cut_control (b : I → X → ℝ) {a : X → ℝ} (ha : ∀ x, |a x| ≤ 1)
    {R : ℝ} (hr : 0 ≤ R) (i j : I) :
    dbl (scale b i j) R (score b a i) (score b a j) ≤
      2 * splitCost (Finset.univ.filter (fun l => 0 < score b a l)) i j := by
  have hs := scale_nonneg b i j
  by_cases h : score b a i * score b a j < 0
  · have cross : splitCost (Finset.univ.filter (fun l => 0 < score b a l)) i j = 1 := by
      rcases mul_neg_iff.mp h with h|h
      · simp [splitCost, h.1, h.2.le.not_gt]
      · simp [splitCost, h.2, h.1.le.not_gt]
    rw [cross, mul_one]
    refine (dbl_le hs hr _ _).trans ((mul_le_mul_of_nonneg_left
      (finite_lipschitz b ha i j) hs).trans ?_)
    rw [scale, mul_left_comm]
    by_cases hd : distance (b i) (b j) = 0
    · simp [hd]
    · rw [inv_mul_cancel₀ hd, mul_one]
  · rw [dbl, pool_zero hs (mul_nonneg hr hs) (not_lt.mp h),
      pool_zero hs (mul_nonneg hr hs) (by rw [mul_comm]; exact not_lt.mp h), add_zero]
    unfold splitCost
    split_ifs <;> norm_num

theorem all_tests (b : I → X → ℝ) {a : X → ℝ} (ha : ∀ x, |a x| ≤ 1)
    {R : ℝ} (hr : 0 ≤ R) :
    ∑ i, ∑ j, dbl (scale b i j) R (score b a i) (score b a j) ≤
      4 * (cap (Fintype.card I) : ℝ) := by
  classical
  refine (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum fun j _ =>
    cut_control b ha hr i j)).trans ?_
  simp_rw [← Finset.mul_sum]
  linarith [cut_le (Finset.univ.filter (fun l => 0 < score b a l))]

/-- Expected posterior variation in the two columns, before common scaling.
Each coordinate deviation includes both atoms of one column. -/
def variation (s R : ℝ) (u v : X → ℝ) : ℝ :=
  (∑ x, (dev s R (u x) (v x) + dev s R (v x) (u x))) / 2

theorem variation_eq (s : ℝ) {R : ℝ} (hr : 0 ≤ R) (u v : X → ℝ) :
    variation s R u v = 4*R/(1+R)*s*distance u v := by
  have step (x : X) : dev s R (u x) (v x) + dev s R (v x) (u x) =
      4*R/(1+R)*s*|u x-v x| := by
    rw [dev_eq hr, dev_eq hr, abs_sub_comm (v x)]
    ring
  simp only [variation, step, ← Finset.mul_sum, distance, mul_div_assoc]

theorem total_variation {b : I → X → ℝ} (hb : Function.Injective b)
    {R : ℝ} (hr : 0 ≤ R) :
    ∑ i, ∑ j, variation (scale b i j) R (b i) (b j) =
      edges (Fintype.card I) * (4*R/(1+R)) := by
  rw [← sum_offdiag]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [variation_eq _ hr, scale, mul_assoc]
  split
  · rename_i h
    subst j
    simp [distance]
  · rename_i h
    have hd : 0 < distance (b i) (b j) := by
      have hn := mt (@hb i j) h
      obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
      exact div_pos (Finset.sum_pos' (fun _ _ => abs_nonneg _)
        ⟨x, Finset.mem_univ _, abs_pos.mpr (sub_ne_zero.mpr hx)⟩) (by norm_num)
    rw [inv_mul_cancel₀ hd.ne', mul_one]

/-- Every ordered pair gets two private columns. The row bill includes
each occurrence of a belief in either position of a pair. -/
def bill (b : I → X → ℝ) (R : ℝ) (i : I) : ℝ :=
  ∑ j, (1+R)*(scale b i j + scale b j i)

omit [DecidableEq I] in
theorem fit_columns [Nonempty I] (b : I → X → ℝ) (m : I → ℝ)
    (hm : ∀ i, 0 < m i) {R : ℝ} (hr : 0 ≤ R) :
    ∃ e : ℝ, 0 < e ∧ ∀ i, e * bill b R i < m i := by
  have hn (i : I) : 0 < 1 + bill b R i :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ =>
      mul_nonneg (add_nonneg zero_le_one hr) (add_nonneg (scale_nonneg b i j) (scale_nonneg b j i)))
  let f := fun i => m i / (1 + bill b R i)
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have he : 0 < f j := div_pos (hm j) (hn _)
  refine ⟨f j,he,fun i => ?_⟩
  have hi := (le_div_iff₀ (hn i)).mp (show f j ≤ m i / (1+bill b R i) from hj i (Finset.mem_univ _))
  linarith

theorem cap_pos {n : ℕ} (hn : 2 ≤ n) : 0 < (cap n : ℝ) := by
  have h : 1 ≤ cap n := (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr (by nlinarith)
  exact_mod_cast h

/-- Counterexample to every smaller proposed coefficient. The same
columns work against every normalized test on the original state space. -/
theorem universal_lower [Nonempty I] {b : I → X → ℝ} (hb : Function.Injective b)
    (hn : 2 ≤ Fintype.card I) (m : I → ℝ) (hm : ∀ i, 0 < m i)
    {L : ℝ} (hl : 0 ≤ L) (h : L < factor (Fintype.card I)) :
    ∃ R e : ℝ, 1 ≤ R ∧ 0 < e ∧ (∀ i, e * bill b R i < m i) ∧
      ∀ a : X → ℝ, (∀ x, |a x| ≤ 1) →
        L * (e * ∑ i, ∑ j, dbl (scale b i j) R (score b a i) (score b a j)) <
        e * ∑ i, ∑ j, variation (scale b i j) R (b i) (b j) := by
  let M := edges (Fintype.card I)
  let C : ℝ := cap (Fintype.card I)
  have hc : 0 < M-L*C := sub_pos.mpr ((lt_div_iff₀ (cap_pos hn)).mp h)
  let R := max 1 ((L*C+1)/(M-L*C))
  have hr : 1 ≤ R := le_max_left _ _
  have hr' := zero_le_one.trans hr
  have ht := (div_le_iff₀ hc).mp (show (L*C+1)/(M-L*C) ≤ R from le_max_right _ _)
  obtain ⟨e,he,fit⟩ := fit_columns b m hm hr'
  refine ⟨R,e,hr,he,fit,fun a ha => ?_⟩
  rw [mul_left_comm L, total_variation hb hr']
  apply mul_lt_mul_of_pos_left _ he
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (all_tests b ha hr') hl) ?_
  change L * (4*C) < M * (4*R/(1+R))
  rw [← mul_div_assoc, lt_div_iff₀ (by linarith)]
  linarith

/-! A balanced menu attains the bound for pure posterior states. -/

def count (s : Finset I) (i j : I) :=
  ∑ f : Equiv.Perm I, splitCost s (f i) (f j)

omit [Fintype I] in
theorem two_points {i j u v : I} (h : i ≠ j) (h' : u ≠ v) :
    ∃ f : Equiv.Perm I, f i = u ∧ f j = v := by
  let g := Equiv.swap i u
  have hi : g i = u := Equiv.swap_apply_left _ _
  have hj : u ≠ g j := by rw [← hi]; exact g.injective.ne h
  refine ⟨Equiv.swap (g j) v * g, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, hi, Equiv.swap_apply_of_ne_of_ne hj h']
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

theorem symmetric_count (s : Finset I) {i j u v : I} (h : i ≠ j) (h' : u ≠ v) :
    count s i j = count s u v := by
  obtain ⟨g,hi,hj⟩ := two_points h h'
  unfold count
  rw [← Equiv.sum_comp (Equiv.mulRight g) (fun f : Equiv.Perm I => splitCost s (f i) (f j))]
  exact Finset.sum_congr rfl fun f _ => by
    change splitCost s (f (g i)) (f (g j)) = _
    rw [hi,hj]

theorem count_total (s : Finset I) :
    ∑ i, ∑ j, count s i j =
      (Fintype.card (Equiv.Perm I) : ℝ) * ∑ i, ∑ j, splitCost s i j := by
  unfold count
  simp_rw [show ∀ i, (∑ j, ∑ f : Equiv.Perm I, splitCost s (f i) (f j)) =
    ∑ f : Equiv.Perm I, ∑ j, splitCost s (f i) (f j) from fun i => Finset.sum_comm]
  rw [Finset.sum_comm]
  have h (f : Equiv.Perm I) : ∑ i, ∑ j, splitCost s (f i) (f j) =
      ∑ i, ∑ j, splitCost s i j := by
    simp_rw [fun i => Equiv.sum_comp f (splitCost s (f i))]
    exact Equiv.sum_comp f (fun i => ∑ j, splitCost s i j)
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem balance (s : Finset I) (hs : ∑ i, ∑ j, splitCost s i j = 2 * (cap (Fintype.card I) : ℝ))
    {i j : I} (h : i ≠ j) :
    edges (Fintype.card I) * count s i j =
      (Fintype.card (Equiv.Perm I) : ℝ) * (2 * (cap (Fintype.card I) : ℝ)) := by
  rw [← hs, ← count_total, ← sum_offdiag]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  split
  · rename_i hkl
    subst l
    unfold count
    symm
    exact Finset.sum_eq_zero fun f _ => by unfold splitCost; split_ifs <;> simp
  · exact symmetric_count s h (by assumption)

def atom (i : I) (x : I) : ℝ := if i=x then 1 else 0

theorem atom_distance (i j : I) :
    distance (atom i) (atom j) = if i = j then 0 else 1 := by
  split
  · rename_i h
    simp [distance, h]
  · rename_i h
    have f (x : I) : |atom i x - atom j x| = atom i x + atom j x := by
      unfold atom
      split_ifs <;> first | norm_num; done | grind
    simp only [distance, f, Finset.sum_add_distrib]
    norm_num [atom]

theorem atom_score (a : I → ℝ) (i : I) : score atom a i = a i := by
  simp [score, atom]

def signTest (s : Finset I) (f : Equiv.Perm I) (i : I) : ℝ :=
  if f i ∈ s then 1 else -1

omit [Fintype I] in
theorem margin_sign (s : Finset I) (f : Equiv.Perm I) (i j : I) :
    margin (signTest s f i) (signTest s f j) + margin (signTest s f j) (signTest s f i) =
    splitCost s (f i) (f j) := by
  unfold margin signTest splitCost
  split_ifs <;> norm_num

/- Mean posterior variation and test increase over a finite coarse observation. -/
variable {Z : Type*} [Fintype Z]

def charge (b : I → X → ℝ) (q : FiniteLaw Z) (r : Z → FiniteLaw I) :=
  ∑ z, q z * ∑ i, r z i * distance (b i) (fun x => ∑ j, r z j * b j x)

def increase (q : FiniteLaw Z) (r : Z → FiniteLaw I) (d : I → ℝ) :=
  ∑ z, q z * opposed (fun i => r z i * d i)

omit [DecidableEq I] in
theorem averaged {T : Type*} [Fintype T] (b : I → X → ℝ) (q : FiniteLaw Z) (r : Z → FiniteLaw I)
    (d : T → I → ℝ) (w : T → ℝ) (hw : ∀ t, 0 ≤ w t)
    (cover : ∀ i j, distance (b i) (b j) ≤ ∑ t, w t *
      (margin (d t i) (d t j) + margin (d t j) (d t i))) :
    charge b q r ≤ 2 * ∑ t, w t * increase q r (d t) := by
  refine (Finset.sum_le_sum (fun z _ =>
    mul_le_mul_of_nonneg_left (calibrated (r z) b d w hw cover) (q.nonneg z))).trans ?_
  simp_rw [mul_left_comm (q _) 2, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simp only [increase, Finset.mul_sum, mul_left_comm (q _) (w _)]
  exact le_of_eq Finset.sum_comm

theorem edge_nonneg (n : ℕ) : 0 ≤ edges n := by
  cases n
  · norm_num [edges]
  · simp only [edges, Nat.cast_add, Nat.cast_one]
    nlinarith [Nat.cast_nonneg (α := ℝ) (‹ℕ›)]

theorem balanced_cover (hn : 2 ≤ Fintype.card I) (s : Finset I)
    (hs : ∑ i, ∑ j, splitCost s i j = 2 * (cap (Fintype.card I) : ℝ)) (i j : I) :
    distance (atom i) (atom j) ≤ ∑ f : Equiv.Perm I,
      (factor (Fintype.card I) / (2 * Fintype.card (Equiv.Perm I))) *
       (margin (signTest s f i) (signTest s f j) + margin (signTest s f j) (signTest s f i)) := by
  simp_rw [margin_sign, ← Finset.mul_sum]
  rw [atom_distance]
  split
  · rename_i h
    subst j
    refine mul_nonneg (div_nonneg (div_nonneg (edge_nonneg _) (by positivity)) (by positivity)) ?_
    exact Finset.sum_nonneg fun _ _ => by unfold splitCost; split_ifs <;> norm_num
  · rename_i h
    have hc := cap_pos hn
    have hf : 0 < (Fintype.card (Equiv.Perm I) : ℝ) := by positivity
    unfold factor
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    change 1 ≤ _ * count s i j / _ / _
    rw [balance s hs h]
    apply le_of_eq
    field_simp

/-- On pure beliefs a menu of balanced cuts has the universal coefficient. -/
theorem simplex_upper (hn : 2 ≤ Fintype.card I) (q : FiniteLaw Z)
    (r : Z → FiniteLaw I) {t : ℝ}
    (ht : ∀ a : I → ℝ, (∀ i, |a i| ≤ 1) → increase q r (score atom a) ≤ t) :
    charge atom q r ≤ factor (Fintype.card I) * t := by
  obtain ⟨s,hs⟩ := balanced_exists I
  let w := factor (Fintype.card I) / (2 * Fintype.card (Equiv.Perm I))
  have hw : 0 ≤ w := div_nonneg (div_nonneg (edge_nonneg _) (by positivity)) (by positivity)
  have h (f : Equiv.Perm I) : increase q r (signTest s f) ≤ t := by
    have hd : score atom (signTest s f) = signTest s f := funext (atom_score _)
    rw [← hd]
    exact ht _ (fun i => by unfold signTest; split <;> norm_num)
  refine (averaged atom q r (signTest s) (fun _ => w) (fun _ => hw)
    (balanced_cover hn s hs)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun f _ =>
    mul_le_mul_of_nonneg_left (h f) hw)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have hf : 0 < (Fintype.card (Equiv.Perm I) : ℝ) := by positivity
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  apply le_of_eq
  unfold w
  field_simp

theorem atom_injective (I : Type*) [DecidableEq I] : Function.Injective (atom (I := I)) := by
  intro i j h
  have hx := congrFun h i
  simp [atom] at hx
  exact hx.symm

end
end FEP.GeometricCalibration
