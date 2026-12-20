import AuditBudget
import PosteriorThresholds

/-! Normalized tests for a bit. The unit of comparison is the largest
increase of optimal risk over the menu, so adding redundant tests is free. -/
namespace FEP.SharpCalibration
noncomputable section
open AuditBudget PosteriorThresholds JointRiskMargins

variable {n : ℕ} {p : Fin (n+1) → ℝ}

def weight (u v : ℝ) := max (u+v) (2-u-v)
def mid (u v x : ℝ) := (2*x-u-v) / weight u v
def delta (u v x : ℝ) := max (x-u) 0 - max (x-v) 0

theorem weight_one (u v : ℝ) : 1 ≤ weight u v := by
  unfold weight
  exact le_max_iff.mpr (by rcases le_total 1 (u+v) with h|h <;> [left;right] <;> linarith)

theorem normalized {u v x : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) : |mid u v x| ≤ 1 := by
  have hw := weight_one u v
  rw [mid, abs_div, abs_of_pos (by linarith : 0 < weight u v), div_le_iff₀ (by linarith)]
  have h₁ : u+v ≤ weight u v := le_max_left _ _
  have h₂ : 2-u-v ≤ weight u v := le_max_right _ _
  rcases hx with ⟨hx,hx'⟩
  exact abs_le.mpr (by constructor <;> linarith)

theorem telescope (hp : StrictMono p) (i : Fin (n+1)) :
    ∑ k : Fin n, delta (p k.castSucc) (p k.succ) (p i) = p i - p 0 := by
  let f := fun j => max (p i - p j) 0
  have h := (Fin.sum_univ_castSucc f).symm.trans (Fin.sum_univ_succ f)
  change ∑ k : Fin n, (f k.castSucc - f k.succ) = _
  have lo : f 0 = p i - p 0 := max_eq_left (sub_nonneg.mpr (hp.monotone (Fin.zero_le i)))
  have hi : f (Fin.last n) = 0 := max_eq_right (sub_nonpos.mpr (hp.monotone (Fin.le_last i)))
  rw [Finset.sum_sub_distrib]
  linarith

theorem across {u v x y : ℝ} (h : u ≤ v) (hx : v ≤ x) (hy : y ≤ u) :
    |delta u v x - delta u v y| ≤ weight u v *
       (margin (mid u v x) (mid u v y) + margin (mid u v y) (mid u v x)) := by
  have hw : 0 < weight u v := lt_of_lt_of_le zero_lt_one (weight_one u v)
  rw [delta, delta, max_eq_left (by linarith : 0 ≤ x-u), max_eq_left (by linarith : 0 ≤ x-v),
    max_eq_right (by linarith : y-u ≤ 0), max_eq_right (by linarith : y-v ≤ 0),
    abs_of_nonneg (by linarith)]
  have h₁ : v-u ≤ weight u v * margin (mid u v x) (mid u v y) := by
    rw [← div_le_iff₀' hw, margin]
    refine le_min (le_max_of_le_right ?_) (le_max_of_le_right ?_)
    · exact div_le_div_of_nonneg_right (by linarith) hw.le
    · rw [mid, ← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) hw.le
  have h₂ : 0 ≤ margin (mid u v y) (mid u v x) :=
    le_min (le_max_left _ _) (le_max_left _ _)
  rw [mul_add]
  linarith [mul_nonneg hw.le h₂]

theorem cover (hp : StrictMono p) (i j : Fin (n+1)) (k : Fin n) :
    |delta (p k.castSucc) (p k.succ) (p i) - delta (p k.castSucc) (p k.succ) (p j)| ≤
    weight (p k.castSucc) (p k.succ) *
    (margin (mid (p k.castSucc) (p k.succ) (p i)) (mid (p k.castSucc) (p k.succ) (p j)) +
     margin (mid (p k.castSucc) (p k.succ) (p j)) (mid (p k.castSucc) (p k.succ) (p i))) := by
  have h := hp.monotone (Fin.castSucc_lt_succ (i := k)).le
  have branch (l : Fin (n+1)) : p l ≤ p k.castSucc ∨ p k.succ ≤ p l :=
    (lt_or_ge l k.succ).imp (fun t => hp.monotone (Fin.le_castSucc_iff.mpr t)) (fun t => hp.monotone t)
  have hm (x y : ℝ) : 0 ≤ margin x y := le_min (le_max_left _ _) (le_max_left _ _)
  have nonneg := show 0 ≤ weight (p k.castSucc) (p k.succ) from
    zero_le_one.trans (weight_one _ _)
  rcases branch i with hi | hi <;> rcases branch j with hj | hj
  · have lo (x : ℝ) (hx : x ≤ p k.castSucc) : delta (p k.castSucc) (p k.succ) x = 0 := by
      rw [delta, max_eq_right (sub_nonpos.mpr hx), max_eq_right (sub_nonpos.mpr (hx.trans h)), sub_self]
    rw [lo _ hi, lo _ hj, sub_self, abs_zero]
    exact mul_nonneg nonneg (add_nonneg (hm _ _) (hm _ _))
  · rw [abs_sub_comm, add_comm]
    exact across h hj hi
  · exact across h hi hj
  · have high (x : ℝ) (hx : p k.succ ≤ x) :
        delta (p k.castSucc) (p k.succ) x = p k.succ - p k.castSucc := by
      rw [delta, max_eq_left (sub_nonneg.mpr (h.trans hx)), max_eq_left (sub_nonneg.mpr hx)]
      ring
    rw [high _ hi, high _ hj, sub_self, abs_zero]
    exact mul_nonneg nonneg (add_nonneg (hm _ _) (hm _ _))

def bit (x : ℝ) (i : Bool) := if i then x else 1-x

def test (p : Fin (n+1) → ℝ) (k : Fin n) (i : Fin (n+1)) :=
  mid (p k.castSucc) (p k.succ) (p i)

def W (p : Fin (n+1) → ℝ) (k : Fin n) := weight (p k.castSucc) (p k.succ)

theorem calibrated_bit (hp : StrictMono p) (r : FiniteLaw (Fin (n+1))) :
    (∑ i, r i * distance (bit (p i)) (fun x => ∑ j, r j * bit (p j) x)) ≤
    2 * ∑ k, W p k * opposed (fun i => r i * test p k i) := by
  refine calibrated r (fun i => bit (p i)) (test p) (W p)
    (fun k => zero_le_one.trans (weight_one _ _)) ?_
  intro i j
  have bd := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans (Finset.sum_le_sum fun k _ => cover hp i j k)
  rw [Finset.sum_sub_distrib, telescope hp i, telescope hp j, sub_sub_sub_cancel_right] at bd
  rw [distance, Fintype.sum_bool]
  simp only [bit, ite_true, Bool.false_eq_true, ite_false, sub_sub_sub_cancel_left, abs_sub_comm (p j)]
  convert bd using 1
  ring
  rfl

/-- Aggregate against an arbitrary finite coarse law. Null outputs drop out. -/
theorem sharp_upper {Z : Type*} [Fintype Z] (hp : StrictMono p)
    (q : FiniteLaw Z) (r : Z → FiniteLaw (Fin (n+1))) (t : ℝ)
    (ht : ∀ k, (∑ z, q z * opposed (fun i => r z i * test p k i)) ≤ t) :
    (∑ z, q z * ∑ i, r z i * distance (bit (p i))
      (fun x => ∑ j, r z j * bit (p j) x)) ≤ 2 * (∑ k, W p k) * t := by
  refine (Finset.sum_le_sum (fun z _ =>
    mul_le_mul_of_nonneg_left (calibrated_bit hp (r z)) (q.nonneg z))).trans ?_
  simp_rw [mul_left_comm (q _) 2, ← Finset.mul_sum]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simp_rw [Finset.mul_sum, mul_left_comm (q _) (W p _)]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (ht k) (zero_le_one.trans (weight_one _ _))

/-! The lower certificate is homogeneous. Divide all masses by the
same normalizer or multiply them by a sufficiently small epsilon. -/
def A (u v : ℝ) := if 1 ≤ u+v then v else 1-v
def B (u v : ℝ) := if 1 ≤ u+v then u else 1-u

theorem coeff_sum (u v : ℝ) : A u v + B u v = weight u v := by
  unfold A B weight
  split <;> [rw [max_eq_left (by linarith)];rw [max_eq_right (by linarith)]] <;> ring

theorem coeff_pos {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    0 ≤ A u v ∧ 0 ≤ B u v := by
  unfold A B
  split <;> constructor <;> linarith

def gap (a b x : ℝ) := affineGap (b-a) a x

theorem dual {u v a b : ℝ} (huv : u < v)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (h : gap a b u * gap a b v < 0) :
    A u v * |gap a b u| + B u v * |gap a b v| ≤ v-u := by
  have h₀ : |A u v * gap a b u - B u v * gap a b v| ≤ v-u := by
    unfold A B gap affineGap
    split
    · rw [show v * ((b-a)*u+a) - u * ((b-a)*v+a) = (v-u)*a by ring,
          abs_mul, abs_of_pos (sub_pos.mpr huv)]
      exact mul_le_of_le_one_right (sub_pos.mpr huv).le ha
    · rw [show (1-v) * ((b-a)*u+a) - (1-u) * ((b-a)*v+a) = -(v-u)*b by ring,
          abs_mul, abs_neg, abs_of_pos (sub_pos.mpr huv)]
      exact mul_le_of_le_one_right (sub_pos.mpr huv).le hb
  rcases mul_neg_iff.mp h with h|h
  · rw [abs_of_pos h.1, abs_of_neg h.2, mul_neg, ← sub_eq_add_neg]
    exact (le_abs_self _).trans h₀
  · rw [abs_of_neg h.1, abs_of_pos h.2, mul_neg, neg_add_eq_sub, ← neg_sub]
    exact (neg_le_abs _).trans h₀

/-- Pool rare and common atoms with signed cost differences x and y. -/
def pool (s t x y : ℝ) :=
  min (max 0 (s*x) + max 0 (t*y)) (max 0 (-(s*x)) + max 0 (-(t*y)))

theorem pool_small {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : ℝ) :
    pool s t x y ≤ s * |x| := by
  unfold pool
  rcases le_total y 0 with hy|hy
  · refine (min_le_left _ _).trans ?_
    rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos ht hy), add_zero]
    exact max_le (mul_nonneg hs (abs_nonneg x)) (mul_le_mul_of_nonneg_left (le_abs_self x) hs)
  · refine (min_le_right _ _).trans ?_
    rw [max_eq_left (neg_nonpos.mpr (mul_nonneg ht hy)), add_zero, ← mul_neg]
    exact max_le (mul_nonneg hs (abs_nonneg x)) (mul_le_mul_of_nonneg_left (neg_le_abs x) hs)

theorem pool_zero {s t x y : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : 0 ≤ x*y) :
    pool s t x y = 0 := by
  unfold pool
  rcases mul_nonneg_iff.mp h with h|h
  · rw [max_eq_left (neg_nonpos.mpr (mul_nonneg hs h.1)),
      max_eq_left (neg_nonpos.mpr (mul_nonneg ht h.2)), add_zero,
      min_eq_right (add_nonneg (le_max_left _ _) (le_max_left _ _))]
  · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos hs h.1),
      max_eq_left (mul_nonpos_of_nonneg_of_nonpos ht h.2), add_zero,
      min_eq_left (add_nonneg (le_max_left _ _) (le_max_left _ _))]

def pooled (u v a b R : ℝ) :=
  let s := A u v / (v-u)
  let t := B u v / (v-u)
  pool s (R*s) (gap a b u) (gap a b v) + pool t (R*t) (gap a b v) (gap a b u)

theorem pooled_zero {u v a b R : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hr : 0 ≤ R) (h : ¬gap a b u * gap a b v < 0) : pooled u v a b R = 0 := by
  have hs := div_nonneg (coeff_pos hu huv).1 (sub_pos.mpr huv).le
  have ht := div_nonneg (coeff_pos hu huv).2 (sub_pos.mpr huv).le
  dsimp only [pooled]
  rw [pool_zero hs (mul_nonneg hr hs) (not_lt.mp h), pool_zero ht (mul_nonneg hr ht)
    (by rw [mul_comm]; exact not_lt.mp h), add_zero]

theorem pooled_le {u v a b R : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hr : 0 ≤ R) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : pooled u v a b R ≤ 1 := by
  by_cases h : gap a b u * gap a b v < 0
  · have hs := div_nonneg (coeff_pos hu huv).1 (sub_pos.mpr huv).le
    have ht := div_nonneg (coeff_pos hu huv).2 (sub_pos.mpr huv).le
    dsimp only [pooled]
    refine (add_le_add (pool_small hs (mul_nonneg hr hs) _ _)
      (pool_small ht (mul_nonneg hr ht) _ _)).trans ?_
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ (sub_pos.mpr huv), one_mul]
    exact dual huv ha hb h
  · rw [pooled_zero hu huv hr h]
    exact zero_le_one

/-- The entire family of adversarial output pairs costs at most one
unit on any chosen binary test, even one designed after seeing them. -/
theorem simultaneous (hp : StrictMono p) (hbnd : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    {a b R : ℝ} (hr : 0 ≤ R) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    (∑ k : Fin n, pooled (p k.castSucc) (p k.succ) a b R) ≤ 1 := by
  let H := fun k : Fin n => gap a b (p k.castSucc) * gap a b (p k.succ) < 0
  have z (k : Fin n) (hk : ¬ H k) : pooled (p k.castSucc) (p k.succ) a b R = 0 :=
    pooled_zero (hbnd _).1 (hp Fin.castSucc_lt_succ) hr hk
  have mono (i j : Fin n) (h : i < j) (hi : H i) : ¬H j :=
    single_crossing (hp.monotone Fin.castSucc_lt_succ.le)
      (hp.monotone (Fin.succ_le_castSucc_iff.mpr h))
      (hp.monotone Fin.castSucc_lt_succ.le) hi
  by_cases hex : ∃ k, H k
  · obtain ⟨k,hk⟩ := hex
    rw [Finset.sum_eq_single k]
    · exact pooled_le (hbnd _).1 (hp Fin.castSucc_lt_succ) hr ha hb
    · intro i _ h
      apply z
      intro hi
      exact (lt_or_gt_of_ne h).elim (fun h' => mono i k h' hi hk) (fun h' => mono k i h' hk hi)
    · simp
  · rw [Finset.sum_eq_zero (fun k _ => z k (fun hk => hex ⟨k,hk⟩))]
    exact zero_le_one

/-- Joint mass times posterior deviation from the mean in one column.
The weights are s and R*s, including the case of an empty column. -/
def dev (s R x y : ℝ) := s * |x - (x+R*y)/(1+R)| + R*s * |y - (x+R*y)/(1+R)|

theorem dev_eq {R : ℝ} (hr : 0 ≤ R) (s x y : ℝ) :
    dev s R x y = 2*R/(1+R)*s*|x-y| := by
  have h : 0 < 1+R := by linarith
  unfold dev
  rw [show x - (x+R*y)/(1+R) = R*(x-y)/(1+R) by field_simp; ring,
      show y - (x+R*y)/(1+R) = (y-x)/(1+R) by field_simp; ring,
      abs_div, abs_div, abs_mul, abs_of_pos h, abs_of_nonneg hr, abs_sub_comm y]
  ring

def pairDev (u v R : ℝ) :=
  dev (A u v / (v-u)) R u v + dev (B u v / (v-u)) R v u

theorem pairDev_eq {u v R : ℝ} (hr : 0 ≤ R) (h : u < v) :
    pairDev u v R = 2*R/(1+R)*weight u v := by
  have hd : 0 < v-u := sub_pos.mpr h
  rw [pairDev, dev_eq hr, dev_eq hr, abs_sub_comm u v, abs_of_pos hd, ← coeff_sum]
  field_simp

theorem certificate (hp : StrictMono p) {R : ℝ} (hr : 0 ≤ R) :
    (∑ k : Fin n, pairDev (p k.castSucc) (p k.succ) R) = 2*R/(1+R)*(∑ k, W p k) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => pairDev_eq hr (hp Fin.castSucc_lt_succ)

theorem approach (hp : StrictMono p) (L : ℝ) (hL : L < 2 * ∑ k, W p k) :
    ∃ R : ℝ, 1 ≤ R ∧ L < ∑ k : Fin n, pairDev (p k.castSucc) (p k.succ) R := by
  let R := max 1 ((L+1)/(2 * ∑ k, W p k - L))
  have hr : 1 ≤ R := le_max_left _ _
  have hd := (div_le_iff₀ (sub_pos.mpr hL)).mp
    (show (L+1)/(2 * ∑ k, W p k - L) ≤ R from le_max_right _ _)
  refine ⟨R, hr, ?_⟩
  rw [certificate hp (zero_le_one.trans hr), div_mul_eq_mul_div, lt_div_iff₀ (by linarith)]
  linarith


/-- Row mass used by the paired columns before applying the common scale. -/
def used (p : Fin (n+1) → ℝ) (R : ℝ) (i : Fin (n+1)) :=
  ∑ k : Fin n,
    let u := p k.castSucc
    let v := p k.succ
    let s := A u v / (v-u)
    let t := B u v / (v-u)
    (if i = k.castSucc then s + R*t else 0) + (if i = k.succ then t + R*s else 0)

theorem used_nonneg (hp : StrictMono p) (hbnd : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    {R : ℝ} (hr : 0 ≤ R) (i : Fin (n+1)) : 0 ≤ used p R i := by
  apply Finset.sum_nonneg
  intro k _
  have hg := hp (Fin.castSucc_lt_succ (i := k))
  have h := coeff_pos (hbnd _).1 hg
  have hs := div_nonneg h.1 (sub_pos.mpr hg).le
  have ht := div_nonneg h.2 (sub_pos.mpr hg).le
  dsimp only
  exact add_nonneg (ite_nonneg (add_nonneg hs (mul_nonneg hr ht)) le_rfl)
    (ite_nonneg (add_nonneg ht (mul_nonneg hr hs)) le_rfl)

/-- For any prescribed positive report masses, one scale fits all rows.
The residual of each row goes to an output private to that report. -/
theorem fits (m f : Fin (n+1) → ℝ) (hm : ∀ i, 0 < m i) (hf : ∀ i, 0 ≤ f i) :
    ∃ e : ℝ, 0 < e ∧ ∀ i, e * f i < m i := by
  let ratio := fun i => m i / (1 + f i)
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ ratio Finset.univ_nonempty
  have he : 0 < ratio j := div_pos (hm j) (add_pos_of_pos_of_nonneg zero_lt_one (hf j))
  refine ⟨ratio j, he, fun i => ?_⟩
  have hi := (le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (hf i))).mp
    (show ratio j ≤ m i / (1+f i) from hj i (Finset.mem_univ _))
  linarith

theorem sharp_lower (hp : StrictMono p) (hbnd : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (m : Fin (n+1) → ℝ) (hm : ∀ i, 0 < m i)
    {L : ℝ} (hl : 0 ≤ L) (hL : L < 2 * ∑ k, W p k) :
    ∃ R e : ℝ, 1 ≤ R ∧ 0 < e ∧ (∀ i, e * used p R i < m i) ∧
      ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 →
        L * (e * ∑ k : Fin n, pooled (p k.castSucc) (p k.succ) a b R) <
        e * ∑ k : Fin n, pairDev (p k.castSucc) (p k.succ) R := by
  obtain ⟨R,hr,hdev⟩ := approach hp L hL
  have hr' := zero_le_one.trans hr
  obtain ⟨e,he,hrows⟩ := fits m (used p R) hm (used_nonneg hp hbnd hr')
  refine ⟨R,e,hr,he,hrows,fun a b ha hb => ?_⟩
  rw [mul_left_comm L]
  exact mul_lt_mul_of_pos_left (lt_of_le_of_lt
    (mul_le_of_le_one_right hl (simultaneous hp hbnd hr' ha hb)) hdev) he

end
end FEP.SharpCalibration
