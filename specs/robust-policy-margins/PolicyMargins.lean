import FepSketches.finite_markov_dynamics
import FepSketches.variational_duality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Robust policy comparisons under a shared finite law

Both losses are fixed as the law changes. The range of their difference
controls the comparison. Unequal weighting of the two policies would require
a different argument.
-/

namespace PolicyMargins

open FEP FEP.FiniteMarkovDynamics FEP.VariationalDuality Finset

variable {S : Type*} [Fintype S] {low high r : ℝ}

/-- Upper bound on the loss of score from a signed mass decrease. -/
private noncomputable def cap (low high x : ℝ) : ℝ :=
  ((high + low) / 2) * x + ((high - low) / 2) * |x|

private theorem cell_le {v : ℝ} (hv : v ∈ Set.Icc low high) (x : ℝ) :
    x * v ≤ cap low high x := by
  unfold cap
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
    linarith [mul_le_mul_of_nonneg_left hv.2 h]
  · rw [abs_of_nonpos h]
    linarith [mul_le_mul_of_nonpos_left hv.1 h]

private theorem cell_eq_iff (v x : ℝ) :
    x * v = cap low high x ↔ (0 < x → v = high) ∧ (x < 0 → v = low) := by
  unfold cap
  rcases lt_trichotomy 0 x with h | h | h
  · rw [abs_of_pos h, show (high + low) / 2 * x + (high - low) / 2 * x = x * high by ring]
    simp [h, not_lt_of_ge h.le, h.ne']
  · subst x
    simp
  · rw [abs_of_neg h,
        show (high + low) / 2 * x + (high - low) / 2 * -x = x * low by ring]
    simp [h, not_lt_of_ge h.le, h.ne]

private theorem drop_sum (p q : FiniteLaw S) (d : S → ℝ) :
    expectation p d - expectation q d = ∑ s, (p s - q s) * d s := by
  simp only [expectation, sub_mul, sum_sub_distrib]

private theorem cap_sum (p q : FiniteLaw S) :
    ∑ s, cap low high (p s - q s) = (high - low) * totalVariation p q := by
  unfold cap totalVariation
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, p.sum_one, q.sum_one]
  ring

private theorem drop_le (p q : FiniteLaw S) (d : S → ℝ)
    (hd : ∀ s, d s ∈ Set.Icc low high) :
    expectation p d - expectation q d ≤ (high - low) * totalVariation p q := by
  rw [drop_sum, ← cap_sum]
  exact sum_le_sum fun s _ ↦ cell_le (hd s) _

/-- Equality in the downward bound forces every donor to have maximal score
and every receiver to have minimal score. Unchanged cells are unrestricted. -/
theorem drop_eq_iff (p q : FiniteLaw S) (d : S → ℝ)
    (hd : ∀ s, d s ∈ Set.Icc low high) :
    expectation p d - expectation q d = (high - low) * totalVariation p q ↔
      ∀ s, (q s < p s → d s = high) ∧ (p s < q s → d s = low) := by
  have h : ∀ s ∈ univ, (p s - q s) * d s ≤ cap low high (p s - q s) :=
    fun s _ ↦ cell_le (hd s) _
  rw [drop_sum, ← cap_sum, sum_eq_sum_iff_of_le h]
  simp only [mem_univ, forall_true_left, cell_eq_iff, sub_pos, sub_neg]

/-- Half the L1 distance multiplied by the score range bounds the score change. -/
theorem score_bound (p q : FiniteLaw S) (d : S → ℝ)
    (hd : ∀ s, d s ∈ Set.Icc low high) :
    |expectation q d - expectation p d| ≤ (high - low) * totalVariation p q := by
  have htv : totalVariation q p = totalVariation p q := by
    unfold totalVariation
    exact congrArg _ (sum_congr rfl fun _ _ ↦ abs_sub_comm _ _)
  apply abs_le.mpr
  constructor
  · linarith [drop_le p q d hd]
  · rw [← htv]
    exact drop_le q p d hd

private theorem expected_gap (p : FiniteLaw S) (A B : S → ℝ) :
    expectation p (fun s ↦ B s - A s) = expectation p B - expectation p A := by
  simp only [expectation, mul_sub, sum_sub_distrib]

/-- Smaller expected loss wins. Only the range of B minus A enters the margin. -/
theorem ranking_stable (p q : FiniteLaw S) (A B : S → ℝ)
    (hd : ∀ s, B s - A s ∈ Set.Icc low high)
    (hgap : (high - low) * totalVariation p q < expectation p B - expectation p A) :
    expectation q A < expectation q B := by
  have h := drop_le p q (fun s ↦ B s - A s) hd
  rw [expected_gap, expected_gap] at h
  linarith

/-- Move mass from a to b. Nonnegativity at the donor is the only capacity
condition. The new law has the exact distance and score drop claimed. -/
theorem sharp_transfer (p : FiniteLaw S) (d : S → ℝ) (a b : S) (hab : a ≠ b)
    (hr : 0 ≤ r) (ha : r ≤ p a) :
    ∃ q : FiniteLaw S, totalVariation p q = r ∧
      expectation p d - expectation q d = (d a - d b) * r ∧
      q a = p a - r ∧ q b = p b + r ∧ ∀ s, s ≠ a → s ≠ b → q s = p s := by
  classical
  let u (c s : S) := if s = c then r else 0
  have hu (c : S) : ∑ s, u c s = r := by simp [u]
  let q : FiniteLaw S := {
    mass := fun s ↦ p s - u a s + u b s
    nonneg := by
      intro s
      apply add_nonneg
      · apply sub_nonneg.mpr
        by_cases h : s = a
        · subst s
          simpa [u] using ha
        · simpa [u, h] using p.nonneg s
      · exact ite_nonneg hr le_rfl
    sum_one := by rw [sum_add_distrib, sum_sub_distrib, p.sum_one, hu, hu, sub_add_cancel] }
  have hsub (s : S) : p s - q s = u a s - u b s := by
    change p s - (p s - u a s + u b s) = _
    ring
  have habs (s : S) : |p s - q s| = u a s + u b s := by
    rw [hsub]
    by_cases h : s = a
    · subst s
      simp [u, hab, abs_of_nonneg hr]
    · by_cases h' : s = b
      · subst s
        simp [u, hab.symm, abs_of_nonneg hr]
      · simp [u, h, h']
  refine ⟨q, ?_, ?_, ?_, ?_, ?_⟩
  · unfold totalVariation
    simp_rw [habs]
    rw [sum_add_distrib, hu, hu]
    ring
  · rw [drop_sum]
    simp_rw [hsub, sub_mul, sum_sub_distrib]
    simp [u, ite_mul]
    ring
  · simp [q, u, hab]
  · simp [q, u, hab.symm]
  · intro s h h'
    simp [q, u, h, h']

/-- Exact worst-case gap on a closed ball whenever a maximum-gap state
has enough mass to pay for the full radius and a distinct minimum exists. -/
theorem worst_gap (p : FiniteLaw S) (A B : S → ℝ)
    (hd : ∀ s, B s - A s ∈ Set.Icc low high)
    (a b : S) (hab : a ≠ b) (hmax : B a - A a = high) (hmin : B b - A b = low)
    (hr : 0 ≤ r) (ha : r ≤ p a) :
    IsLeast {z : ℝ | ∃ q : FiniteLaw S, totalVariation p q ≤ r ∧
      z = expectation q B - expectation q A}
      (expectation p B - expectation p A - (high - low) * r) := by
  constructor
  · obtain ⟨q, htv, hdrop, _⟩ := sharp_transfer p (fun s ↦ B s - A s) a b hab hr ha
    refine ⟨q, htv.le, ?_⟩
    rw [expected_gap, expected_gap, hmax, hmin] at hdrop
    linarith
  · rintro z ⟨q, hq, rfl⟩
    have hw : 0 ≤ high - low := sub_nonneg.mpr ((hd a).1.trans (hd a).2)
    have h := (drop_le p q (fun s ↦ B s - A s) hd).trans (mul_le_mul_of_nonneg_left hq hw)
    rw [expected_gap, expected_gap] at h
    linarith

/-- The strict margin is necessary and sufficient in the same capacity regime. -/
theorem robust_iff (p : FiniteLaw S) (A B : S → ℝ)
    (hd : ∀ s, B s - A s ∈ Set.Icc low high)
    (a b : S) (hab : a ≠ b) (hmax : B a - A a = high) (hmin : B b - A b = low)
    (hr : 0 ≤ r) (ha : r ≤ p a) :
    (∀ q : FiniteLaw S, totalVariation p q ≤ r → expectation q A < expectation q B) ↔
      (high - low) * r < expectation p B - expectation p A := by
  have h := worst_gap p A B hd a b hab hmax hmin hr ha
  constructor
  · intro hall
    obtain ⟨q, htv, heq⟩ := h.1
    linarith [hall q htv]
  · intro hgap q htv
    have hle := h.2 (show expectation q B - expectation q A ∈ _ from ⟨q, htv, rfl⟩)
    linarith

/-- A deterministic initial state gives a strict winner. Moving half its
mass produces a tie at exactly the nominal gap divided by the score range. -/
theorem tie_example :
    let p := FiniteLaw.pointMass true
    let q := FiniteLaw.uniform (α := Bool)
    let A : Bool → ℝ := fun s ↦ if s then 0 else 1
    let B : Bool → ℝ := fun s ↦ if s then 1 else 0
    (∀ s, B s - A s ∈ Set.Icc (-1 : ℝ) 1) ∧
    totalVariation p q = 1 / 2 ∧
    expectation p B - expectation p A = 1 ∧
    expectation p B - expectation p A = (1 - (-1)) * totalVariation p q ∧
    expectation q A = expectation q B := by
  dsimp only
  constructor
  · intro s
    cases s <;> norm_num
  · norm_num [expectation, totalVariation, FiniteLaw.pointMass, FiniteLaw.uniform,
      Fintype.sum_bool]

/-- Capping the score before evaluating the nominal expectation gives a
bound even when the radius exceeds the mass on its maximizers. -/
theorem clipped_bound (p q : FiniteLaw S) (d : S → ℝ) (c : ℝ)
    (hd : ∀ s, low ≤ d s) (hc : low ≤ c) (hq : totalVariation p q ≤ r) :
    expectation p (fun s ↦ min (d s) c) - (c - low) * r ≤ expectation q d := by
  have h := drop_le p q (fun s ↦ min (d s) c)
    (fun s ↦ show min (d s) c ∈ Set.Icc low c from ⟨le_min (hd s) hc, min_le_right _ _⟩)
  have hmin : expectation q (fun s ↦ min (d s) c) ≤ expectation q d :=
    sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (min_le_left _ _) (q.nonneg s)
  linarith [mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hc)]

/-- If the threshold cuts through the upper r mass, remove everything above it
and the appropriate fraction of every tie. Deposit the removed mass at a
minimizer. This realizes the clipped bound even for tied scores and sparse laws. -/
theorem quantile_minimum (p : FiniteLaw S) (d : S → ℝ) (c : ℝ)
    (hd : ∀ s, low ≤ d s) (b : S) (hb : d b = low) (hc : low ≤ c)
    (hlo : (∑ s, if c < d s then p s else 0) ≤ r)
    (hhi : r ≤ (∑ s, if c < d s then p s else 0) +
      (∑ s, if d s = c then p s else 0)) :
    IsLeast {z : ℝ | ∃ q : FiniteLaw S, totalVariation p q ≤ r ∧ z = expectation q d}
      (expectation p (fun s ↦ min (d s) c) - (c - low) * r) := by
  classical
  constructor
  swap
  · rintro _ ⟨q, hq, rfl⟩
    exact clipped_bound p q d c hd hc hq
  let u (s : S) := if c < d s then p s else 0
  let v (s : S) := if d s = c then p s else 0
  let U := ∑ s, u s
  let V := ∑ s, v s
  change U ≤ r at hlo
  change r ≤ U + V at hhi
  obtain ⟨t, ht, ht', htV⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ U + t * V = r := by
    by_cases hV : V = 0
    · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
    · have hpos : 0 < V := lt_of_le_of_ne (by linarith) (Ne.symm hV)
      exact ⟨(r - U) / V, div_nonneg (sub_nonneg.mpr hlo) hpos.le,
        (div_le_iff₀ hpos).mpr (by linarith), by rw [div_mul_cancel₀ _ hV]; ring⟩
  let m (s : S) := u s + t * v s
  have hm : ∑ s, m s = r := by
    unfold m
    rw [sum_add_distrib, ← mul_sum]
    exact htV
  have hcell (s : S) : 0 ≤ m s ∧ m s ≤ p s ∧
      (p s - m s) * d s = p s * min (d s) c - m s * c := by
    rcases lt_trichotomy (d s) c with h | h | h
    · simp [m, u, v, h.ne, not_lt_of_ge h.le, min_eq_left h.le, p.nonneg s]
    · simp only [m, u, v, h, lt_self_iff_false, ↓reduceIte, zero_add, min_self]
      exact ⟨mul_nonneg ht (p.nonneg s), mul_le_of_le_one_left (p.nonneg s) ht', sub_mul _ _ _⟩
    · simp [m, u, v, h.ne', h, min_eq_right h.le, p.nonneg s]
  have hr : 0 ≤ r := hm ▸ sum_nonneg (fun s _ ↦ (hcell s).1)
  let w (s : S) := if s = b then r else 0
  have hw : ∑ s, w s = r := by simp [w]
  let q : FiniteLaw S := {
    mass := fun s ↦ p s - m s + w s
    nonneg := fun s ↦ add_nonneg (sub_nonneg.mpr (hcell s).2.1) (ite_nonneg hr le_rfl)
    sum_one := by rw [sum_add_distrib, sum_sub_distrib, p.sum_one, hm, hw, sub_add_cancel] }
  refine ⟨q, ?_, ?_⟩
  · have hsum : (∑ s, |p s - q s|) ≤ ∑ s, (m s + w s) := by
      apply sum_le_sum
      intro s _
      change |p s - (p s - m s + w s)| ≤ _
      have hn : 0 ≤ w s := ite_nonneg hr le_rfl
      exact abs_le.mpr ⟨by linarith [(hcell s).1], by linarith⟩
    rw [sum_add_distrib, hm, hw] at hsum
    unfold totalVariation
    linarith
  · have hq (s : S) : q s * d s =
        p s * min (d s) c - m s * c + w s * d s := by
      change (p s - m s + w s) * d s = _
      rw [add_mul, (hcell s).2.2]
    unfold expectation
    simp_rw [hq]
    rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, hm]
    have hwd : ∑ s, w s * d s = r * low := by simp [w, ite_mul, hb]
    rw [hwd]
    ring

/-- A score level always brackets the requested upper-tail probability,
including both endpoints of the unit interval. -/
theorem threshold_exists (p : FiniteLaw S) (d : S → ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ a : S, (∑ s, if d a < d s then p s else 0) ≤ r ∧
      r ≤ (∑ s, if d a < d s then p s else 0) +
        (∑ s, if d s = d a then p s else 0) := by
  classical
  have hne : (univ : Finset S).Nonempty := by
    by_contra h
    have hsum := p.sum_one
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hsum
    exact zero_ne_one hsum
  obtain ⟨b, _, hb⟩ := exists_min_image univ d hne
  let tail (x : S) := ∑ s, if d x ≤ d s then p s else 0
  let good := univ.filter fun x ↦ r ≤ tail x
  have hfull : tail b = 1 := by
    unfold tail
    simp only [ite_eq_left (hb _ (mem_univ _)), p.sum_one]
  have hgood : b ∈ good := mem_filter.mpr ⟨mem_univ _, hr.2.trans_eq hfull.symm⟩
  obtain ⟨a, ha, hmax⟩ := exists_max_image good d ⟨b, hgood⟩
  refine ⟨a, ?_, ?_⟩
  · by_cases h : (univ.filter fun s ↦ d a < d s).Nonempty
    · obtain ⟨x, hx, hmin⟩ := exists_min_image _ d h
      have hx' := (mem_filter.mp hx).2
      have hlt : tail x < r := by
        by_contra! hge
        exact hx'.not_ge (hmax x (mem_filter.mpr ⟨mem_univ _, hge⟩))
      apply le_trans _ hlt.le
      apply sum_le_sum
      intro s hs
      by_cases hsa : d a < d s
      · rw [ite_eq_left hsa, ite_eq_left (hmin s (mem_filter.mpr ⟨hs, hsa⟩))]
      · rw [ite_eq_right hsa]
        exact ite_nonneg (p.nonneg s) le_rfl
    · apply le_trans _ hr.1
      apply le_of_eq
      apply sum_eq_zero
      intro s hs
      exact ite_eq_right fun hsa ↦ h ⟨s, mem_filter.mpr ⟨hs, hsa⟩⟩
  · apply le_trans (mem_filter.mp ha).2
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro s _
    rcases lt_trichotomy (d a) (d s) with h | h | h
    · simp [h, h.le, h.ne']
    · simp [h]
    · simp [h.ne, not_le.mpr h, not_lt.mpr h.le]

/-- The minimum over the TV ball equals the maximum clipped lower bound.
Both extrema and a minimizing state exist without support assumptions. -/
theorem clipped_duality (p : FiniteLaw S) (d : S → ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ b : S, ∃ z : ℝ, IsLeast (Set.range d) (d b) ∧
      IsLeast {v : ℝ | ∃ q : FiniteLaw S, totalVariation p q ≤ r ∧ v = expectation q d} z ∧
      IsGreatest {v : ℝ | ∃ c : ℝ, d b ≤ c ∧
        v = expectation p (fun s ↦ min (d s) c) - (c - d b) * r} z := by
  obtain ⟨a, hlo, hhi⟩ := threshold_exists p d hr
  obtain ⟨b, _, hb⟩ := exists_min_image univ d ⟨a, mem_univ a⟩
  have hd (s : S) := hb s (mem_univ s)
  have h := quantile_minimum p d (d a) hd b rfl (hd a) hlo hhi
  refine ⟨b, _, ⟨⟨b, rfl⟩, ?_⟩, h, ⟨d a, hd a, rfl⟩, ?_⟩
  · rintro _ ⟨s, rfl⟩
    exact hd s
  · rintro _ ⟨c, hc, rfl⟩
    obtain ⟨q, hq, heq⟩ := h.1
    exact (clipped_bound p q d c hd hc hq).trans_eq heq.symm

#print axioms drop_eq_iff
#print axioms score_bound
#print axioms ranking_stable
#print axioms sharp_transfer
#print axioms worst_gap
#print axioms robust_iff
#print axioms tie_example
#print axioms clipped_bound
#print axioms quantile_minimum
#print axioms threshold_exists
#print axioms clipped_duality

end PolicyMargins
