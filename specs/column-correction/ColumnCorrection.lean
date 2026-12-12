import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators

/-!
# Uniform correction of a finite column

All bounds are pointwise. The input is a displayed column, with no assumption
that an unobserved source law exists. The finite set selects adjustable entries.
-/

namespace ColumnCorrection

variable {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {s : Finset ι} {p q : ι → K} {ε : K}

/-- Signed change per adjustable coordinate under equal redistribution. -/
def shift (s : Finset ι) (p : ι → K) : K :=
  (1 - ∑ i ∈ s, p i) / (s.card : K)

/-- A uniform cell bound limits the mass error by the number of cells times that bound. -/
theorem mass_bound (hq : ∑ i ∈ s, q i = 1) (h : ∀ i ∈ s, |q i - p i| ≤ ε) :
    |1 - ∑ i ∈ s, p i| ≤ (s.card : K) * ε := by
  calc
    |1 - ∑ i ∈ s, p i| = |∑ i ∈ s, (q i - p i)| := by
      rw [Finset.sum_sub_distrib, hq]
    _ ≤ ∑ i ∈ s, |q i - p i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, ε := Finset.sum_le_sum h
    _ = (s.card : K) * ε := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The absolute common shift is a lower bound on every feasible radius. -/
theorem radius_bound (hs : s.Nonempty) (hq : ∑ i ∈ s, q i = 1)
    (h : ∀ i ∈ s, |q i - p i| ≤ ε) : |shift s p| ≤ ε := by
  have hn : (0 : K) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  rw [shift, abs_div, abs_of_pos hn, div_le_iff₀ hn, mul_comm]
  exact mass_bound hq h

private theorem sum_shift (hs : s.Nonempty) (p : ι → K) :
    ∑ _i ∈ s, shift s p = 1 - ∑ i ∈ s, p i := by
  have hn : (0 : K) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  rw [Finset.sum_const, nsmul_eq_mul, shift, mul_div_cancel₀ _ hn.ne']

/-- The common change restores unit mass. Nonnegativity is a separate condition. -/
theorem shifted_sum (hs : s.Nonempty) (p : ι → K) :
    ∑ i ∈ s, (p i + shift s p) = 1 := by
  rw [Finset.sum_add_distrib, sum_shift hs, add_sub_cancel]

/-- If the bound is attained, every signed change must equal the mean change. -/
theorem unique_at_bound (hs : s.Nonempty) (hq : ∑ i ∈ s, q i = 1)
    (h : ∀ i ∈ s, |q i - p i| ≤ |shift s p|) :
    ∀ i ∈ s, q i = p i + shift s p := by
  have heq : ∑ i ∈ s, (q i - p i) = ∑ _i ∈ s, shift s p := by
    rw [Finset.sum_sub_distrib, hq, sum_shift hs]
  intro i hi
  apply sub_eq_iff_eq_add'.mp
  rcases le_total 0 (shift s p) with hpos | hneg
  · have upper : ∀ j ∈ s, q j - p j ≤ shift s p := by
      intro j hj
      exact (le_abs_self _).trans ((h j hj).trans_eq (abs_of_nonneg hpos))
    exact (Finset.sum_eq_sum_iff_of_le upper).mp heq i hi
  · have lower : ∀ j ∈ s, shift s p ≤ q j - p j := by
      intro j hj
      have hj' := (abs_le.mp (h j hj)).1
      rwa [abs_of_nonpos hneg, neg_neg] at hj'
    exact ((Finset.sum_eq_sum_iff_of_le lower).mp heq.symm i hi).symm

/-- The lower bound is feasible in the simplex exactly when no shifted cell is negative. -/
theorem attainable_iff (hs : s.Nonempty) :
    (∃ q : ι → K, (∑ i ∈ s, q i = 1) ∧ (∀ i ∈ s, 0 ≤ q i) ∧
      ∀ i ∈ s, |q i - p i| ≤ |shift s p|) ↔
      ∀ i ∈ s, 0 ≤ p i + shift s p := by
  constructor
  · rintro ⟨q, hq, hpos, h⟩ i hi
    rw [← unique_at_bound hs hq h i hi]
    exact hpos i hi
  · intro hpos
    refine ⟨fun i ↦ p i + shift s p, shifted_sum hs p, hpos, ?_⟩
    intro i _
    rw [add_sub_cancel_left]

section PrescribedZeros

variable [Fintype ι]

/-- A genuine probability column on the whole index type, zero off the active set. -/
def LawOn (s : Finset ι) (q : ι → K) : Prop :=
  (∑ i, q i = 1) ∧ (∀ i, 0 ≤ q i) ∧ ∀ i ∉ s, q i = 0

omit [IsStrictOrderedRing K] in
private theorem active_sum (hq : LawOn s q) : ∑ i ∈ s, q i = 1 :=
  (Finset.sum_subset (Finset.subset_univ s) (fun i _ hi ↦ hq.2.2 i hi)).trans hq.1

/-- With prescribed zeros, only adjustable cells count toward the denominator. -/
theorem supported_bound (hs : s.Nonempty) (hq : LawOn s q)
    (h : ∀ i, |q i - p i| ≤ ε) : |shift s p| ≤ ε :=
  radius_bound hs (active_sum hq) fun i _ ↦ h i

/-- The common shift gives the unique optimizer on an arbitrary prescribed support.
Use the whole index set for unrestricted columns. Use the nonzero inputs to
preserve every original zero, assuming the resulting active cells are nonnegative. -/
theorem supported_minimax (hs : s.Nonempty) (hp : ∀ i ∉ s, p i = 0)
    (hpos : ∀ i ∈ s, 0 ≤ p i + shift s p) :
    ∃! q : ι → K, LawOn s q ∧ ∀ i, |q i - p i| ≤ |shift s p| := by
  classical
  let z : ι → K := fun i ↦ if i ∈ s then p i + shift s p else 0
  have hout : ∀ i ∉ s, z i = 0 := fun i hi ↦ ite_eq_right hi
  have hin : ∀ i ∈ s, z i = p i + shift s p := fun i hi ↦ ite_eq_left hi
  have hmass : ∑ i, z i = 1 := by
    rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi ↦ hout i hi)]
    exact (Finset.sum_congr rfl hin).trans (shifted_sum hs p)
  have hnonneg : ∀ i, 0 ≤ z i := by
    intro i
    by_cases hi : i ∈ s
    · rw [hin i hi]
      exact hpos i hi
    · rw [hout i hi]
  refine ⟨z, ⟨⟨hmass, hnonneg, hout⟩, ?_⟩, ?_⟩
  · intro i
    by_cases hi : i ∈ s
    · rw [hin i hi, add_sub_cancel_left]
    · rw [hout i hi, hp i hi, sub_self, abs_zero]
      exact abs_nonneg _
  · rintro q ⟨hq, h⟩
    funext i
    by_cases hi : i ∈ s
    · rw [hin i hi]
      exact unique_at_bound hs (active_sum hq) (fun j _ ↦ h j) i hi
    · rw [hout i hi, hq.2.2 i hi]

end PrescribedZeros

section Excess

/-- Mean surplus on a candidate subset of the adjustable cells. -/
def excess (p : ι → K) (t : Finset ι) : K :=
  ((∑ i ∈ t, p i) - 1) / (t.card : K)

/-- Every subset carries at most unit mass after a probability correction.
A nearly full subset can force a stronger bound than the whole column. -/
theorem excess_bound {t : Finset ι} (ht : t.Nonempty) (hts : t ⊆ s)
    (h1 : ∑ i ∈ s, q i = 1) (hn : ∀ i ∈ s, 0 ≤ q i)
    (h : ∀ i ∈ s, |q i - p i| ≤ ε) : excess p t ≤ ε := by
  have hc : (0 : K) < t.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ht)
  rw [excess, div_le_iff₀ hc, mul_comm, sub_le_comm]
  calc
    (∑ i ∈ t, p i) - (t.card : K) * ε = ∑ i ∈ t, (p i - ε) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ t, q i := Finset.sum_le_sum fun i hi ↦
      sub_le_comm.mp ((abs_sub_le_iff.mp (h i (hts hi))).2)
    _ ≤ ∑ i ∈ s, q i :=
      Finset.sum_le_sum_of_subset_of_nonneg hts fun i hi _ ↦ hn i hi
    _ = 1 := h1

/-- Common subtraction with a floor at zero. -/
def clipped (p : ι → K) (r : K) (i : ι) : K := max 0 (p i - r)

/-- Once clipping produces a unit-sum column, it is the only candidate at that
radius. Every competing nonnegative cell is bounded below by the clipped one. -/
theorem clipped_unique {r : K} (hz : ∑ i ∈ s, clipped p r i = 1)
    (h1 : ∑ i ∈ s, q i = 1) (hn : ∀ i ∈ s, 0 ≤ q i)
    (h : ∀ i ∈ s, |q i - p i| ≤ r) : ∀ i ∈ s, q i = clipped p r i := by
  have hle : ∀ i ∈ s, clipped p r i ≤ q i := fun i hi ↦
    max_le (hn i hi) (sub_le_comm.mp (abs_sub_le_iff.mp (h i hi)).2)
  intro i hi
  exact ((Finset.sum_eq_sum_iff_of_le hle).mp (hz.trans h1.symm) i hi).symm

/-- For a nonnegative column with excess mass, maximize the mean surplus over
nonempty subsets. Subtract that radius and floor at zero. The result attains the
lower bound from the maximizing subset, even if the common shift was infeasible. -/
theorem clipped_attainment (hs : s.Nonempty) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hm : 1 ≤ ∑ i ∈ s, p i) :
    ∃ t : Finset ι, t.Nonempty ∧ t ⊆ s ∧
      (∀ u : Finset ι, u.Nonempty → u ⊆ s → excess p u ≤ excess p t) ∧
      (∑ i ∈ s, clipped p (excess p t) i = 1) ∧
      ∀ i ∈ s, 0 ≤ clipped p (excess p t) i ∧
        |clipped p (excess p t) i - p i| ≤ excess p t := by
  classical
  let sets := s.powerset.filter Finset.Nonempty
  have member (u : Finset ι) : u ∈ sets ↔ u ⊆ s ∧ u.Nonempty := by
    simp only [sets, Finset.mem_filter, Finset.mem_powerset]
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image sets (excess p)
    ⟨s, (member s).mpr ⟨Finset.Subset.refl s, hs⟩⟩
  obtain ⟨hts, ht'⟩ := (member t).mp ht
  let r := excess p t
  have best (u : Finset ι) (hu : u.Nonempty) (hus : u ⊆ s) : excess p u ≤ r :=
    hmax u ((member u).mpr ⟨hus, hu⟩)
  have hr : 0 ≤ r :=
    (div_nonneg (sub_nonneg.mpr hm) (Nat.cast_nonneg s.card)).trans
      (best s hs (Finset.Subset.refl s))
  refine ⟨t, ht', hts, best, ?_, ?_⟩
  · have hc : (0 : K) < t.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ht')
    have hlow : 1 ≤ ∑ i ∈ s, clipped p r i := by
      calc
        1 = ∑ i ∈ t, (p i - r) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          change 1 = (∑ i ∈ t, p i) - (t.card : K) * excess p t
          rw [excess, mul_div_cancel₀ _ hc.ne', sub_sub_cancel]
        _ ≤ ∑ i ∈ t, clipped p r i := Finset.sum_le_sum fun _ _ ↦ le_max_right _ _
        _ ≤ ∑ i ∈ s, clipped p r i :=
          Finset.sum_le_sum_of_subset_of_nonneg hts fun _ _ _ ↦ le_max_left _ _
    let u := s.filter fun i ↦ r < p i
    have hsum : ∑ i ∈ s, clipped p r i = ∑ i ∈ u, (p i - r) := by
      unfold u
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro i _
      by_cases hi : r < p i
      · rw [ite_eq_left hi, clipped, max_eq_right (sub_nonneg.mpr hi.le)]
      · rw [ite_eq_right hi, clipped, max_eq_left (sub_nonpos.mpr (le_of_not_gt hi))]
    have hu : u.Nonempty := by
      by_contra hempty
      rw [hsum, Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hlow
      exact one_pos.not_ge hlow
    have hu' : (0 : K) < u.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hu)
    have upper := best u hu (Finset.filter_subset _ _)
    rw [excess, div_le_iff₀ hu', mul_comm, sub_le_comm] at upper
    refine le_antisymm ?_ hlow
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    exact upper
  · intro i hi
    refine ⟨le_max_left _ _, abs_sub_le_iff.mpr ⟨?_, sub_le_comm.mp (le_max_right _ _)⟩⟩
    exact (sub_nonpos.mpr (max_le (hp i hi) (sub_le_self _ hr))).trans hr

end Excess

/-- Every finite nonnegative displayed column with prescribed zeros has a
unique minimax probability correction. The radius is the smallest uniform
entrywise bound among all probability columns respecting the same zeros. -/
theorem minimax [Fintype ι] (hs : s.Nonempty) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hout : ∀ i ∉ s, p i = 0) :
    ∃ r : K, 0 ≤ r ∧
      (∀ (q : ι → K) (ε : K), LawOn s q → (∀ i, |q i - p i| ≤ ε) → r ≤ ε) ∧
      ∃! q : ι → K, LawOn s q ∧ ∀ i, |q i - p i| ≤ r := by
  rcases le_total (∑ i ∈ s, p i) 1 with hdef | hexc
  · have hshift : 0 ≤ shift s p :=
      div_nonneg (sub_nonneg.mpr hdef) (Nat.cast_nonneg _)
    exact ⟨|shift s p|, abs_nonneg _, fun _ _ hq h ↦ supported_bound hs hq h,
      supported_minimax hs hout fun i hi ↦ add_nonneg (hp i hi) hshift⟩
  · obtain ⟨t, ht, hts, hmax, hsum, hcell⟩ := clipped_attainment hs hp hexc
    let r := excess p t
    have hr : 0 ≤ r :=
      (div_nonneg (sub_nonneg.mpr hexc) (Nat.cast_nonneg s.card)).trans
        (hmax s hs (Finset.Subset.refl s))
    have hz : ∀ i ∉ s, clipped p r i = 0 := by
      intro i hi
      rw [clipped, hout i hi, max_eq_left (sub_nonpos.mpr hr)]
    have law : LawOn s (clipped p r) := by
      refine ⟨?_, ?_, hz⟩
      · rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi ↦ hz i hi)]
        exact hsum
      · exact fun _ ↦ le_max_left _ _
    refine ⟨r, hr, ?_, clipped p r, ⟨law, ?_⟩, ?_⟩
    · intro q ε hq h
      exact excess_bound ht hts (active_sum hq) (fun i _ ↦ hq.2.1 i) (fun i _ ↦ h i)
    · intro i
      by_cases hi : i ∈ s
      · exact (hcell i hi).2
      · rw [hz i hi, hout i hi, sub_self, abs_zero]
        exact hr
    · rintro q ⟨hq, h⟩
      funext i
      by_cases hi : i ∈ s
      · exact clipped_unique hsum (active_sum hq) (fun j _ ↦ hq.2.1 j)
          (fun j _ ↦ h j) i hi
      · rw [hz i hi, hq.2.2 i hi]

/-- A direct feasibility test for any proposed uniform tolerance. The lower
endpoints are clipped at zero. The upper endpoints need no cap at one because
nonnegativity and unit total already enforce that cap. -/
theorem feasible_iff (hs : s.Nonempty) (hp : ∀ i ∈ s, 0 ≤ p i) :
    (∃ q : ι → K, (∑ i ∈ s, q i = 1) ∧ (∀ i ∈ s, 0 ≤ q i) ∧
      ∀ i ∈ s, |q i - p i| ≤ ε) ↔
    (∑ i ∈ s, clipped p ε i) ≤ 1 ∧ 1 ≤ ∑ i ∈ s, (p i + ε) := by
  constructor
  · rintro ⟨q, h1, hn, h⟩
    constructor
    · refine le_trans ?_ h1.le
      exact Finset.sum_le_sum fun i hi ↦
        max_le (hn i hi) (sub_le_comm.mp (abs_sub_le_iff.mp (h i hi)).2)
    · refine le_trans h1.ge ?_
      exact Finset.sum_le_sum fun i hi ↦
        sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (h i hi)).1
  · rintro ⟨hlo, hhi⟩
    rcases le_total (∑ i ∈ s, p i) 1 with hdef | hexc
    · have hn : (0 : K) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
      have hshift : 0 ≤ shift s p := div_nonneg (sub_nonneg.mpr hdef) hn.le
      have bound : |shift s p| ≤ ε := by
        rw [abs_of_nonneg hshift, shift, div_le_iff₀ hn, mul_comm, sub_le_iff_le_add']
        rwa [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hhi
      obtain ⟨q, h1, hpos, h⟩ := (attainable_iff (p := p) hs).mpr
        fun i hi ↦ add_nonneg (hp i hi) hshift
      exact ⟨q, h1, hpos, fun i hi ↦ (h i hi).trans bound⟩
    · obtain ⟨t, ht, hts, _, hsum, hcell⟩ := clipped_attainment hs hp hexc
      have hn : (0 : K) < t.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ht)
      have bound : excess p t ≤ ε := by
        rw [excess, div_le_iff₀ hn, mul_comm, sub_le_comm]
        calc
          (∑ i ∈ t, p i) - (t.card : K) * ε = ∑ i ∈ t, (p i - ε) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ t, clipped p ε i := Finset.sum_le_sum fun _ _ ↦ le_max_right _ _
          _ ≤ ∑ i ∈ s, clipped p ε i :=
            Finset.sum_le_sum_of_subset_of_nonneg hts fun _ _ _ ↦ le_max_left _ _
          _ ≤ 1 := hlo
      exact ⟨_, hsum, fun i hi ↦ (hcell i hi).1, fun i hi ↦ (hcell i hi).2.trans bound⟩

#print axioms mass_bound
#print axioms radius_bound
#print axioms shifted_sum
#print axioms unique_at_bound
#print axioms attainable_iff
#print axioms supported_bound
#print axioms supported_minimax
#print axioms excess_bound
#print axioms clipped_unique
#print axioms clipped_attainment
#print axioms minimax
#print axioms feasible_iff

end ColumnCorrection
