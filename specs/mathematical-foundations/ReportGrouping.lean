import FepSketches.finite_information

/-!
# The signed cost of grouping two finite reports

Executable companion to equation (20), independently checked against
the pinned finite-information library. Only preference laws must be
positive. The joint report law and its conditional rows may be sparse.
-/

namespace ReportGrouping
open FEP FEP.FiniteInformation InformationTheory
noncomputable section

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- Domination on the occupied atoms suffices for the KL scoring identity. -/
theorem supported_kl (p q : FiniteLaw X) (h : ∀ x, p x ≠ 0 → 0 < q x) :
    finiteKL p q = crossEntropy p q - entropy p := by
  have point (x : X) :
      q x * klFun (p x / q x) =
        (-p x * Real.log (q x) - Real.negMulLog (p x)) + (q x - p x) := by
    by_cases hx : 0 < q x
    · exact weighted_klFun_eq_log_score hx
    · have hq : q x = 0 := le_antisymm (not_lt.mp hx) (q.nonneg x)
      have hp : p x = 0 := by_contra fun hn => hx (h x hn)
      simp [hp, hq]
  simp_rw [finiteKL, point]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hnorm : (∑ x, (q x - p x)) = 0 := by
    rw [Finset.sum_sub_distrib, q.sum_one, p.sum_one, sub_self]
  rw [hnorm, add_zero]
  rfl

/-- Product scoring separates provided each occupied pair has both factors. -/
theorem split_score (p : FiniteLaw (Y × Z)) (c : FiniteLaw Y) (d : FiniteLaw Z)
    (h : ∀ y z, p (y,z) ≠ 0 → c y ≠ 0 ∧ d z ≠ 0) :
    crossEntropy p (c.product d) =
      crossEntropy p.fstMarginal c + crossEntropy p.sndMarginal d := by
  have point (y : Y) (z : Z) :
      -p (y,z) * Real.log (c y * d z) =
        -p (y,z) * Real.log (c y) + -p (y,z) * Real.log (d z) := by
    by_cases hp : p (y,z) = 0
    · simp [hp]
    · rw [Real.log_mul (h y z hp).1 (h y z hp).2, mul_add]
  simp only [crossEntropy, FiniteLaw.product, Fintype.sum_prod_type]
  simp_rw [point, Finset.sum_add_distrib]
  congr 1
  · simp only [FiniteLaw.fstMarginal, ← Finset.sum_neg_distrib, Finset.sum_mul]
  · rw [Finset.sum_comm]
    simp only [FiniteLaw.sndMarginal, ← Finset.sum_neg_distrib, Finset.sum_mul]

theorem sparse_information (p : FiniteLaw (Y × Z)) :
    mutualInformation p = entropy p.fstMarginal + entropy p.sndMarginal - entropy p := by
  classical
  have both (y : Y) (z : Z) (hp : p (y,z) ≠ 0) :
      0 < p.fstMarginal y ∧ 0 < p.sndMarginal z := by
    have pos := lt_of_le_of_ne (p.nonneg (y,z)) (Ne.symm hp)
    exact ⟨lt_of_lt_of_le pos (Finset.single_le_sum
      (fun t _ => p.nonneg (y,t)) (Finset.mem_univ z)),
      lt_of_lt_of_le pos (Finset.single_le_sum
      (fun t _ => p.nonneg (t,z)) (Finset.mem_univ y))⟩
  rw [mutualInformation, supported_kl _ _ (fun yz h =>
        mul_pos (both yz.1 yz.2 h).1 (both yz.1 yz.2 h).2),
      split_score _ _ _ (fun y z h => ⟨(both y z h).1.ne', (both y z h).2.ne'⟩)]
  simp only [crossEntropy, entropy, Real.negMulLog_eq_neg, neg_mul]

/-- Kernel with the specified conditional laws. -/
def channel (a : X → FiniteLaw Y) : FiniteKernel X Y where
  mass x := (a x).mass
  nonneg x := (a x).nonneg
  sum_one x := (a x).sum_one

def forecast (b : FiniteLaw X) (a : X → FiniteLaw Y) : FiniteLaw Y :=
  (channel a).predictive b

def block (b : FiniteLaw X) (a : X → FiniteLaw Y) (c : FiniteLaw Y) : ℝ :=
  finiteKL (forecast b a) c + ∑ x, b x * entropy (a x)

variable (b : FiniteLaw X) (a : X → FiniteLaw (Y × Z)) (c : FiniteLaw Y) (d : FiniteLaw Z)

def early (x : X) : FiniteLaw Y := (a x).fstMarginal
def late (x : X) : FiniteLaw Z := (a x).sndMarginal

theorem early_forecast :
    forecast b (early a) = (forecast b a).fstMarginal := by
  ext y
  simp only [forecast, FiniteKernel.predictive_mass, early, FiniteLaw.fstMarginal, channel,
    Finset.mul_sum]
  rw [Finset.sum_comm]

theorem late_forecast :
    forecast b (late a) = (forecast b a).sndMarginal := by
  ext z
  simp only [forecast, FiniteKernel.predictive_mass, late, FiniteLaw.sndMarginal, channel,
    Finset.mul_sum]
  rw [Finset.sum_comm]

def difference : ℝ :=
  block b (early a) c + block b (late a) d - block b a (c.product d)

variable (hc : ∀ y, 0 < c y) (hd : ∀ z, 0 < d z)

include hc hd in
theorem signed_gap :
    difference b a c d =
      (∑ x, b x * mutualInformation (a x)) - mutualInformation (forecast b a) := by
  rw [difference, block, block, block, early_forecast, late_forecast,
      finiteKL_eq_crossEntropy_sub_entropy _ _ hc,
      finiteKL_eq_crossEntropy_sub_entropy _ _ hd,
      finiteKL_eq_crossEntropy_sub_entropy _ _ (fun yz => mul_pos (hc yz.1) (hd yz.2)),
      split_score _ _ _ (fun y z _ => ⟨(hc y).ne', (hd z).ne'⟩)]
  simp_rw [sparse_information, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  unfold early late
  ring

include hc hd in
theorem independent_rows
    (h : ∀ x, a x = (a x).fstMarginal.product (a x).sndMarginal) :
    difference b a c d ≤ 0 := by
  have hi (x : X) : mutualInformation (a x) = 0 := (mutualInformation_eq_zero_iff _).mpr (h x)
  rw [signed_gap b a c d hc hd]
  simp only [hi, mul_zero, Finset.sum_const_zero]
  exact sub_nonpos.mpr (mutualInformation_nonneg _)

include hc hd in
theorem independent_forecast
    (h : forecast b a = (forecast b a).fstMarginal.product (forecast b a).sndMarginal) :
    0 ≤ difference b a c d := by
  rw [signed_gap b a c d hc hd, (mutualInformation_eq_zero_iff _).mpr h, sub_zero]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (b.nonneg x) (mutualInformation_nonneg _)

/- Conditioned on the path, the blocks are independent. Any residual
marginal dependence makes separate blocks strictly cheaper. -/
include hc hd in
theorem strictly_redundant
    (h : ∀ x, a x = (a x).fstMarginal.product (a x).sndMarginal)
    (hdiff : forecast b a ≠ (forecast b a).fstMarginal.product (forecast b a).sndMarginal) :
    difference b a c d < 0 := by
  have hi (x : X) : mutualInformation (a x) = 0 := (mutualInformation_eq_zero_iff _).mpr (h x)
  have hm : mutualInformation (forecast b a) ≠ 0 :=
    fun hzero => hdiff ((mutualInformation_eq_zero_iff _).mp hzero)
  rw [signed_gap b a c d hc hd]
  simp only [hi, mul_zero, Finset.sum_const_zero]
  exact sub_neg.mpr (lt_of_le_of_ne (mutualInformation_nonneg _) (Ne.symm hm))

/- A single occupied path with dependent reports suffices for a strict
positive gap when the predictive reports are independent. -/
include hc hd in
theorem strictly_synergistic
    (h : forecast b a = (forecast b a).fstMarginal.product (forecast b a).sndMarginal)
    (hdiff : ∃ x, 0 < b x ∧ a x ≠ (a x).fstMarginal.product (a x).sndMarginal) :
    0 < difference b a c d := by
  obtain ⟨x, hx, hneq⟩ := hdiff
  have hmi : mutualInformation (a x) ≠ 0 :=
    fun hzero => hneq ((mutualInformation_eq_zero_iff _).mp hzero)
  rw [signed_gap b a c d hc hd, (mutualInformation_eq_zero_iff _).mpr h, sub_zero]
  exact Finset.sum_pos' (fun y _ => mul_nonneg (b.nonneg y) (mutualInformation_nonneg _))
    ⟨x, Finset.mem_univ x, mul_pos hx (lt_of_le_of_ne (mutualInformation_nonneg _) (Ne.symm hmi))⟩

/-- Retain the separate preferences but score the pair against a
possibly dependent joint preference. -/
def gap (e : FiniteLaw (Y × Z)) : ℝ :=
  block b (early a) c + block b (late a) d - block b a e

def correction (e : FiniteLaw (Y × Z)) (u : Y × Z) : ℝ :=
  Real.log (e u / (c u.1 * d u.2))

variable (e : FiniteLaw (Y × Z)) (he : ∀ u, 0 < e u)

include hc hd he in
theorem change_preference :
    gap b a c d e - difference b a c d =
      ∑ u, forecast b a u * correction c d e u := by
  have point (u : Y × Z) :
      -forecast b a u * Real.log ((c.product d) u) -
      -forecast b a u * Real.log (e u) = forecast b a u * correction c d e u := by
    have h := mul_pos (hc u.1) (hd u.2)
    rw [correction, Real.log_div (he u).ne' h.ne']
    change -forecast b a u * Real.log (c u.1 * d u.2) - _ = _
    ring
  have score : crossEntropy (forecast b a) (c.product d) - crossEntropy (forecast b a) e =
      ∑ u, forecast b a u * correction c d e u := by
    simp only [crossEntropy, ← Finset.sum_sub_distrib, point]
  rw [← score, gap, difference]
  unfold block
  rw [finiteKL_eq_crossEntropy_sub_entropy _ e he,
      finiteKL_eq_crossEntropy_sub_entropy _ (c.product d)
        (fun u => mul_pos (hc u.1) (hd u.2))]
  ring

include hc hd he in
theorem joint_preference_gap :
    gap b a c d e =
      (∑ x, b x * mutualInformation (a x)) - mutualInformation (forecast b a) +
      ∑ u, forecast b a u * correction c d e u := by
  rw [← change_preference b a c d hc hd e he, ← signed_gap b a c d hc hd]
  ring

/- A uniform log ratio bound is only needed on occupied pairs. -/
include hc hd he in
theorem correction_bounds (lo hi : ℝ)
    (bounds : ∀ u, 0 < forecast b a u → lo ≤ correction c d e u ∧ correction c d e u ≤ hi) :
    lo ≤ gap b a c d e - difference b a c d ∧
      gap b a c d e - difference b a c d ≤ hi := by
  let p := forecast b a
  have pt (u : Y × Z) :
      p u * lo ≤ p u * correction c d e u ∧ p u * correction c d e u ≤ p u * hi := by
    rcases (p.nonneg u).eq_or_lt with h | h
    · simp [← h]
    · exact ⟨mul_le_mul_of_nonneg_left (bounds u h).1 h.le,
             mul_le_mul_of_nonneg_left (bounds u h).2 h.le⟩
  rw [change_preference b a c d hc hd e he]
  constructor
  · simpa only [← Finset.sum_mul, p.sum_one, one_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun u _ => (pt u).1)
  · simpa only [← Finset.sum_mul, p.sum_one, one_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun u _ => (pt u).2)

def separate (r : FiniteLaw X) : ℝ :=
  finiteKL b r + block b (early a) c + block b (late a) d

def paired (r : FiniteLaw X) : ℝ :=
  finiteKL b r + block b a e

/-- Evaluate the gap at the separate and joint minimizers. The first
gives a lower bound on the difference of minima, the second an upper
bound. The minimizers need not be unique or have full support. -/
theorem bracket_minima (r s t : FiniteLaw X)
    (hs : ∀ u, separate s a c d r ≤ separate u a c d r)
    (ht : ∀ u, paired t a e r ≤ paired u a e r) :
    gap s a c d e ≤ separate s a c d r - paired t a e r ∧
    separate s a c d r - paired t a e r ≤ gap t a c d e := by
  have cancel (u : FiniteLaw X) :
      gap u a c d e = separate u a c d r - paired u a e r := by
    unfold gap separate paired
    ring
  rw [cancel s, cancel t]
  exact ⟨sub_le_sub_left (ht s) _, sub_le_sub_right (hs t) _⟩

end
end ReportGrouping

#print axioms ReportGrouping.supported_kl
#print axioms ReportGrouping.split_score
#print axioms ReportGrouping.sparse_information
#print axioms ReportGrouping.early_forecast
#print axioms ReportGrouping.late_forecast
#print axioms ReportGrouping.signed_gap
#print axioms ReportGrouping.independent_rows
#print axioms ReportGrouping.independent_forecast
#print axioms ReportGrouping.strictly_redundant
#print axioms ReportGrouping.strictly_synergistic
#print axioms ReportGrouping.change_preference
#print axioms ReportGrouping.joint_preference_gap
#print axioms ReportGrouping.correction_bounds
#print axioms ReportGrouping.bracket_minima
