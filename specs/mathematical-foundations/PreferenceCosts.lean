import PreferenceChannel
import PreferenceThresholds

/-!
# Attainable costs of the noisy parity experiment

The following equivalences quantify over normalized joint preference laws.
The proof links the KL and conditional-entropy costs directly to the
extremal products. In particular, no auxiliary log bound is assumed.
-/

namespace PreferenceBounds
open FEP PreferenceChannel
noncomputable section

/-- The product of the two *separate* preferences stays at 1/4 in both modes. -/
def Allowed (m : Margins) (u : ℝ) (e : FiniteLaw (Bool × Bool)) : Prop :=
  (∀ p, 4 * e p ∈ Set.Icc (1 / u) u) ∧
  (m = .fixed → e.fstMarginal = fair ∧ e.sndMarginal = fair)

variable {u : ℝ} {m : Margins} {e : FiniteLaw (Bool × Bool)}

theorem allowed_iff (m : Margins) (u : ℝ) (e : FiniteLaw (Bool × Bool)) :
    Allowed m u e ↔ Admissible m u (4*e (false,false)) (4*e (false,true))
      (4*e (true,false)) (4*e (true,true)) := by
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨table_sum e,h _,h _,h _,h _,fun hfix => (uniform_marginals_iff e).mp (h' hfix)⟩
  intro h
  refine ⟨?_,fun hfix => (uniform_marginals_iff e).mpr (h.marginals hfix)⟩
  rintro ⟨y,z⟩
  cases y <;> cases z
  · exact h.first
  · exact h.second
  · exact h.third
  · exact h.fourth

theorem cost_gap (hu : 1 ≤ u) (h : Allowed m u e) :
    delta e = gap (4*e (false,false)) (4*e (false,true))
      (4*e (true,false)) (4*e (true,true)) := by
  have hp (p : Bool × Bool) : 0 < e p := by
    have hx := (h.1 p).1
    have hv : 0 < 1/u := one_div_pos.mpr (by linarith)
    linarith
  unfold gap
  linarith only [four_delta_law e hp]

/-- Complete range of the difference of separate and joint KL-plus-entropy costs. -/
theorem cost_range (m : Margins) (hu : 1 ≤ u) (g : ℝ) :
    (∃ e, Allowed m u e ∧ delta e = g) ↔
      g ∈ Set.Icc (leastGap m u) (Real.log (27/16) / 4) := by
  rw [← gap_range m hu]
  constructor
  · rintro ⟨e,h,rfl⟩
    exact ⟨_,_,_,_,(allowed_iff m u e).mp h,(cost_gap hu h).symm⟩
  rintro ⟨a,b,c,d,h,rfl⟩
  obtain ⟨ha,hb,hc,hd⟩ := h.positive hu
  refine ⟨preference a b c d ha hb hc hd h.total, ?_, ?_⟩
  · rw [allowed_iff]
    simpa [preference, mul_div_cancel₀] using h
  · unfold gap
    linarith only [four_delta a b c d ha hb hc hd h.total]

/-- Uniform preferences give a positive gap for every allowed box parameter. -/
theorem positive_witness (m : Margins) (hu : 1 ≤ u) :
    ∃ e, Allowed m u e ∧ 0 < delta e := by
  have hm := (gap_range m hu (gap 1 1 1 1)).mp ⟨1,1,1,1,uniform m hu,rfl⟩
  obtain ⟨e,h,r⟩ := (cost_range m hu _).mpr hm
  refine ⟨e,h,?_⟩
  rw [r, gap]
  exact div_pos (Real.log_pos (by norm_num)) (by norm_num)

/-- Equality first becomes possible at the threshold, and remains possible above it. -/
theorem tie_iff (m : Margins) (hu : 1 ≤ u) :
    (∃ e, Allowed m u e ∧ delta e = 0) ↔ cutoff m ≤ u := by
  rw [cost_range m hu, Set.mem_Icc, (gap_thresholds m hu).1]
  exact and_iff_left (div_nonneg (Real.log_pos (by norm_num)).le (by norm_num))

/-- A strict reversal is attainable exactly above the threshold. -/
theorem reversal_iff (m : Margins) (hu : 1 ≤ u) :
    (∃ e, Allowed m u e ∧ delta e < 0) ↔ cutoff m < u := by
  rw [← (gap_thresholds m hu).2]
  constructor
  · rintro ⟨e,h,hneg⟩
    exact lt_of_le_of_lt ((cost_range m hu _).mp ⟨e,h,rfl⟩).1 hneg
  intro hneg
  have hpos : 0 < Real.log (27/16) / 4 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  obtain ⟨e,h,r⟩ := (cost_range m hu _).mpr ⟨le_rfl,(hneg.trans hpos).le⟩
  exact ⟨e,h,r.trans_lt hneg⟩

/-- At 1.9 a free joint preference reverses the ranking, but no fixed-margin law does. -/
theorem distinct_experiments :
    (∃ e, Allowed .free (19/10) e ∧ delta e < 0) ∧
    (∀ e, Allowed .fixed (19/10) e → 0 < delta e) := by
  have hu : (1:ℝ) ≤ 19/10 := by norm_num
  refine ⟨(reversal_iff .free hu).mpr threshold_separation.1, ?_⟩
  intro e h
  have ht : 0 < leastGap .fixed (19/10) :=
    lt_of_not_ge (fun hn => threshold_separation.2.not_ge ((gap_thresholds .fixed hu).1.mp hn))
  exact ht.trans_le ((cost_range .fixed hu _).mp ⟨e,h,rfl⟩).1

end
end PreferenceBounds

#print axioms PreferenceBounds.allowed_iff
#print axioms PreferenceBounds.cost_gap
#print axioms PreferenceBounds.cost_range
#print axioms PreferenceBounds.positive_witness
#print axioms PreferenceBounds.tie_iff
#print axioms PreferenceBounds.reversal_iff
#print axioms PreferenceBounds.distinct_experiments
