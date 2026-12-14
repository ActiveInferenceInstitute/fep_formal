import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Lemmas

/- Two locations with prior (p, 1-p). Each pair of likelihoods refers to
   one cue under one observation model, in the same location order. -/
namespace HomewardSupport
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def evidence (p a b : K) := p * a + (1-p) * b

def interiorTie (p a b c d : K) : Prop :=
  0 < p ∧ p < 1 ∧ evidence p a b = evidence p c d

/-- The differences at the two locations are x = a - c and y = b - d. -/
theorem root_iff (p a b c d : K) (h : (b-d) - (a-c) ≠ 0) :
    evidence p a b = evidence p c d ↔ p = (b-d) / ((b-d) - (a-c)) := by
  unfold evidence
  rw [eq_div_iff h]
  constructor <;> intro e <;> linarith

/-- Exclude both a flat zero contrast (all priors tie) and endpoint roots. -/
theorem unique_iff (a b c d : K) :
    (∃! p : K, interiorTie p a b c d) ↔ (a-c)*(b-d) < 0 := by
  rw [mul_neg_iff]
  constructor
  · rintro ⟨p, ⟨hp, hq, he⟩, hu⟩
    rcases lt_trichotomy 0 ((b-d) - (a-c)) with h | h | h
    · have hr := (root_iff p a b c d h.ne').mp he
      rw [hr, div_pos_iff_of_pos_right h] at hp
      rw [hr, div_lt_one h] at hq
      exact Or.inr ⟨by linarith, hp⟩
    · unfold evidence at he
      have hz := congrArg (fun t => p * t) h
      have hab : a = c := by linarith
      have hbd : b = d := by linarith
      have half := hu (p/2) ⟨by linarith, by linarith, by rw [hab, hbd]⟩
      linarith
    · have hr := (root_iff p a b c d h.ne).mp he
      rw [hr, lt_div_iff_of_neg h] at hp
      rw [hr, div_lt_one_of_neg h] at hq
      exact Or.inl ⟨by linarith, by linarith⟩
  · intro hs
    have h : (b-d) - (a-c) ≠ 0 := by rcases hs with hs|hs <;> linarith
    refine ⟨(b-d) / ((b-d) - (a-c)), ?_, fun p ht => (root_iff p a b c d h).mp ht.2.2⟩
    refine ⟨?_, ?_, (root_iff _ a b c d h).mpr rfl⟩
    · rcases hs with hs|hs
      · rw [lt_div_iff_of_neg (by linarith : (b-d) - (a-c) < 0)]
        linarith
      · exact (div_pos_iff_of_pos_right (by linarith)).mpr hs.2
    · rcases hs with hs|hs
      · exact (div_lt_one_of_neg (by linarith)).mpr (by linarith)
      · exact (div_lt_one (by linarith)).mpr (by linarith)

/-- Positive interior prior mass suffices if the cue can occur at either location. -/
theorem supported_positive (p a b : K) (hp : 0 < p) (hq : p < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < a ∨ 0 < b) : 0 < evidence p a b := by
  unfold evidence
  have hr := sub_pos.mpr hq
  rcases hs with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos hp h) (mul_nonneg hr.le hb)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hp.le ha) (mul_pos hr h)

/-- Equality of the first posterior coordinate decides the binary law.
    The determinant test is independent of the masses on a fixed support. -/
theorem agreement_iff (p a b c d : K) (hp : 0 < p) (hq : p < 1)
    (hr : 0 < evidence p a b) (hw : 0 < evidence p c d) :
    p*a / evidence p a b = p*c / evidence p c d ↔ a*d = b*c := by
  have E : p*a * evidence p c d - p*c * evidence p a b =
      p * (1-p) * (a*d - b*c) := by unfold evidence; ring
  rw [div_eq_div_iff hr.ne' hw.ne', ← sub_eq_zero, E,
    mul_eq_zero, or_iff_right (mul_pos hp (sub_pos.mpr hq)).ne', sub_eq_zero]

/-- Signed difference between posterior probabilities of the two locations. -/
def gap (p a b : K) :=
  p*a / evidence p a b - (1-p)*b / evidence p a b

/-- Negative product means opposite strict rankings. This step holds even
   when the two positive evidence values differ. -/
theorem reversal_iff (p a b c d : K)
    (hr : 0 < evidence p a b) (hw : 0 < evidence p c d) :
    gap p a b * gap p c d < 0 ↔ (p*a - (1-p)*b) * (p*c - (1-p)*d) < 0 := by
  unfold gap
  rw [← sub_div, ← sub_div, div_mul_div_comm, div_lt_iff₀ (mul_pos hr hw), zero_mul]

theorem sea_cell17 :
    interiorTie (1/25 : ℚ) (9/16) (1/64) (3/16) (1/32) ∧
    gap (1/25 : ℚ) (9/16) (1/64) * gap (1/25 : ℚ) (3/16) (1/32) < 0 := by
  norm_num [interiorTie, gap, evidence]

/-- Same leading location despite the crossing. -/
theorem nonreversal :
    interiorTie (1/2 : ℚ) (3/4) (1/4) (2/3) (1/3) ∧
    0 < gap (1/2 : ℚ) (3/4) (1/4) * gap (1/2 : ℚ) (2/3) (1/3) := by
  norm_num [interiorTie, gap, evidence]

end HomewardSupport
