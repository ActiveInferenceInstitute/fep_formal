import MaskLoss

/-!
# Exact recovery of a test after deterministic compression

At a positive cutoff the decision must spend its whole false-positive
budget. The public classes also force acceptance or rejection when a
strict comparison occurs. A common randomization parameter fills all
unforced classes. This criterion does not require absolute continuity.
-/
namespace FEP.Recorder
open FEP.FeedbackTesting FEP.VariationalDuality FEP.MaskLoss Finset
noncomputable section
open Classical
variable {D Z : Type*} [Fintype D] (p q : FiniteLaw D)
    (c : ℝ) (f : D → Z) (u : D → ℝ)

def forced (z : Z) : Prop := ∃ x, f x = z ∧ c * q x < p x

def banned (z : Z) : Prop := ∃ x, f x = z ∧ p x < c * q x

def lower (z : Z) : ℝ := if forced p q c f z then 1 else 0

def upper (z : Z) : ℝ := if banned p q c f z then 0 else 1

def compatible : Prop := ∀ z, forced p q c f z → ¬ banned p q c f z

def recovers : Prop :=
  ∃ w : Z → ℝ, (∀ z, 0 ≤ w z ∧ w z ≤ 1) ∧
    expectation q (w ∘ f) ≤ expectation q u ∧
    expectation p (w ∘ f) = expectation p u

theorem forced_one (w : Z → ℝ) (ht : Threshold p q (w ∘ f) c) (z : Z)
    (h : forced p q c f z) : w z = 1 := by
  obtain ⟨x,rfl,hx⟩ := h
  exact (ht x).1 hx

theorem banned_zero (w : Z → ℝ) (ht : Threshold p q (w ∘ f) c) (z : Z)
    (h : banned p q c f z) : w z = 0 := by
  obtain ⟨x,rfl,hx⟩ := h
  exact (ht x).2 hx

theorem interval (w : Z → ℝ) (hw : ∀ z, 0 ≤ w z ∧ w z ≤ 1)
    (ht : Threshold p q (w ∘ f) c) :
    compatible p q c f ∧
    expectation q (lower p q c f ∘ f) ≤ expectation q (w ∘ f) ∧
    expectation q (w ∘ f) ≤ expectation q (upper p q c f ∘ f) := by
  have h1 := forced_one p q c f w ht
  have h0 := banned_zero p q c f w ht
  refine ⟨fun z a b => one_ne_zero ((h1 z a).symm.trans (h0 z b)), ?_, ?_⟩
  · apply sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ (q.nonneg x)
    simp only [Function.comp_apply,lower]
    split
    · rename_i h; exact (h1 _ h).symm.le
    · exact (hw _).1
  · apply sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ (q.nonneg x)
    simp only [Function.comp_apply,upper]
    split
    · rename_i h; exact (h0 _ h).le
    · exact (hw _).2

def fill (t : ℝ) (z : Z) : ℝ :=
  (1-t)*lower p q c f z + t*upper p q c f z

theorem fill_bounds (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1) (z : Z) :
    0 ≤ fill p q c f t z ∧ fill p q c f t z ≤ 1 := by
  unfold fill lower upper
  split_ifs <;> constructor <;> linarith

theorem fill_respects (h : compatible p q c f) (t : ℝ) :
    Threshold p q (fill p q c f t ∘ f) c := by
  intro x
  constructor
  · intro hx
    have a : forced p q c f (f x) := ⟨x,rfl,hx⟩
    simp [fill,lower,upper,a,h _ a]
  · intro hx
    have b : banned p q c f (f x) := ⟨x,rfl,hx⟩
    have a : ¬ forced p q c f (f x) := fun hh => h _ hh b
    simp [fill,lower,upper,a,b]

theorem fill_mass (t : ℝ) :
    expectation q (fill p q c f t ∘ f) =
      (1-t)*expectation q (lower p q c f ∘ f) +
        t*expectation q (upper p q c f ∘ f) := by
  simp only [expectation,Function.comp_apply,fill,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intros
  ring

theorem recovery_iff (hc : 0 < c) (ht : Threshold p q u c) :
    recovers p q f u ↔ compatible p q c f ∧
    expectation q (lower p q c f ∘ f) ≤ expectation q u ∧
    expectation q u ≤ expectation q (upper p q c f ∘ f) := by
  constructor
  · rintro ⟨w, hw, hq, hp⟩
    obtain ⟨e,ht'⟩ := (lossless p q u (w ∘ f) c ht (fun x => hw (f x)) hc.le hq).mp hp
    have eq := e.resolve_left hc.ne'
    exact eq ▸ interval p q c f w hw ht'
  · rintro ⟨h,lo,hi⟩
    obtain ⟨t,ht',e⟩ := FEP.RobustThreshold.coin _ _ _ lo hi
    have eq := (fill_mass p q c f t).trans e
    have hu := fill_bounds p q c f t ht'
    refine ⟨fill p q c f t,hu,eq.le,?_⟩
    exact (lossless p q u _ c ht (fun x => hu (f x)) hc.le eq.le).mpr
      ⟨Or.inr eq,fill_respects p q c f h t⟩

/-- The all-four-conflicts design clears the logical obstruction,
but its forced mass is too high. A fifth split can restore feasibility. -/
theorem retry_budget :
    (1/10 : ℝ) < 3805/32768 ∧
    3805/32768 - (1/64 : ℝ) > 1/10 ∧
    (3805/32768 - (21/1024 : ℝ) ≤ 1/10 ∧ (1/10 : ℝ) ≤ 7165/32768) := by
  norm_num

end
end FEP.Recorder
