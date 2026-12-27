import FeedbackDependence

/-!
# Public regeneration boundaries

There are k labelled blocks, each containing n+1 entries. Any fixed selection
of one entry per block has the independent episode law. This is weaker than
specifying the whole joint law. It permits every within-block copy pattern.
Random, data-dependent selections are deliberately outside the hypothesis.
-/
namespace FEP.Regeneration
open FEP.FeedbackPaths FEP.FeedbackTesting FEP.FeedbackDependence
  FEP.VariationalDuality Finset

noncomputable section
variable {D : Type*}

abbrev Record (D : Type*) (n k : ℕ) := Tape (Tape D (n+1)) k

def spread (n : ℕ) : (k : ℕ) → Tape D k → Record D n k
  | 0, _ => PUnit.unit
  | k+1, z => (copiesOf z.1 (n+1), spread n k z.2)

def pick (n : ℕ) : (k : ℕ) → Tape (Fin (n+1)) k → Record D n k → Tape D k
  | 0, _, _ => PUnit.unit
  | k+1, i, z => (entry n i.1.val z.1, pick n k i.2 z.2)

theorem recover (n k : ℕ) (i : Tape (Fin (n+1)) k) (z : Tape D k) :
    pick n k i (spread n k z) = z := by
  induction k with
  | zero => cases z; rfl
  | succ k ih => simp only [spread, pick, read_copy, ih]; rfl

variable [Fintype D]

def Admissible (p : FiniteLaw D) (n k : ℕ) (r : FiniteLaw (Record D n k)) : Prop :=
  ∀ (i : Tape (Fin (n+1)) k) (u : Tape D k → ℝ),
    expectation r (fun z => u (pick n k i z)) = expectation (sample p k) u

def Reliable (p q : FiniteLaw D) (n k : ℕ) (α β : ℝ) : Prop :=
  ∃ v : Record D n k → ℝ, (∀ z, 0 ≤ v z ∧ v z ≤ 1) ∧
    (∀ r, Admissible q n k r → expectation r v ≤ α) ∧
    (∀ r, Admissible p n k r → β ≤ expectation r v)

open scoped Classical in
def diagonal (p : FiniteLaw D) (n k : ℕ) : FiniteLaw (Record D n k) :=
  (sample p k).map (spread n k)

theorem diagonal_mean (p : FiniteLaw D) (n k : ℕ) (v : Record D n k → ℝ) :
    expectation (diagonal p n k) v =
    expectation (sample p k) (fun x => v (spread n k x)) := by
  classical
  exact FEP.PerceptionActionLoop.finiteLawMapSum _ _ _

theorem copies_admissible (p : FiniteLaw D) (n k : ℕ) :
    Admissible p n k (diagonal p n k) := by
  intro i u
  rw [diagonal_mean]
  simp only [recover]

theorem sample_cons (p : FiniteLaw D) (k : ℕ) (v : Tape D (k+1) → ℝ) :
    expectation (sample p (k+1)) v = expectation p (fun x =>
      expectation (sample p k) (fun t => v (x,t))) := by
  change (∑ z : D × Tape D k, p z.1 * sample p k z.2 * v z) = _
  rw [Fintype.sum_prod_type]
  simp only [expectation, mul_sum, ← mul_assoc]

/-- Sufficient design condition with arbitrary dependence inside one block. -/
theorem blocks (p : FiniteLaw D) (n k : ℕ) (r : FiniteLaw (Tape D (n+1)))
    (hr : Marginals p n r) : Admissible p n k (sample r k) := by
  induction k with
  | zero => intro i u; rfl
  | succ k ih =>
    intro i u
    rw [sample_cons, sample_cons]
    simp only [pick]
    have step (x : Tape D (n+1)) := ih i.2 (fun t => u (entry n i.1.val x,t))
    simp only [step]
    exact hr i.1.val (Nat.le_of_lt_succ i.1.isLt)
      (fun x => expectation (sample p k) (fun t => u (x,t)))

/-- Every uniform rate pair is equivalent to a test on k fresh episodes. -/
theorem reliable_iff (p q : FiniteLaw D) (n k : ℕ) (α β : ℝ) :
    Reliable p q n k α β ↔ Possible p q k α β := by
  constructor
  · rintro ⟨v, hv, hq, hp⟩
    refine ⟨fun x => v (spread n k x), fun _ => hv _, ?_, ?_⟩
    · rw [← diagonal_mean]; exact hq _ (copies_admissible q n k)
    · rw [← diagonal_mean]; exact hp _ (copies_admissible p n k)
  · rintro ⟨u, hu, hq, hp⟩
    let i := copiesOf (0 : Fin (n+1)) k
    refine ⟨fun z => u (pick n k i z), fun _ => hu _, ?_, ?_⟩
    · intro r hr; rwa [hr i u]
    · intro r hr; rwa [hr i u]

theorem exact_blocks (n k : ℕ) :
    Reliable (RetryDecision.law true) (RetryDecision.law false) n k (1/10) (9/10) ↔
    64 ≤ k := by
  rw [reliable_iff, RetryDecision.exact_minimum]

end
end FEP.Regeneration
