import RetryDecision
import FepSketches.perception_action_loop

/-!
# Fixed marginals with unknown dependence

The observer must specify one decision that works for every joint law
with the given per-episode marginal under each hypothesis. The admissible
laws include a replay of one episode. A record has n+1 entries throughout.
-/
namespace FEP.FeedbackDependence
open FEP.FeedbackPaths FEP.FeedbackTesting FEP.RetryDecision FEP.VariationalDuality Finset

noncomputable section

variable {D : Type*}

def copiesOf (x : D) : (n : ℕ) → Tape D n
  | 0 => PUnit.unit
  | n+1 => (x, copiesOf x n)

/-- Only indices i ≤ n enter the definition of the marginal constraints. -/
def entry : (n i : ℕ) → Tape D (n+1) → D
  | 0, _, z => z.1
  | _+1, 0, z => z.1
  | n+1, i+1, z => entry n i z.2

theorem read_copy (x : D) (n i : ℕ) :
    entry n i (copiesOf x (n+1)) = x := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

variable [Fintype D]

def Marginals (p : FiniteLaw D) (n : ℕ) (r : FiniteLaw (Tape D (n+1))) : Prop :=
  ∀ i ≤ n, ∀ f : D → ℝ, expectation r (fun z => f (entry n i z)) = expectation p f

def repeatLaw (p : FiniteLaw D) (n : ℕ) : FiniteLaw (Tape D (n+1)) := by
  classical
  exact p.map (fun x => copiesOf x (n+1))

theorem replay_mean (p : FiniteLaw D) (n : ℕ) (v : Tape D (n+1) → ℝ) :
    expectation (repeatLaw p n) v = expectation p (fun x => v (copiesOf x (n+1))) := by
  classical
  exact FEP.PerceptionActionLoop.finiteLawMapSum _ _ _

theorem repeat_marginals (p : FiniteLaw D) (n : ℕ) : Marginals p n (repeatLaw p n) := by
  intro i _ f
  rw [replay_mean]
  simp only [read_copy]

theorem independent_marginals (p : FiniteLaw D) (n : ℕ) :
    Marginals p n (sample p (n+1)) := by
  have first (k : ℕ) (f : D → ℝ) :
      expectation (sample p (k+1)) (fun z => f z.1) = expectation p f := by
    change (∑ z : D × Tape D k, p z.1 * sample p k z.2 * f z.1) = _
    rw [Fintype.sum_prod_type]
    simp only [← sum_mul, ← mul_sum, (sample p k).sum_one, mul_one, expectation]
  induction n with
  | zero =>
    intro i _ f
    exact first 0 f
  | succ n ih =>
    intro i hi f
    cases i with
    | zero => exact first (n+1) f
    | succ i =>
      exact (ignore_one p (n+1) (fun z => f (entry n i z))).trans (ih i (by omega) f)

def Robust (p q : FiniteLaw D) (n : ℕ) (α β : ℝ) : Prop :=
  ∃ v : Tape D (n+1) → ℝ, (∀ z, 0 ≤ v z ∧ v z ≤ 1) ∧
    (∀ r, Marginals q n r → expectation r v ≤ α) ∧
    (∀ r, Marginals p n r → β ≤ expectation r v)

def Single (p q : FiniteLaw D) (α β : ℝ) : Prop :=
  ∃ u : D → ℝ, (∀ x, 0 ≤ u x ∧ u x ≤ 1) ∧
    expectation q u ≤ α ∧ β ≤ expectation p u

/-- Sharp for every rate pair. A replay defeats every extra gain.
A decision on the first entry attains every single-episode guarantee. -/
theorem robust_iff (p q : FiniteLaw D) (n : ℕ) (α β : ℝ) :
    Robust p q n α β ↔ Single p q α β := by
  constructor
  · rintro ⟨v, hv, hq, hp⟩
    refine ⟨fun x => v (copiesOf x (n+1)), fun _ => hv _, ?_, ?_⟩
    · rw [← replay_mean]
      exact hq _ (repeat_marginals q n)
    · rw [← replay_mean]
      exact hp _ (repeat_marginals p n)
  · rintro ⟨u, hu, hq, hp⟩
    refine ⟨fun z => u (entry n 0 z), fun _ => hu _, ?_, ?_⟩
    · intro r hr
      rwa [hr 0 (Nat.zero_le n) u]
    · intro r hr
      rwa [hr 0 (Nat.zero_le n) u]

def oneTest (z : Episode) : ℝ := if tag z = some false then 4/5 else 0

theorem one_mean (c : Bool) :
    expectation (law c) oneTest = (left c:ℝ) / 50 := by
  have h := tag_mean c (fun o => if o = some false then 4/5 else 0)
  norm_num at h
  unfold oneTest
  linarith

theorem one_threshold :
    Threshold (law true) (law false) oneTest (8/5) := by
  intro z
  have h := local_ratio z
  have hn := (law false).nonneg z
  unfold oneTest
  cases he : tag z with
  | none => norm_num [he, den, num] at h ⊢; linarith
  | some a =>
    cases a with
    | false =>
      norm_num [he, den, num] at h
      constructor <;> intro <;> exfalso <;> linarith
    | true =>
      norm_num [he, den, num] at h
      constructor
      · intro; exfalso; linarith
      · intro; rfl

/-- The sharp power with 10% false positives and arbitrary dependence
is 16%, for every positive number of episodes in the record. -/
theorem robust_retry (n : ℕ) (β : ℝ) :
    Robust (law true) (law false) n (1/10) β ↔ β ≤ 4/25 := by
  rw [robust_iff]
  have hv (z : Episode) : 0 ≤ oneTest z ∧ oneTest z ≤ 1 := by
    unfold oneTest
    split <;> norm_num
  have he : expectation (law false) oneTest = 1/10 := by rw [one_mean]; norm_num [left]
  have ht := threshold_certificate _ _ oneTest _ _ (by norm_num) hv one_threshold he β
  rw [one_mean] at ht
  norm_num [left] at ht
  exact ht

end
end FEP.FeedbackDependence
