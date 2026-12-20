import PolicyStability
import AdaptiveRecovery

/-!
# Selection followed by execution

Select a plan once, then follow its finite tree. The planning sensor
can be different from all sensors encountered during execution.
-/

namespace FEP.MixtureRecovery
open PolicyStability AdaptiveRecovery ActiveInference PolicyDistortion PolicyTrees ObservationLoss
noncomputable section

variable {A : Type*} [Fintype A]

/-- Maximal agreement probability of two draws coupled on the plan index. -/
def overlap (p q : FiniteLaw A) : ℝ := ∑ a, min (p a) (q a)

/-- The test that attains the finite total variation. -/
def excess (p q : FiniteLaw A) (a : A) : ℝ := if q a ≤ p a then 1 else 0

theorem excess_eq (p q : FiniteLaw A) :
    average p (excess p q) - average q (excess p q) = 1 - overlap p q := by
  unfold average overlap
  rw [← p.sum_one, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  unfold excess
  split
  · rename_i h
    simp [min_eq_right h]
  · rename_i h
    simp [min_eq_left (le_of_not_ge h)]

/-- Cost of changing both mixing weights and conditional experiments.
The conditional charge uses only the common mass of the two weights. -/
theorem overlap_bound (p q : FiniteLaw A) (f g B : A → ℝ)
    (hf : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1) (hg : ∀ a, g a ∈ Set.Icc (0 : ℝ) 1)
    (hB : ∀ a, |f a - g a| ≤ B a) :
    |average p f - average q g| ≤
      1 - overlap p q + ∑ a, min (p a) (q a) * min 1 (B a) := by
  let m := fun a => min (p a) (q a)
  have hn (a : A) : 0 ≤ m a := le_min (p.nonneg a) (q.nonneg a)
  have cap (a : A) : |f a - g a| ≤ min 1 (B a) := by
    refine le_min ?_ (hB a)
    rw [abs_le]
    constructor <;> linarith [(hf a).1, (hf a).2, (hg a).1, (hg a).2]
  have residual (u : FiniteLaw A) (w : A → ℝ)
      (hw : ∀ a, w a ∈ Set.Icc (0 : ℝ) 1) (hu : ∀ a, m a ≤ u a) :
      (∑ a, (u a - m a) * w a) ∈ Set.Icc (0 : ℝ) (1 - overlap p q) := by
    constructor
    · exact Finset.sum_nonneg fun a _ => mul_nonneg (sub_nonneg.mpr (hu a)) (hw a).1
    · calc
        _ ≤ ∑ a, (u a - m a) := Finset.sum_le_sum fun a _ =>
          mul_le_of_le_one_right (sub_nonneg.mpr (hu a)) (hw a).2
        _ = _ := by rw [Finset.sum_sub_distrib, u.sum_one]; rfl
  have decomp : average p f - average q g =
      ((∑ a, (p a - m a) * f a) - ∑ a, (q a - m a) * g a) +
        ∑ a, m a * (f a - g a) := by
    unfold average
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros
    ring
  rw [decomp]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · obtain ⟨x,y⟩ := residual p f hf (fun _ => min_le_left _ _)
    obtain ⟨z,w⟩ := residual q g hg (fun _ => min_le_right _ _)
    rw [abs_le]
    constructor <;> linarith only [x,y,z,w]
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [abs_mul, abs_of_nonneg (hn a)]
    exact mul_le_mul_of_nonneg_left (cap a) (hn a)

/-- Uniform version. Conditional error is charged only when selection agrees. -/
theorem uniform_bound (p q : FiniteLaw A) (f g : A → ℝ)
    (hf : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1) (hg : ∀ a, g a ∈ Set.Icc (0 : ℝ) 1)
    (b δ : ℝ) (hb : b ≤ 1) (hB : ∀ a, |f a - g a| ≤ b)
    (hδ : 1 - overlap p q ≤ δ) : |average p f - average q g| ≤ b + (1 - b) * δ := by
  refine (overlap_bound p q f g (fun _ => b) hf hg hB).trans ?_
  simp only [min_eq_right hb, ← Finset.sum_mul]
  change 1 - overlap p q + overlap p q * b ≤ _
  linarith only [mul_le_mul_of_nonneg_left hδ (sub_nonneg.mpr hb)]

variable {X Y Z S U V W : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  [Fintype S] [Fintype V] [Fintype W]

/-- A one-step EFE selection rule over plans followed by arbitrary finite
feedback execution. No independence of successive reports is assumed. -/
theorem select_then_run (M : GenerativeModel A X Y) (G : FiniteKernel Y Z) (γ : ℝ)
    (h : FullSupport M) (k : FullSupport (report M G))
    (d : ℝ) (hd : 0 ≤ d)
    (osc : ∀ a c, 0 < M.policyPrior a → 0 < M.policyPrior c →
      γ * (distortion M G a - distortion M G c) ≤ d)
    (T : U → FiniteKernel S S) (K : U → FiniteKernel S V)
    (L : U → FiniteKernel V W) (loss : A → List V → S → ℝ)
    (hl : ∀ a history s, loss a history s ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (t : A → PolicyTree U V n) (π : FiniteLaw S)
    (b : ℝ) (hb : b ≤ 1) (hB : ∀ a, budget T K L n (t a) π ≤ b) :
    |average (policyPosterior γ M h)
        (fun a => mean π (run T K L (loss a) false n (t a) [] π)) -
      average (policyPosterior γ (report M G) k)
        (fun a => mean π (run T K L (loss a) true n (t a) [] π))| ≤
      b + (1 - b) * ((Real.exp (d / 2) - 1) / (Real.exp (d / 2) + 1)) := by
  let p := policyPosterior γ M h
  let q := policyPosterior γ (report M G) k
  refine uniform_bound p q _ _ ?_ ?_ b _ hb ?_ ?_
  · exact fun a => mean_range π _ (bounded T K L (loss a) (hl a) false n (t a) [] π)
  · exact fun a => mean_range π _ (bounded T K L (loss a) (hl a) true n (t a) [] π)
  · intro a
    rw [abs_sub_comm]
    exact (adaptive_bound T K L (loss a) (hl a) n (t a) [] π).trans (hB a)
  · rw [← excess_eq]
    apply (le_abs_self _).trans
    apply policy_bound M G γ h k d hd osc
    intro a
    unfold excess
    split <;> simp

end
end FEP.MixtureRecovery
