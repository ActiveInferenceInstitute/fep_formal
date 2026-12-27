import FeedbackLoop

/-!
# Finite-sample testing of observable policy differences

A binary decision is a stochastic kernel on a tape of independent episodes.
The lower bound is necessary, without restrictions on the testing algorithm.
The likelihood-ratio certificate is sufficient for optimality at its attained
false-positive rate. It permits randomization on atoms at the cutoff.
-/
namespace FEP.FeedbackTesting
open FEP.FeedbackPaths FEP.FeedbackImpact FEP.FeedbackLoop FEP.PolicyTrees
  FEP.AdaptiveValue.Dynamic FEP.DecisionRisk FEP.FiniteInformation
  FEP.VariationalDuality Finset InformationTheory

noncomputable section

variable {D : Type*} [Fintype D] (p q : FiniteLaw D)

/-- One alphabet element can itself be a whole controlled trajectory. -/
def sample : (k : ℕ) → FiniteLaw (Tape D k)
  | 0 => (show FiniteLaw PUnit from FiniteLaw.pointMass PUnit.unit)
  | k+1 => (rows fun _ => sample k).joint p

theorem sample_support (h : ∀ x, p x ≠ 0 → 0 < q x) (k : ℕ)
    (z : Tape D k) (hz : sample p k z ≠ 0) : 0 < sample q k z := by
  induction k with
  | zero =>
    rw [sample] at hz ⊢
    exact lt_of_le_of_ne (FiniteLaw.nonneg _ _) hz.symm
  | succ k ih =>
    rw [sample] at hz ⊢
    obtain ⟨hx, ht⟩ := mul_ne_zero_iff.mp hz
    exact mul_pos (h z.1 hx) (ih z.2 ht)

theorem sample_kl (h : ∀ x, p x ≠ 0 → 0 < q x) (k : ℕ) :
    finiteKL (sample p k) (sample q k) = k * finiteKL p q := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact finiteKL_self (sample p 0)
  | succ k ih =>
    refine (finiteKL_joint_chain_of_relativeSupport p q
      (rows fun _ => sample p k) (rows fun _ => sample q k) h
      (fun _ _ => sample_support p q h k)).trans ?_
    change finiteKL p q + expectation p (fun _ => finiteKL (sample p k) (sample q k)) = _
    rw [mean_const, ih, Nat.cast_succ]
    ring

/-- The tangent to f at a positive likelihood ratio, including zero atoms. -/
theorem tangent (a b r : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < r)
    (hs : a ≠ 0 → 0 < b) :
    a * Real.log r + b * (1-r) ≤ b * klFun (a/b) := by
  by_cases hz : b = 0
  · have he : a = 0 := by
      by_contra hn
      exact (hs hn).ne' hz
    simp [he,hz]
  have hp := lt_of_le_of_ne hb (Ne.symm hz)
  by_cases he : a = 0
  · simp only [he, zero_mul, zero_add, zero_div, klFun_apply, sub_zero, mul_one]
    nlinarith
  have hn := mul_nonneg (mul_nonneg hb hr.le)
    (klFun_nonneg (div_nonneg ha (mul_nonneg hb hr.le)))
  rw [klFun_apply, Real.log_div he (mul_pos hp hr).ne', Real.log_mul hz hr.ne'] at hn
  rw [klFun_apply, Real.log_div he hz]
  field_simp at hn ⊢
  linarith

/-- For a target odds ratio r, the hit rate is at least r/(1+r)
and the false-positive rate at most 1/(1+r). -/
def Separates (a b : FiniteLaw Bool) (r : ℝ) : Prop :=
  r ≤ (1+r) * a true ∧ (1+r) * b true ≤ 1

theorem binary_floor (a b : FiniteLaw Bool) (r : ℝ) (hr : 1 ≤ r)
    (h : ∀ x, a x ≠ 0 → 0 < b x) (hs : Separates a b r) :
    (r-1) * Real.log r ≤ (1+r) * finiteKL a b := by
  have hp : 0 < r := by linarith
  have ht := tangent _ _ r (a.nonneg true) (b.nonneg true) hp (h true)
  have hf := tangent _ _ r⁻¹ (a.nonneg false) (b.nonneg false) (inv_pos.mpr hp) (h false)
  rw [Real.log_inv] at hf
  have sa := a.sum_one
  have sb := b.sum_one
  rw [Fintype.sum_bool] at sa sb
  rw [finiteKL, Fintype.sum_bool]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add ht hf) (by linarith : 0 ≤ 1+r))
  rw [show a false = 1 - a true by linarith, show b false = 1 - b true by linarith]
  have e : 0 ≤ (1+r) * (b true * (1-r) + (1-b true) * (1-r⁻¹)) := by
    have h1 := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hs.2)
    have h2 := mul_nonneg (by linarith : 0 ≤ 1+r) h1
    field_simp
    linarith
  linarith [mul_le_mul_of_nonneg_right hs.1 (Real.log_nonneg hr)]

theorem necessary (h : ∀ x, p x ≠ 0 → 0 < q x) (k : ℕ)
    (test : FiniteKernel (Tape D k) Bool) (r : ℝ) (hr : 1 ≤ r)
    (hs : Separates (test.predictive (sample p k)) (test.predictive (sample q k)) r) :
    (r-1) * Real.log r ≤ (1+r) * (k * finiteKL p q) := by
  rw [← sample_kl p q h]
  exact le_trans (binary_floor _ _ r hr
    (predictive_relativeSupport _ _ test (sample_support _ _ h k)) hs)
    (mul_le_mul_of_nonneg_left (contraction _ _ test (sample_support _ _ h k)) (by linarith))

/-- Likelihood-ratio comparison. A tie may take any probability in [0,1]. -/
def Threshold (u : D → ℝ) (c : ℝ) : Prop :=
  ∀ x, (c * q x < p x → u x = 1) ∧ (p x < c * q x → u x = 0)

theorem most_powerful (u v : D → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (ht : Threshold p q u c) (hv : ∀ x, 0 ≤ v x ∧ v x ≤ 1)
    (hq : expectation q v ≤ expectation q u) :
    expectation p v ≤ expectation p u := by
  have hlocal (x : D) : p x * v x - c * (q x * v x) ≤ p x * u x - c * (q x * u x) := by
    rcases lt_trichotomy (c*q x) (p x) with h|h|h
    · rw [(ht x).1 h]
      nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr (hv x).2)]
    · rw [← h]
      exact le_of_eq (by ring)
    · rw [(ht x).2 h]
      nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (hv x).1]
  have hh : expectation p v - c * expectation q v ≤ expectation p u - c * expectation q u := by
    simp only [expectation, mul_sum, ← sum_sub_distrib]
    exact sum_le_sum fun x _ => hlocal x
  linarith [mul_le_mul_of_nonneg_left hq hc]


variable {B U O : Type*} [Fintype B] [Fintype U] [Fintype O]
  (m : PolicyTreeModel B U O) (π ρ : Rule B U) (n : ℕ) (b : B)

/-- A lower bound for any randomized test on independently reset episodes. -/
theorem episode_limit (h : Supported π ρ) (k : ℕ)
    (test : FiniteKernel (Tape (Tape O n) k) Bool) (r : ℝ) (hr : 1 ≤ r)
    (hs : Separates (test.predictive (sample ((external U O n).predictive (run m π n b)) k))
      (test.predictive (sample ((external U O n).predictive (run m ρ n b)) k)) r) :
    (r-1) * Real.log r ≤ (1+r) * (k * divergence m π ρ n b) :=
  necessary _ _ (predictive_relativeSupport _ _ (external U O n)
    (run_support m π ρ h n b)) k test r hr hs

/-- A fixed reliability target imposes an inverse-quadratic requirement
on independent episode count at fixed horizon and passive support floor. -/
theorem weak_limit_test (shift : B → O → B) (hs : ∀ x a o, m.update x a o = shift x o)
    (h : Supported π ρ) (s : B → FiniteLaw O) (A : B → FiniteKernel U O)
    (w : B → ℝ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
    (hm : ∀ x a, m.observationLaw x a = ((hide (s x) (w x) (hw x)).comp (A x)).row a)
    (c δ : ℝ) (hd : 0 < δ) (hl : ∀ x y, δ ≤ s x y)
    (hc : ∀ x, w x ≤ c) (hu : c < 1) (k : ℕ)
    (test : FiniteKernel (Tape (Tape O n) k) Bool) (r : ℝ) (hr : 1 ≤ r)
    (he : Separates (test.predictive (sample ((external U O n).predictive (run m π n b)) k))
      (test.predictive (sample ((external U O n).predictive (run m ρ n b)) k)) r) :
    (r-1) * Real.log r ≤ (1+r) * (k * (n * (c^2 / (1-c) * (2/δ)))) := by
  refine le_trans (episode_limit m π ρ n b h k test r hr he) ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (weak_cap m π ρ shift hs h s A w hw hm c δ hd hl hc hu n b)
      (Nat.cast_nonneg _)) (by linarith)

def observedRetry (p q : FiniteLaw U) (w : ℝ) (hw : 0 ≤ w ∧ w ≤ 1) :=
  (external U (Option U) 2).predictive (run (link U w hw) (retry p q) 2 false)

/-- The two-stage retry task at 90% power and 10% false positives. -/
theorem retry_limit (p q : FiniteLaw U) (w : ℝ) (hw : 0 ≤ w ∧ w ≤ 1)
    (h : ∀ a, p a ≠ 0 → 0 < q a) (k : ℕ)
    (test : FiniteKernel (Tape (Tape (Option U) 2) k) Bool)
    (hs : Separates (test.predictive (sample (observedRetry p q w hw) k))
      (test.predictive (sample (observedRetry q q w hw) k)) 9) :
    4 / 5 * Real.log 9 ≤ k * (w * (1-w) * finiteKL p q) := by
  have eq : retry q q = fun _ _ => q := by funext i x; simp [retry]
  unfold observedRetry at hs
  rw [eq] at hs
  have e := episode_limit (link U w hw) _ _ 2 false (retry_supported p q h)
    k test 9 (by norm_num) hs
  rw [retry_visible p q w hw h] at e
  linarith

/-- A threshold attaining the budget dominates every feasible randomized
decision. This also covers shared zeros and atoms with tied likelihoods. -/
theorem threshold_certificate (u : D → ℝ) (c α : ℝ) (hc : 0 ≤ c)
    (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (ht : Threshold p q u c)
    (he : expectation q u = α) :
    ∀ β : ℝ, (∃ v : D → ℝ, (∀ x, 0 ≤ v x ∧ v x ≤ 1) ∧
      expectation q v ≤ α ∧ β ≤ expectation p v) ↔ β ≤ expectation p u := by
  intro β
  constructor
  · rintro ⟨v,hv,hq,hp⟩
    exact le_trans hp (most_powerful p q u v c hc ht hv (by rwa [he]))
  · exact fun h => ⟨u,hu,he.le,h⟩


/-- Lift a threshold from a count statistic to individual samples when
the conditional weights within a count class agree under both laws.
Null samples can be given any decision. -/
theorem lift_threshold {Z : Type*} [Fintype Z] (P Q : FiniteLaw Z)
    (f : D → Z) (v : Z → ℝ) (c : ℝ) (ht : Threshold P Q v c)
    (weight : D → ℝ) (hw : ∀ x, 0 ≤ weight x)
    (hp : ∀ x, p x = P (f x) * weight x) (hq : ∀ x, q x = Q (f x) * weight x) :
    Threshold p q (v ∘ f) c := by
  intro x
  rw [hp, hq, ← mul_assoc]
  constructor
  · intro hx
    apply (ht (f x)).1
    exact lt_of_not_ge (fun e => hx.not_ge (mul_le_mul_of_nonneg_right e (hw x)))
  · intro hx
    apply (ht (f x)).2
    exact lt_of_not_ge (fun e => hx.not_ge (mul_le_mul_of_nonneg_right e (hw x)))

def Possible (k : ℕ) (α β : ℝ) : Prop :=
  ∃ v : Tape D k → ℝ, (∀ x, 0 ≤ v x ∧ v x ≤ 1) ∧
    expectation (sample q k) v ≤ α ∧ β ≤ expectation (sample p k) v

theorem ignore_one (k : ℕ) (u : Tape D k → ℝ) :
    expectation (sample p (k+1)) (fun z => u z.2) = expectation (sample p k) u := by
  change (∑ z : D × Tape D k, p z.1 * sample p k z.2 * u z.2) = _
  rw [Fintype.sum_prod_type]
  simp only [mul_assoc, ← mul_sum, ← sum_mul, p.sum_one, one_mul, expectation]

/-- The decision can ignore additional independent episodes. -/
theorem possible_mono (α β : ℝ) {k l : ℕ} (e : k ≤ l)
    (h : Possible p q k α β) : Possible p q l α β := by
  induction e with
  | refl => exact h
  | @step l _ ih =>
    obtain ⟨v,hv,hq,hp⟩ := ih
    exact ⟨fun z => v z.2, fun z => hv z.2, by rwa [ignore_one], by rwa [ignore_one]⟩

/-- Bracketing two consecutive sample counts certifies the exact minimum. -/
theorem sample_boundary (k : ℕ) (α β : ℝ)
    (lo : Tape D k → ℝ) (hi : Tape D (k+1) → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (ht : Threshold (sample p k) (sample q k) lo c)
    (he : expectation (sample q k) lo = α)
    (hl : expectation (sample p k) lo < β)
    (hu : ∀ x, 0 ≤ hi x ∧ hi x ≤ 1)
    (ha : expectation (sample q (k+1)) hi ≤ α)
    (hb : β ≤ expectation (sample p (k+1)) hi) (l : ℕ) :
    Possible p q l α β ↔ k+1 ≤ l := by
  constructor
  · intro h
    by_contra! hlt
    obtain ⟨v,hv,hq,hp⟩ := possible_mono p q α β (Nat.le_of_lt_succ hlt) h
    exact hl.not_ge (le_trans hp
      (most_powerful _ _ _ _ _ hc ht hv (by rwa [he])))
  · intro h
    exact possible_mono p q α β h ⟨hi,hu,ha,hb⟩

end
end FEP.FeedbackTesting
