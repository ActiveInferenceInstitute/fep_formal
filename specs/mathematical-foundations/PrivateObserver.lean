import RobustThreshold

/-!
# Filtering an action-dependent memory from reports

The state can include a private delay queue. Keep a row of unnormalized
state masses. Propagate and sum before normalizing, so a zero-probability
prefix never needs a posterior convention. The clock counts decisions left.
-/
namespace FEP.PrivateObserver
open FEP.PolicyTrees FEP.AdaptiveValue.Dynamic FEP.FeedbackPaths
  FEP.VariationalDuality FEP.FiniteInformation FEP.RobustThreshold Finset

noncomputable section
open scoped Classical

variable {B U O : Type*} [Fintype B] [Fintype U] [Fintype O]
variable (m : PolicyTreeModel B U O) (π ρ : Rule B U)

def advance (i : ℕ) (μ : B → ℝ) (o : O) (y : B) : ℝ :=
  ∑ x, μ x * ∑ a, π i x a * m.observationLaw x a o *
    (if m.update x a o = y then 1 else 0)

theorem advance_nonneg (i : ℕ) (μ : B → ℝ) (h : ∀ x, 0 ≤ μ x) (o : O) (y : B) :
    0 ≤ advance m π i μ o y := by
  refine sum_nonneg fun x _ => mul_nonneg (h x) (sum_nonneg fun a _ => ?_)
  exact mul_nonneg (mul_nonneg ((π i x).nonneg a) ((m.observationLaw x a).nonneg o))
    (by split <;> norm_num)

/-- Duality of a forward update and a backward continuation. -/
theorem dual (i : ℕ) (μ : B → ℝ) (o : O) (v : B → ℝ) :
    (∑ y, advance m π i μ o y * v y) =
      ∑ x, μ x * ∑ a, π i x a * m.observationLaw x a o * v (m.update x a o) := by
  unfold advance
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum, sum_comm]
  simp

theorem mass (i : ℕ) (μ : B → ℝ) (o : O) :
    ∑ y, advance m π i μ o y = ∑ x, μ x * FeedbackLoop.emitted m π i x o := by
  simpa only [mul_one, FeedbackLoop.emitted, FiniteKernel.predictive_mass, rows]
    using dual m π i μ o (fun _ => 1)

theorem conserve (i : ℕ) (μ : B → ℝ) :
    ∑ o, ∑ y, advance m π i μ o y = ∑ x, μ x := by
  simp only [mass]
  rw [sum_comm]
  simp only [← mul_sum, FiniteLaw.sum_one, mul_one]

def normalize (μ : B → ℝ) (hn : ∀ x, 0 ≤ μ x) (h : 0 < ∑ x, μ x) : FiniteLaw B where
  mass x := μ x / ∑ y, μ y
  nonneg x := div_nonneg (hn x) h.le
  sum_one := by rw [← sum_div, div_self h.ne']

theorem conditional (i : ℕ) (μ : B → ℝ) (hn : ∀ x, 0 ≤ μ x) (o : O)
    (h : 0 < ∑ y, advance m π i μ o y) (v : B → ℝ) :
    (∑ y, advance m π i μ o y) *
      expectation (normalize _ (advance_nonneg m π i μ hn o) h) v =
      ∑ x, μ x * ∑ a, π i x a * m.observationLaw x a o * v (m.update x a o) := by
  rw [← dual, expectation, mul_sum]
  apply sum_congr rfl
  intro y _
  simp only [normalize, ← mul_assoc, mul_div_cancel₀ _ h.ne']

def trace : (n : ℕ) → (B → ℝ) → Tape O n → ℝ
  | 0, μ, _ => ∑ x, μ x
  | n+1, μ, z => trace n (advance m π n μ z.1) z.2

def observed (n : ℕ) (x : B) : FiniteLaw (Tape O n) :=
  (external U O n).predictive (run m π n x)

/-- Disintegrate by the latent command that preceded the first report. -/
theorem cons_observed (n : ℕ) (x : B) (o : O) (z : Tape O n) :
    observed m π (n+1) x (o,z) =
      ∑ a, π n x a * m.observationLaw x a o * observed m π n (m.update x a o) z := by
  have h : observed m π (n+1) x (o,z) =
      expectation (run m π (n+1) x) (fun w =>
        if o = (reports (n+1) w).1 ∧ z = (reports (n+1) w).2 then 1 else 0) := by
    rw [observed, external]
    refine (readout_mean (run m π (n+1) x) (reports (n+1)) (o,z)).trans ?_
    congr 1
    funext w
    have e : ((o,z) : O × Tape O n) = reports (n+1) w ↔
        o = (reports (n+1) w).1 ∧ z = (reports (n+1) w).2 := Prod.mk.injEq .. |>.to_iff
    apply if_congr e <;> rfl
  rw [h, history_mean, expectation]
  apply sum_congr rfl
  intro a _
  rw [mul_assoc]
  congr 1
  rw [expectation, sum_eq_single o]
  · rw [observed, external, readout_mean]
    simp [reports]
  · intro y _ hy
    simp [reports, Ne.symm hy, expectation]
  · simp

/-- Equality for every record with the full-history projection,
including impossible reports and private updates. -/
theorem unroll (n : ℕ) (μ : B → ℝ) (z : Tape O n) :
    trace m π n μ z = ∑ x, μ x * observed m π n x z := by
  induction n generalizing μ with
  | zero =>
    cases z
    have e (x : B) : observed m π 0 x PUnit.unit = 1 := by
      have h := (observed m π 0 x).sum_one
      change (∑ z : PUnit, observed m π 0 x z) = 1 at h
      exact (Fintype.sum_unique _).symm.trans h
    simp only [trace, e, mul_one]
  | succ n ih =>
    rw [trace, ih, dual]
    apply sum_congr rfl
    intro x _
    exact congrArg (μ x * ·) (cons_observed m π n x z.1 z.2).symm

def start (b x : B) : ℝ := if b = x then 1 else 0

theorem filter_exact (n : ℕ) (b : B) (z : Tape O n) :
    trace m π n (start b) z = observed m π n b z := by
  rw [unroll]
  simp [start]

/-- The public-memory formula is recovered exactly in its special case. -/
theorem public_memory (shift : B → O → B) (h : ∀ x a o, m.update x a o = shift x o)
    (n : ℕ) (b : B) (z : Tape O n) :
    trace m π n (start b) z = FeedbackLoop.traceLaw m π shift n b z := by
  rw [filter_exact, observed, FeedbackLoop.marginal m π shift h]

theorem no_test (n : ℕ) (b : B) :
    (∀ v : Tape O n → ℝ, (∀ z, 0 ≤ v z ∧ v z ≤ 1) →
      expectation (observed m π n b) v ≤ expectation (observed m ρ n b) v) ↔
      ∀ z, trace m π n (start b) z = trace m ρ n (start b) z := by
  rw [indistinguishable]
  simp only [filter_exact]
  exact ⟨fun e z => by rw [e], fun e => FiniteLaw.ext_mass (funext e)⟩

/-- Operational optimality requires that equality of public experiments
identify these two full path laws. Off-path commands need not agree. -/
theorem identifies_optimum (r : Rule B U) (γ : ℝ) (hg : 0 < γ) (hs : Supported π r)
    (n : ℕ) (b : B)
    (faithful : observed m π n b = observed m (optimal m r γ) n b →
      run m π n b = run m (optimal m r γ) n b) :
    (∀ v : Tape O n → ℝ, (∀ z, 0 ≤ v z ∧ v z ≤ 1) →
      expectation (observed m π n b) v ≤ expectation (observed m (optimal m r γ) n b) v) ↔
      evaluate m π r γ n b = value m r γ n b := by
  rw [indistinguishable, ← sub_eq_zero (a := evaluate m π r γ n b), ← mul_eq_zero_iff_left hg.ne',
    path_regret m π r γ hg.ne' hs, finiteKL_eq_zero_iff]
  exact ⟨faithful, fun e => by unfold observed; rw [e]⟩
/-- A decoder on supported action-report pairs suffices even when the
update uses the command. -/
theorem decoded (n : ℕ) (b : B) (read : B → O → U)
    (hd : ∀ x a o, 0 < m.observationLaw x a o → read x o = a)
    (e : observed m π n b = observed m ρ n b) :
    run m π n b = run m ρ n b := by
  let K := FiniteKernel.deterministic (decode m read n b)
  have back (v : Rule B U) : K.predictive (observed m v n b) = run m v n b :=
    undo_map _ _ _ (decode_run m v n b read hd)
  exact (back π).symm.trans ((congrArg K.predictive e).trans (back ρ))

/-- The sensor reads the previous command. The current command affects
the next memory only. -/
def delay (U : Type*) [Fintype U] [DecidableEq U] : PolicyTreeModel U U U where
  observationLaw b _ := FiniteLaw.pointMass b
  update _ a _ := a
  stageCost _ _ _ := 0

variable [DecidableEq U]

theorem first (p : FiniteLaw U) (b o : U) :
    observed (delay U) (fun _ _ => p) 1 b (o,PUnit.unit) =
      if b = o then 1 else 0 := by
  have he (a : U) : observed (delay U) (fun _ _ => p) 0 a PUnit.unit = 1 :=
    (Fintype.sum_unique (fun z : PUnit => observed (delay U) (fun _ _ => p) 0 a z)).symm.trans
      (observed (delay U) (fun _ _ => p) 0 a).sum_one
  refine (cons_observed (delay U) (fun _ _ => p) 0 b o PUnit.unit).trans ?_
  simp only [he, mul_one]
  simp [delay, FiniteLaw.pointMass, eq_comm, p.sum_one]

theorem second (p : FiniteLaw U) (b o : U) :
    observed (delay U) (fun _ _ => p) 2 b (b,o,PUnit.unit) = p o := by
  refine (cons_observed (delay U) (fun _ _ => p) 1 b b (o,PUnit.unit)).trans ?_
  trans ∑ a, p a * (if a = o then 1 else 0)
  · apply sum_congr rfl
    intro a _
    rw [← first p a o]
    have e : (delay U).observationLaw b a b = 1 := by simp [delay, FiniteLaw.pointMass]
    rw [e, mul_one]
    rfl
  · simp

theorem identified_after_delay (p q : FiniteLaw U) (b : U) :
    observed (delay U) (fun _ _ => p) 2 b = observed (delay U) (fun _ _ => q) 2 b ↔ p = q := by
  constructor
  · intro e
    apply FiniteLaw.ext_mass
    funext o
    exact (second p b o).symm.trans ((congrArg (fun u : FiniteLaw (Tape U 2) =>
      u (b,o,PUnit.unit)) e).trans (second q b o))
  · rintro rfl
    rfl

omit [DecidableEq U] in
/-- With a decoder, any nonzero regularized gap has a witness on
reports alone. This is a population comparison of two known laws. -/
theorem witness (r : Rule B U) (γ : ℝ) (hg : 0 < γ) (hs : Supported π r)
    (n : ℕ) (b : B) (read : B → O → U)
    (hd : ∀ x a o, 0 < m.observationLaw x a o → read x o = a)
    (h : evaluate m π r γ n b ≠ value m r γ n b) :
    ∃ v : Tape O n → ℝ, (∀ z, 0 ≤ v z ∧ v z ≤ 1) ∧
      expectation (observed m (optimal m r γ) n b) v < expectation (observed m π n b) v := by
  by_contra! no
  exact h ((identifies_optimum m π r γ hg hs n b
    (decoded m π _ n b read hd)).mp no)

end
end FEP.PrivateObserver
