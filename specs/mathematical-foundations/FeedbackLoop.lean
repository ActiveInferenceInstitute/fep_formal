import FeedbackImpact

/-!
# External information under repeated state-dependent intervention

An observer can follow the memory from reports, given the initial memory.
The actuator may fail independently of the current command conditional on
this memory. Its success probability can vary with the reconstructed state.
No stationarity or affine dependence of the active kernel on action is needed.
-/
namespace FEP.FeedbackLoop
open FEP.FeedbackPaths FEP.FeedbackImpact FEP.PolicyTrees
  FEP.AdaptiveValue.Dynamic FEP.DecisionRisk FEP.FiniteInformation
  FEP.VariationalDuality Finset

noncomputable section

variable {B U O : Type*} [Fintype B] [Fintype U] [Fintype O]
variable (m : PolicyTreeModel B U O) (π ρ r : Rule B U)
  (shift : B → O → B)

/-- The action has been marginalized before the report reaches the observer. -/
def emitted (i : ℕ) (x : B) := (rows (m.observationLaw x)).predictive (π i x)

theorem emitted_mean (i : ℕ) (x : B) (f : O → ℝ) :
    expectation (emitted m π i x) f =
      expectation (π i x) (fun a => expectation (m.observationLaw x a) f) := by
  simp only [emitted, expectation, FiniteKernel.predictive_mass, rows,
    sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

def traceLaw : (i : ℕ) → B → FiniteLaw (Tape O i)
  | 0, _ => (show FiniteLaw PUnit from FiniteLaw.pointMass PUnit.unit)
  | i+1, x => (rows fun o => traceLaw i (shift x o)).joint (emitted m π i x)

theorem trace_mean (i : ℕ) (x : B) (f : Tape O (i+1) → ℝ) :
    expectation (traceLaw m π shift (i+1) x) f = expectation (emitted m π i x)
      fun o => expectation (traceLaw m π shift i (shift x o)) fun t => f (o,t) := by
  change (∑ z : O × Tape O i, emitted m π i x z.1 *
    traceLaw m π shift i (shift x z.1) z.2 * f z) = _
  rw [Fintype.sum_prod_type]
  simp only [expectation, mul_sum, ← mul_assoc]

variable (hs : ∀ x a o, m.update x a o = shift x o)

include hs in
theorem report_mean (i : ℕ) (x : B) (f : Tape O i → ℝ) :
    expectation (run m π i x) (fun z => f (reports i z)) =
      expectation (traceLaw m π shift i x) f := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [history_mean, trace_mean, emitted_mean]
    simp only [reports, hs]
    congr 1
    funext a
    congr 1
    funext o
    exact ih _ (fun t => f (o,t))

include hs in
theorem marginal (i : ℕ) (x : B) :
    (external U O i).predictive (run m π i x) = traceLaw m π shift i x := by
  classical
  apply FiniteLaw.ext_mass
  funext y
  rw [external, readout_mean, report_mean m π shift hs i x (fun t => if y = t then 1 else 0)]
  simp [expectation]

variable (h : Supported π ρ)

include h in
theorem trace_support (i : ℕ) (x : B) (z : Tape O i)
    (hz : traceLaw m π shift i x z ≠ 0) : 0 < traceLaw m ρ shift i x z := by
  induction i generalizing x with
  | zero =>
    rw [traceLaw] at hz ⊢
    exact lt_of_le_of_ne (FiniteLaw.nonneg _ _) hz.symm
  | succ i ih =>
    rw [traceLaw] at hz ⊢
    obtain ⟨ho, ht⟩ := mul_ne_zero_iff.mp hz
    exact mul_pos (predictive_relativeSupport _ _ (rows (m.observationLaw x))
      (h i x) z.1 ho) (ih (shift x z.1) z.2 ht)

def divergence (i : ℕ) (x : B) :=
  finiteKL ((external U O i).predictive (run m π i x))
    ((external U O i).predictive (run m ρ i x))

include hs h in
/-- Report KL equals the sum of successive predictive comparisons,
weighted by the actual controlled occupation law. -/
theorem chain (n : ℕ) (b : B) :
    divergence m π ρ n b = total m π (fun i x =>
      finiteKL (emitted m π i x) (emitted m ρ i x)) n b := by
  rw [divergence, marginal m π shift hs, marginal m ρ shift hs]
  induction n generalizing b with
  | zero => exact finiteKL_self _
  | succ i ih =>
    refine (finiteKL_joint_chain_of_relativeSupport (emitted m π i b) (emitted m ρ i b)
      (rows fun o => traceLaw m π shift i (shift b o))
      (rows fun o => traceLaw m ρ shift i (shift b o))
      (predictive_relativeSupport _ _ (rows (m.observationLaw b)) (h i b))
      (fun o _ => trace_support m π ρ shift h i (shift b o))).trans ?_
    rw [total]
    congr 1
    change expectation (emitted m π i b) (fun o =>
      finiteKL (traceLaw m π shift i (shift b o)) (traceLaw m ρ shift i (shift b o))) = _
    unfold step nextValue
    simp only [emitted_mean, hs, ih]

theorem total_scale (f : ℕ → B → ℝ) (c : ℝ) (n : ℕ) (b : B) :
    total m π (fun i x => c * f i x) n b = c * total m π f n b := by
  simpa only [total_const, zero_add, mul_zero] using
    total_linear m π (fun _ _ => 0) f c n b

variable (s : B → FiniteLaw O) (A : B → FiniteKernel U O)
  (w : B → ℝ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
  (hm : ∀ x a, m.observationLaw x a = ((hide (s x) (w x) (hw x)).comp (A x)).row a)

def active (i : ℕ) (x : B) := (A x).predictive (π i x)

include hm in
theorem emission (i : ℕ) (x : B) :
    emitted m π i x = (hide (s x) (w x) (hw x)).predictive (active π A i x) := by
  rw [emitted, active, ← FiniteKernel.predictive_comp]
  simp only [funext (hm x)]
  rfl

include hm hs h in
theorem decomposition (n : ℕ) (b : B) :
    divergence m π ρ n b = total m π (fun i x =>
      signal (s x) (active π A i x) (active ρ A i x) (w x)) n b := by
  rw [chain m π ρ shift hs h]
  apply congrArg (fun f => total m π f n b)
  funext i x
  rw [signal_eq _ _ _ _ (hw x), emission m π s A w hw hm, emission m ρ s A w hw hm]
  rfl

include hm hs h in
/-- Nonuniform control limits charge the divergence only where and when
the actuator is able to transmit a command. -/
theorem exposure (n : ℕ) (b : B) :
    divergence m π ρ n b ≤ total m π (fun i x =>
      w x * finiteKL (π i x) (ρ i x)) n b := by
  rw [decomposition m π ρ shift hs h s A w hw hm]
  apply total_mono
  intro i x
  rw [signal_eq _ _ _ _ (hw x)]
  exact le_trans (revealed_bound _ _ _ (predictive_relativeSupport _ _ (A x) (h i x)) _ _)
    (mul_le_mul_of_nonneg_left (contraction _ _ (A x) (h i x)) (hw x).1)

include hm hs in
theorem regret_cap (γ c : ℝ) (hγ : γ ≠ 0) (hr : Supported π r)
    (hc : ∀ x, w x ≤ c) (n : ℕ) (b : B) :
    visible m π r γ n b (external U O n) ≤
      c * (γ * (evaluate m π r γ n b - value m r γ n b)) := by
  have ht := tilted_support m π r γ hr
  rw [path_regret m π r γ hγ hr, run_kl _ _ _ ht, ← total_scale]
  exact le_trans (exposure m π _ shift hs ht s A w hw hm n b)
    (total_mono _ _ (fun _ x => mul_le_mul_of_nonneg_right (hc x) (finiteKL_nonneg _ _)) _ _)


/-- Hidden transmission can preserve exact equality without preserving the
size of the divergence. Zero transmission is the exceptional case. -/
theorem hidden_eq {D : Type*} [Fintype D] (s p q : FiniteLaw D)
    (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1) :
    (hide s t ht).predictive p = (hide s t ht).predictive q ↔ t = 0 ∨ p = q := by
  constructor
  · intro he
    by_cases hz : t = 0
    · exact Or.inl hz
    right
    apply FiniteLaw.ext_mass
    funext z
    have hm := congrArg (fun r : FiniteLaw D => r z) he
    simp only [output, FEP.Intervention.mix, add_right_inj] at hm
    exact mul_left_cancel₀ hz hm
  · rintro (rfl|rfl)
    · exact (endpoints s p).1.trans (endpoints s q).1.symm
    · rfl

include hm hs h in
/-- Zero observed KL determines the action-induced law at exactly the
visited states with positive transmission. A noninjective actuator can
make different commands produce that same law. -/
theorem silent_iff (n : ℕ) (b : B) :
    divergence m π ρ n b = 0 ↔
      OnPath m π (fun i x => w x = 0 ∨ active π A i x = active ρ A i x) n b := by
  rw [chain m π ρ shift hs h]
  apply total_zero_iff _ _ _ (fun _ _ => finiteKL_nonneg _ _)
  intro i x
  rw [finiteKL_eq_zero_iff, emission m π s A w hw hm, emission m ρ s A w hw hm,
    hidden_eq]

include hm hs h in
/-- The local support split remains valid when the trajectory law changes.
The bounds use the actual occupancy, which can itself depend on w. -/
theorem support_budget (hu : ∀ x, w x < 1) (n : ℕ) (b : B) :
    let l := fun i x => w x * linearPart (s x) (active π A i x) (active ρ A i x)
    let c := fun i x => curvature (s x) (active π A i x) (active ρ A i x)
    total m π l n b ≤ divergence m π ρ n b ∧
    divergence m π ρ n b ≤
      total m π (fun i x => l i x + (w x)^2 / (1-w x) * c i x) n b := by
  dsimp only
  rw [decomposition m π ρ shift hs h s A w hw hm]
  exact ⟨total_mono _ _ (fun _ x => linear_floor _ _ _ _ (hw x)) _ _,
    total_mono _ _ (fun _ x => mixed_bound _ _ _ _ (hw x).1 (hu x)) _ _⟩

include hs hm in
/-- Public reports suffice to certify reachable optimality if every active
kernel separates laws of commands and every state can transmit. The inverse
need not be a stochastic decoder of individual commands. -/
theorem certifies (γ : ℝ) (hγ : 0 < γ) (hr : Supported π r)
    (hp : ∀ x, 0 < w x) (hinj : ∀ x, Function.Injective (fun u => (A x).predictive u))
    (n : ℕ) (b : B) :
    visible m π r γ n b (external U O n) = 0 ↔
      evaluate m π r γ n b = value m r γ n b := by
  change divergence m π (optimal m r γ) n b = 0 ↔ _
  rw [silent_iff _ _ _ shift hs (tilted_support m π r γ hr) s A w hw hm,
    minimizes_iff _ _ _ _ hγ.ne' hr]
  have e (i : ℕ) (x : B) :
      (w x = 0 ∨ active π A i x = active (optimal m r γ) A i x) ↔
        π i x = optimal m r γ i x := by
    rw [or_iff_right (hp x).ne']
    exact (hinj x).eq_iff
  simp only [e]

theorem uniform_curvature {D : Type*} [Fintype D] (s p q : FiniteLaw D)
    (δ : ℝ) (hd : 0 < δ) (hl : ∀ y, δ ≤ s y) : curvature s p q ≤ 2 / δ := by
  have one (r : FiniteLaw D) (x : D) : r x ≤ 1 := by
    rw [← r.sum_one]
    exact single_le_sum (f := r.mass) (fun y _ => r.nonneg y) (mem_univ x)
  calc
    _ ≤ ∑ x, (p x + q x) / δ := by
      apply sum_le_sum
      intro x _
      have hp := p.nonneg x
      have hq := q.nonneg x
      rw [ite_eq_right (lt_of_lt_of_le hd (hl x)).ne']
      exact div_le_div₀ (add_nonneg hp hq) (by nlinarith [one p x, one q x]) hd (hl x)
    _ = _ := by rw [← sum_div, sum_add_distrib, p.sum_one, q.sum_one, one_add_one_eq_two]

include hm hs h in
/-- A uniform weak-effect estimate independent of the policy and its
occupation. The policies can themselves vary with the actuator. -/
theorem weak_cap (c δ : ℝ) (hd : 0 < δ) (hl : ∀ x y, δ ≤ s x y)
    (hc : ∀ x, w x ≤ c) (hu : c < 1) (n : ℕ) (b : B) :
    divergence m π ρ n b ≤ n * (c^2 / (1-c) * (2/δ)) := by
  rw [decomposition m π ρ shift hs h s A w hw hm, ← total_const m π]
  apply total_mono
  intro i x
  have hx := lt_of_le_of_lt (hc x) hu
  refine le_trans (quadratic_bound _ _ _ (fun y => lt_of_lt_of_le hd (hl x y))
    _ (hw x).1 hx) ?_
  have le : (w x)^2 / (1-w x) ≤ c^2 / (1-c) :=
    div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (hw x).1 (hc x) 2) (sub_pos.mpr hu)
      (sub_le_sub_left (hc x) _)
  exact le_trans (mul_le_mul_of_nonneg_left (uniform_curvature _ _ _ δ hd (hl x))
    (div_nonneg (sq_nonneg _) (sub_pos.mpr hx).le))
    (mul_le_mul_of_nonneg_right le (div_nonneg (by norm_num) hd.le))

section Miss

variable (p q : FiniteLaw U) (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1)

/-- A missing acknowledgment sets the next memory bit. A successful
transmission returns the command. -/
def link (U : Type*) [Fintype U] (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1) :
    PolicyTreeModel Bool U (Option U) where
  observationLaw _ := (logger (fun _ => t) (fun _ => ht)).row
  update _ _ o := o.isNone
  stageCost _ _ _ := 0

/-- Here every local transmission exposes the command perfectly.
The fraction is sharp for every horizon and every supported rule pair. -/
theorem link_exact (π ρ : Rule Bool U) (h : Supported π ρ) (n : ℕ) (b : Bool) :
    divergence (link U t ht) π ρ n b =
      t * finiteKL (run (link U t ht) π n b) (run (link U t ht) ρ n b) := by
  rw [chain _ _ _ (fun _ o => o.isNone) (fun _ _ _ => rfl) h, run_kl _ _ _ h,
    ← total_scale]
  apply congrArg (fun f => total (link U t ht) π f n b)
  funext i x
  exact independent_retention (π i x) (ρ i x) t ht

/-- A command distribution p is used only on a final retry. -/
def retry : Rule Bool U := fun i x => if i = 0 ∧ x = true then p else q

theorem retry_supported (h : ∀ a, p a ≠ 0 → 0 < q a) :
    Supported (retry p q) (fun _ _ => q) := by
  intro i x a ha
  unfold retry at ha
  split at ha
  · exact h a ha
  · exact lt_of_le_of_ne (q.nonneg a) ha.symm

theorem retry_full (h : ∀ a, p a ≠ 0 → 0 < q a) :
    finiteKL (run (link U t ht) (retry p q) 2 false)
      (run (link U t ht) (fun _ _ => q) 2 false) = (1-t) * finiteKL p q := by
  have e (x : Bool) : total (link U t ht) (retry p q)
      (fun i y => finiteKL (retry p q i y) q) 1 x = finiteKL (retry p q 0 x) q := by
    simp only [total]
    unfold step nextValue
    simp only [mean_const, add_zero]
  rw [run_kl _ _ _ (retry_supported p q h), total]
  unfold step nextValue
  simp only [e]
  have f (a : U) : expectation ((link U t ht).observationLaw false a)
      (fun o => finiteKL (retry p q 0 ((link U t ht).update false a o)) q) =
      (1-t) * finiteKL p q := by
    rw [expectation, Fintype.sum_option]
    simp [link, retry, finiteKL_self, logger, FiniteKernel.row]
  simp only [f, mean_const]
  simp [retry, finiteKL_self]

/-- The policies and update are fixed. A better link makes a retry
less likely. The observable contrast is largest at half transmission. -/
theorem retry_visible (h : ∀ a, p a ≠ 0 → 0 < q a) :
    divergence (link U t ht) (retry p q) (fun _ _ => q) 2 false =
      t * (1-t) * finiteKL p q := by
  rw [link_exact t ht _ _ (retry_supported p q h), retry_full p q t ht h, mul_assoc]

theorem retry_peak (h : ∀ a, p a ≠ 0 → 0 < q a) (hne : p ≠ q) :
    let d := divergence (link U t ht) (retry p q) (fun _ _ => q) 2 false
    d ≤ finiteKL p q / 4 ∧ (d = finiteKL p q / 4 ↔ t = 1/2) := by
  have hp := lt_of_le_of_ne (finiteKL_nonneg p q) (Ne.symm (mt (finiteKL_eq_zero_iff p q).mp hne))
  dsimp only
  rw [retry_visible p q t ht h]
  have e : finiteKL p q / 4 - t * (1-t) * finiteKL p q =
      (t - 1/2)^2 * finiteKL p q := by ring
  constructor
  · rw [← sub_nonneg, e]
    exact mul_nonneg (sq_nonneg _) hp.le
  · rw [eq_comm, ← sub_eq_zero, e, mul_eq_zero, or_iff_left hp.ne', sq_eq_zero_iff, sub_eq_zero]

end Miss

end
end FEP.FeedbackLoop
