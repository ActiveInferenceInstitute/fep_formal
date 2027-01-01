import Planning
import InformationMargins

/-!
# Planning with recomputed information gain

The stage score is the catalog expected free energy at the belief held by
each planner. Linearize the score and the continuation together. Opposite
changes in those terms can cancel before taking a range. The remainder is
a single predictive divergence. Only the reference marginal needs full support.
-/

namespace FilterActions.InformationPlanning

open FEP FEP.ControlledMarkov FEP.ActiveInference FEP.FiniteInformation
open FEP.FiniteMarkovDynamics FEP.VariationalDuality FEP.TemporalInference
open InformationMargins Finset

variable {B C A S Y : Type*} [Fintype B] [Fintype C] [Fintype A] [Fintype S] [Fintype Y]

/-- A finite index can encode a history or a belief. Exact Bayesian
updating is a separate condition on this map. -/
structure Chart (B A S Y : Type*) [Fintype S] where
  law : B → FiniteLaw S
  step : B → A → Y → B

variable (G : GenerativeModel A S Y) (P : Chart B A S Y) (Q : Chart C A S Y)

def node (b : B) : GenerativeModel A S Y := { G with initialState := P.law b }

noncomputable def planner : SophisticatedEFEModel B A Y where
  observationLaw b a := predictedOutcome (node G P b) a
  update := P.step
  stageEFE _ b a := expectedFreeEnergy (node G P b) a

/-- A reference observer estimates how much each current state contributes
to the continuation by averaging over the outcome channel. -/
noncomputable def combined (a : A) (v : Y → ℝ) (s : S) : ℝ :=
  tangent G a s + expectation ((channel G a).row s) v

theorem decomposition (a : A) (v : Y → ℝ) (q : FiniteLaw S)
    (pref : ∀ y, 0 < G.preferences y) (pos : ∀ y, 0 < predictedOutcome G a y) :
    score G a q - expectedFreeEnergy G a +
      (expectation ((channel G a).predictive q) v - expectation (predictedOutcome G a) v) =
    expectation q (combined G a v) - expectation G.initialState (combined G a v) +
      finiteKL ((channel G a).predictive q) (predictedOutcome G a) := by
  rw [tangent_identity G a q pref pos, ← tangent_at_base G a pref pos,
    ← base_prediction G a, expectation_predictive, expectation_predictive]
  simp only [combined, expectation, mul_add, sum_add_distrib]
  ring

variable [Nonempty A]

noncomputable def future (n : ℕ) (b : B) (a : A) (y : Y) :=
  sophisticatedEFEValue (planner G P) n (P.step b a y)

theorem drift_identity (n : ℕ) (b : B) (c : C) (a : A)
    (pref : ∀ y, 0 < G.preferences y)
    (pos : ∀ y, 0 < predictedOutcome (node G P b) a y) :
    let f := combined (node G P b) a (future G P n b a)
    Planning.drift (planner G P) (planner G Q) n b c a =
      expectation (Q.law c) f - expectation (P.law b) f +
      finiteKL (predictedOutcome (node G Q c) a) (predictedOutcome (node G P b) a) := by
  have hd := decomposition (node G P b) a (future G P n b a) (Q.law c) pref pos
  have hq : (channel (node G P b) a).predictive (Q.law c) =
      predictedOutcome (node G Q c) a := base_prediction (node G Q c) a
  rw [hq] at hd
  exact hd

variable [Nonempty S]

noncomputable def lower (f : S → ℝ) := univ.inf' univ_nonempty f
noncomputable def upper (f : S → ℝ) := univ.sup' univ_nonempty f
noncomputable def width (f : S → ℝ) := upper f - lower f

theorem between (f : S → ℝ) (s : S) : f s ∈ Set.Icc (lower f) (upper f) :=
  ⟨inf'_le _ (mem_univ _), le_sup' _ (mem_univ _)⟩

noncomputable def charge (a : A) (v : Y → ℝ) (r : ℝ) :=
  width (combined G a v) * r

noncomputable def remainder (a : A) (r : ℝ) :=
  ∑ y, (width (fun s ↦ channel G a s y) * r)^2 / predictedOutcome G a y

variable (radius : ℕ → B → C → ℝ)

/-- The argument n counts choices remaining after the proposed action. -/
noncomputable def low : Planning.Offset B C A :=
  fun n b c a ↦ -charge (node G P b) a (future G P n b a) (radius (n+1) b c)

noncomputable def high : Planning.Offset B C A :=
  fun n b c a ↦ charge (node G P b) a (future G P n b a) (radius (n+1) b c) +
    remainder (node G P b) a (radius (n+1) b c)

theorem local_bounds (n : ℕ) (b : B) (c : C) (a : A)
    (pref : ∀ y, 0 < G.preferences y)
    (pos : ∀ y, 0 < predictedOutcome (node G P b) a y)
    (hr : totalVariation (P.law b) (Q.law c) ≤ radius (n+1) b c) :
    Planning.drift (planner G P) (planner G Q) n b c a ∈
      Set.Icc (low G P radius n b c a) (high G P radius n b c a) := by
  let M := node G P b
  let K := channel M a
  let f := combined M a (future G P n b a)
  have linear := PolicyMargins.score_bound (P.law b) (Q.law c) f (between f)
  obtain ⟨s⟩ := (inferInstance : Nonempty S)
  have hw : 0 ≤ width f := sub_nonneg.mpr ((between f s).1.trans (between f s).2)
  have ht := abs_le.mp (linear.trans (mul_le_mul_of_nonneg_left hr hw))
  have hk := predictive_KL_bound (P.law b) (Q.law c) K
    (fun y ↦ lower (fun x ↦ K x y)) (fun y ↦ upper (fun x ↦ K x y))
    (fun x y ↦ between (fun z ↦ K z y) x) (by
      change ∀ y, 0 < (channel M a).predictive M.initialState y
      rw [base_prediction]
      exact pos) hr
  have hp : K.predictive (P.law b) = predictedOutcome M a := base_prediction M a
  have hq : K.predictive (Q.law c) = predictedOutcome (node G Q c) a :=
    base_prediction (node G Q c) a
  rw [hp, hq] at hk
  rw [drift_identity G P Q n b c a pref pos]
  exact ⟨ht.1.trans (le_add_of_nonneg_right (finiteKL_nonneg _ _)), add_le_add ht.2 hk⟩

/-- A relation need only cover the children reached with positive
probability under the second planner. -/
structure Tracks (R : ℕ → B → C → Prop) : Prop where
  preferences : ∀ y, 0 < G.preferences y
  support : ∀ n b c, R (n+1) b c → ∀ a y, 0 < predictedOutcome (node G P b) a y
  distance : ∀ n b c, R (n+1) b c → totalVariation (P.law b) (Q.law c) ≤ radius (n+1) b c
  close : ∀ n b c, R (n+1) b c → ∀ a y, 0 < predictedOutcome (node G Q c) a y →
    R n (P.step b a y) (Q.step c a y)

variable {G P Q radius} {R : ℕ → B → C → Prop}

theorem comparison (h : Tracks G P Q radius R) :
    Planning.Comparison (planner G P) (planner G Q) R (low G P radius) (high G P radius) :=
  ⟨h.close, fun n b c hr a ↦ local_bounds G P Q radius n b c a
    h.preferences (h.support n b c hr a) (h.distance n b c hr)⟩

/-- The reference action survives if its upper endpoint is below every
other lower endpoint. Later decisions may change. -/
theorem same_action (h : Tracks G P Q radius R) (n : ℕ) (b : B) (c : C)
    (rel : R (n+1) b c)
    (sep : ∀ a, a ≠ sophisticatedEFEAction (planner G P) n b →
      Planning.endpoint (planner G P) (planner G Q) (high G P radius) n b c
        (sophisticatedEFEAction (planner G P) n b) <
      Planning.endpoint (planner G P) (planner G Q) (low G P radius) n b c a) :
    sophisticatedEFEAction (planner G Q) n c = sophisticatedEFEAction (planner G P) n b :=
  Planning.certify (comparison h) n b c rel _ sep

/-- The policy can replan after the first observation. -/
theorem regret (h : Tracks G P Q radius R) (n : ℕ) (b : B) (c : C)
    (rel : R (n+1) b c) (a : A) :
    Planning.Q (planner G Q) n c a - sophisticatedEFEValue (planner G Q) (n+1) c ∈
      Set.Icc 0 (Planning.endpoint (planner G P) (planner G Q) (high G P radius) n b c a -
        Planning.envelope (planner G P) (planner G Q) (low G P radius) (n+1) b c) :=
  Planning.regret (comparison h) n b c rel a

variable (G P Q radius)

/-- A finite chart can be checked by multiplying the proposed posterior
by the evidence, with no obligation on a null child. -/
def BayesAt (b : B) : Prop :=
  ∀ a y, 0 < predictedOutcome (node G P b) a y → ∀ s,
    P.law (P.step b a y) s * predictedOutcome (node G P b) a y =
      predictedState (node G P b) a s * G.likelihood s y

omit [Fintype B] [Nonempty A] [Nonempty S] in
theorem bayes_child (b : B) (h : BayesAt G P b) (a : A) (y : Y)
    (hp : 0 < predictedOutcome (node G P b) a y) :
    P.law (P.step b a y) = forwardFilter (P.law b) (G.transition a) G.likelihood y hp := by
  apply FiniteLaw.ext_mass
  funext s
  apply mul_right_cancel₀ hp.ne'
  exact (h a y hp s).trans (posteriorState_mul_evidence (node G P b) a y hp s).symm

omit [Fintype B] [Fintype C] [Nonempty A] [Nonempty S] in
/-- A Dobrushin cap and the reference evidence suffice to transport the
radius to every reachable child. The resulting bound can be clipped at one. -/
theorem propagate (b : B) (c : C) (a : A) (y : Y) (hP : BayesAt G P b) (hQ : BayesAt G Q c)
    (hp : 0 < predictedOutcome (node G P b) a y) (hq : 0 < predictedOutcome (node G Q c) a y)
    {d M r : ℝ} (hd : HasDobrushinBound (G.transition a) d)
    (hM : ∀ s, G.likelihood s y ≤ M) (hr : totalVariation (P.law b) (Q.law c) ≤ r) :
    totalVariation (P.law (P.step b a y)) (Q.law (Q.step c a y)) ≤
      min 1 (d * M / predictedOutcome (node G P b) a y * r) := by
  obtain ⟨s⟩ := FilterActions.inhabited (P.law b)
  have hm := (G.likelihood.nonneg s y).trans (hM s)
  have hn := mul_nonneg hd.1 hm
  rw [bayes_child G P b hP a y hp, bayes_child G Q c hQ a y hq]
  refine le_min (tv_le_one _ _) ?_
  apply (filter_step (P.law b) (Q.law c) (G.transition a) G.likelihood y hp hq hd hm hM).trans
  exact mul_le_mul (div_le_div_of_nonneg_left hn hp (le_max_left _ _)) hr
    (totalVariation_nonneg _ _) (div_nonneg hn hp.le)

def near (n : ℕ) (b : B) (c : C) : Prop :=
  totalVariation (P.law b) (Q.law c) ≤ radius n b c

omit [Fintype B] [Fintype C] [Nonempty A] [Nonempty S] in
/-- A sufficient local condition for closing the TV relation. The
comparison and first-action theorems then need no assumed child distances. -/
theorem of_bayes (pref : ∀ y, 0 < G.preferences y)
    (valid : ∀ n b c, near P Q radius (n+1) b c →
      BayesAt G P b ∧ BayesAt G Q c ∧ ∀ a y, 0 < predictedOutcome (node G P b) a y)
    (budget : ∀ n b c, near P Q radius (n+1) b c → ∀ a y,
      0 < predictedOutcome (node G Q c) a y →
      ∃ d M : ℝ, HasDobrushinBound (G.transition a) d ∧ (∀ s, G.likelihood s y ≤ M) ∧
      min 1 (d * M / predictedOutcome (node G P b) a y * radius (n+1) b c) ≤
        radius n (P.step b a y) (Q.step c a y)) :
    Tracks G P Q radius (near P Q radius) := by
  refine ⟨pref, fun n b c h ↦ (valid n b c h).2.2, fun _ _ _ h ↦ h, ?_⟩
  intro n b c h a y hq
  obtain ⟨hP, hQ, hp⟩ := valid n b c h
  obtain ⟨d, M, hd, hM, step⟩ := budget n b c h a y hq
  exact (propagate G P Q b c a y hP hQ (hp a y) hq hd hM h).trans step

/-- At n remaining choices in a horizon H, there have been H-n updates. -/
noncomputable def schedule (H : ℕ) (α r : ℝ) : ℕ → B → C → ℝ :=
  fun n _ _ ↦ min 1 (α ^ (H - n) * r)

def inBudget (H : ℕ) (α r : ℝ) (n : ℕ) (b : B) (c : C) : Prop :=
  n ≤ H ∧ near P Q (schedule H α r) n b c

omit [Fintype A] [Fintype Y] [Fintype B] [Fintype C] [Nonempty A] [Nonempty S] in
theorem initial (H : ℕ) (α r : ℝ) (b : B) (c : C) (hr : totalVariation (P.law b) (Q.law c) ≤ r) :
    inBudget P Q H α r H b c := by
  refine ⟨le_rfl, ?_⟩
  simpa only [near, schedule, Nat.sub_self, pow_zero, one_mul] using
    le_min (tv_le_one (P.law b) (Q.law c)) hr

omit [Fintype B] [Fintype C] [Nonempty A] [Nonempty S] in
/-- At a matched pair with decisions remaining, check both Bayes updates
and only the reachable child pairs. No constraint is put on leaf updates.
The matching relation may describe a finite history tree. -/
theorem geometric_on (H : ℕ) {α r : ℝ} (ha : 0 ≤ α) (hr : 0 ≤ r)
    (pref : ∀ y, 0 < G.preferences y) (D : ℕ → B → C → Prop)
    (valid : ∀ n b c, D (n+1) b c → BayesAt G P b ∧ BayesAt G Q c ∧
      ∀ a y, 0 < predictedOutcome (node G P b) a y)
    (factor : ∀ n b c, D (n+1) b c → ∀ a y, 0 < predictedOutcome (node G Q c) a y →
      D n (P.step b a y) (Q.step c a y) ∧ ∃ d M : ℝ, HasDobrushinBound (G.transition a) d ∧
      (∀ s, G.likelihood s y ≤ M) ∧ d * M / predictedOutcome (node G P b) a y ≤ α) :
    Tracks G P Q (schedule H α r) (fun n b c ↦ D n b c ∧ inBudget P Q H α r n b c) := by
  refine ⟨pref, fun n b c h ↦ (valid n b c h.1).2.2, fun _ _ _ h ↦ h.2.2, ?_⟩
  intro n b c h a y hq
  obtain ⟨hP, hQ, hp⟩ := valid n b c h.1
  obtain ⟨child, d, M, hd, hM, bound⟩ := factor n b c h.1 a y hq
  have dist : totalVariation (P.law b) (Q.law c) ≤ α ^ (H - (n+1)) * r :=
    (le_min_iff.mp h.2.2).2
  have order := h.2.1
  refine ⟨child, (Nat.le_succ n).trans order, ?_⟩
  apply (propagate G P Q b c a y hP hQ (hp a y) hq hd hM dist).trans
  unfold schedule
  rw [show H - n = H - (n+1) + 1 by omega, pow_succ', mul_assoc]
  exact min_le_min le_rfl (mul_le_mul_of_nonneg_right bound (mul_nonneg (pow_nonneg ha _) hr))

omit [Fintype B] [Fintype C] [Nonempty A] [Nonempty S] in
/-- A simpler special case for two globally Bayesian finite charts. -/
theorem geometric (H : ℕ) {α r : ℝ} (ha : 0 ≤ α) (hr : 0 ≤ r)
    (pref : ∀ y, 0 < G.preferences y)
    (pos : ∀ b a y, 0 < predictedOutcome (node G P b) a y)
    (hP : ∀ b, BayesAt G P b) (hQ : ∀ c, BayesAt G Q c)
    (factor : ∀ b a y, ∃ d M : ℝ, HasDobrushinBound (G.transition a) d ∧
      (∀ s, G.likelihood s y ≤ M) ∧ d * M / predictedOutcome (node G P b) a y ≤ α) :
    Tracks G P Q (schedule H α r) (inBudget P Q H α r) := by
  simpa only [true_and] using
    geometric_on G P Q H ha hr pref (fun _ _ _ ↦ True)
      (fun _ b c _ ↦ ⟨hP b, hQ c, pos b⟩)
      (fun _ b _ _ a y _ ↦ ⟨trivial, factor b a y⟩)

end FilterActions.InformationPlanning
