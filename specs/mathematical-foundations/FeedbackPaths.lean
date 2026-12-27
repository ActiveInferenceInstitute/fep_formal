import FepSketches.adaptive_value
import FepSketches.decision_risk

/-!
# How much control regret can a partial record reveal?

A research consumer of the installed foundations. A history contains
the realized actions *and* their reports. A channel may erase either.
The same channel and the same controlled model are used on both sides.
-/
namespace FEP.FeedbackPaths

open FEP.PolicyTrees FEP.AdaptiveValue.Dynamic FEP.FiniteInformation
  FEP.DecisionRisk FEP.VariationalDuality Finset

noncomputable section

universe u v

variable {B : Type*} {U : Type u} {O : Type v} [Fintype B] [Fintype U] [Fintype O]

/-- The clock decreases down the right-nested product. -/
def History (U : Type u) (O : Type v) : ℕ → Type (max u v)
  | 0 => PUnit
  | n+1 => (U × O) × History U O n

instance historyFintype (n : ℕ) : Fintype (History U O n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ n ih =>
    letI : Fintype (History U O n) := ih
    exact inferInstanceAs (Fintype ((U × O) × History U O n))

def rows {D E : Type*} [Fintype D] [Fintype E]
    (f : D → FiniteLaw E) : FiniteKernel D E where
  mass x y := f x y
  nonneg x y := (f x).nonneg y
  sum_one x := (f x).sum_one

variable (m : PolicyTreeModel B U O) (π ρ r : Rule B U)

def pair (n : ℕ) (b : B) : FiniteLaw (U × O) :=
  (rows (m.observationLaw b)).joint (π n b)

def tailLaw (v : B → FiniteLaw (History U O n)) (b : B) :
    FiniteKernel (U × O) (History U O n) :=
  rows fun z => v (m.update b z.1 z.2)

/-- Forward law on complete records starting at the specified memory. -/
def run : (n : ℕ) → B → FiniteLaw (History U O n)
  | 0, _ => (show FiniteLaw PUnit from FiniteLaw.pointMass PUnit.unit)
  | n+1, b => (tailLaw m (run n) b).joint (pair m π n b)

theorem pair_support (h : Supported π ρ) (n : ℕ) (b : B) (z : U × O)
    (hz : pair m π n b z ≠ 0) : 0 < pair m ρ n b z := by
  obtain ⟨ha, ho⟩ := mul_ne_zero_iff.mp hz
  exact mul_pos (h n b z.1 ha) (lt_of_le_of_ne ((m.observationLaw b z.1).nonneg z.2) ho.symm)

theorem run_support (h : Supported π ρ) (n : ℕ) (b : B) (z : History U O n)
    (hz : run m π n b z ≠ 0) : 0 < run m ρ n b z := by
  induction n generalizing b with
  | zero =>
    rw [run] at hz ⊢
    exact lt_of_le_of_ne (FiniteLaw.nonneg _ _) hz.symm
  | succ n ih =>
    rw [run] at hz ⊢
    obtain ⟨ha, ht⟩ := mul_ne_zero_iff.mp hz
    exact mul_pos (pair_support m π ρ h n b z.1 ha) (ih (m.update b z.1.1 z.1.2) z.2 ht)

theorem pair_kl (h : Supported π ρ) (n : ℕ) (b : B) :
    finiteKL (pair m π n b) (pair m ρ n b) = finiteKL (π n b) (ρ n b) := by
  unfold pair
  rw [finiteKL_joint_chain_of_relativeSupport _ _ _ _ (h n b)
    (fun x _ y hy => lt_of_le_of_ne ((m.observationLaw b x).nonneg y) hy.symm)]
  simp [conditionalKL, finiteKL_self]

/-- The same controlled channel contributes no log ratio conditional on
actions. Actions may nevertheless change the distribution of future memory. -/
theorem run_kl (h : Supported π ρ) (n : ℕ) (b : B) :
    finiteKL (run m π n b) (run m ρ n b) =
      total m π (fun i x => finiteKL (π i x) (ρ i x)) n b := by
  induction n generalizing b with
  | zero => exact finiteKL_self (run m π 0 b)
  | succ n ih =>
    refine (finiteKL_joint_chain_of_relativeSupport _ _
      (tailLaw m (run m π n) b) (tailLaw m (run m ρ n) b)
      (pair_support m π ρ h n b) (fun z _ => run_support m π ρ h n (m.update b z.1 z.2))).trans ?_
    rw [pair_kl m π ρ h, total]
    congr 1
    rw [conditionalKL, Fintype.sum_prod_type, step, expectation]
    apply sum_congr rfl
    intro a _
    rw [nextValue, expectation, mul_sum]
    apply sum_congr rfl
    intro o _
    rw [← mul_assoc, ← ih]
    rfl

variable (γ : ℝ)

theorem tilted_support (h : Supported π r) :
    Supported π (optimal m r γ) := by
  intro i x a ha
  exact (ControlledMarkov.boltzmannPosterior_pos_iff _ _ _).mpr (h i x a ha)

/-- The full KL of the two controlled history laws is exactly scaled regret. -/
theorem path_regret (hγ : γ ≠ 0) (h : Supported π r) (n : ℕ) (b : B) :
    γ * (evaluate m π r γ n b - value m r γ n b) =
      finiteKL (run m π n b) (run m (optimal m r γ) n b) := by
  rw [regret m π r γ hγ h, run_kl _ _ _ (tilted_support m π r γ h),
    mul_inv_cancel_left₀ hγ]

variable {Y : Type*} [Fintype Y] (n : ℕ) (b : B) (K : FiniteKernel (History U O n) Y)

def visible : ℝ :=
  finiteKL (K.predictive (run m π n b)) (K.predictive (run m (optimal m r γ) n b))

theorem partial_lower_bound (hγ : γ ≠ 0) (h : Supported π r) :
    visible m π r γ n b K ≤ γ * (evaluate m π r γ n b - value m r γ n b) := by
  rw [path_regret m π r γ hγ h]
  rw [visible, ← sub_nonneg, finiteKL_gap_eq_posterior _ _ K
    (run_support _ _ _ (tilted_support _ _ _ _ h) _ _) (fun _ => run m π n b)
      (fun _ => run m π n b)]
  exact conditionalKL_nonneg _ _ _

/-- Any stochastic logging scheme, with arbitrary posterior fallbacks on null records. -/
theorem hidden_regret (hγ : γ ≠ 0) (h : Supported π r) (f g : Y → FiniteLaw (History U O n)) :
    γ * (evaluate m π r γ n b - value m r γ n b) - visible m π r γ n b K =
      conditionalKL (K.predictive (run m π n b))
        (bayesReverse (run m π n b) K f)
        (bayesReverse (run m (optimal m r γ) n b) K g) := by
  rw [path_regret m π r γ hγ h]
  exact finiteKL_gap_eq_posterior _ _ K
    (run_support _ _ _ (tilted_support _ _ _ _ h) _ _) f g

/-- Pair-specific statistical sufficiency, without requiring exact
reconstruction of individual sample paths. -/
theorem sufficient_iff (hγ : γ ≠ 0) (h : Supported π r) :
    γ * (evaluate m π r γ n b - value m r γ n b) = visible m π r γ n b K ↔
      ∃ R : FiniteKernel Y (History U O n),
        R.predictive (K.predictive (run m π n b)) = run m π n b ∧
        R.predictive (K.predictive (run m (optimal m r γ) n b)) =
          run m (optimal m r γ) n b := by
  rw [path_regret m π r γ hγ h]
  exact finiteKL_eq_iff_common_reverse _ _ K
    (run_support _ _ _ (tilted_support _ _ _ _ h) _ _)

section Censoring

open InformationTheory

variable {D : Type*} [Fintype D]

/-- Either keep the whole record or emit the single missing symbol.
The retention probability can depend on the record. -/
def logger (k : D → ℝ) (hk : ∀ z, 0 ≤ k z ∧ k z ≤ 1) :
    FiniteKernel D (Option D) := by
  classical
  refine ⟨fun z y => match y with
    | none => 1 - k z
    | some x => if z = x then k z else 0, ?_, ?_⟩
  · intro z y
    cases y with
    | none => exact sub_nonneg.mpr (hk z).2
    | some x => exact ite_nonneg (hk z).1 le_rfl
  · intro z
    rw [Fintype.sum_option]
    simp

variable (p q : FiniteLaw D) (k : D → ℝ) (hk : ∀ z, 0 ≤ k z ∧ k z ≤ 1)

def missing : ℝ := ∑ z, p z * (1 - k z)

theorem none_mass : (logger k hk).predictive p none = missing p k := rfl

theorem some_mass (x : D) :
    (logger k hk).predictive p (some x) = k x * p x := by
  classical
  simp [FiniteKernel.predictive_mass, logger, mul_comm]

/-- When missingness is informative the missing symbol itself contributes
to the divergence. There is no assumption of independent retention. -/
theorem censoring_identity :
    finiteKL ((logger k hk).predictive p) ((logger k hk).predictive q) =
      missing q k * klFun (missing p k / missing q k) +
        ∑ z, k z * (q z * klFun (p z / q z)) := by
  rw [finiteKL, Fintype.sum_option, none_mass, none_mass]
  congr 1
  apply sum_congr rfl
  intro z _
  rw [some_mass, some_mass]
  by_cases hz : k z = 0
  · simp [hz]
  · rw [mul_div_mul_left _ _ hz, mul_assoc]

theorem censoring_floor (a : ℝ) (ha : ∀ z, a ≤ k z) :
    a * finiteKL p q ≤ finiteKL ((logger k hk).predictive p) ((logger k hk).predictive q) := by
  have hn (u : FiniteLaw D) : 0 ≤ missing u k :=
    sum_nonneg fun z _ => mul_nonneg (u.nonneg z) (sub_nonneg.mpr (hk z).2)
  rw [censoring_identity, finiteKL, mul_sum]
  refine le_add_of_nonneg_of_le
    (mul_nonneg (hn q) (klFun_nonneg (div_nonneg (hn p) (hn q)))) ?_
  exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (ha z)
    (mul_nonneg (q.nonneg z) (klFun_nonneg (div_nonneg (p.nonneg z) (q.nonneg z))))

theorem independent_retention (a : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) :
    finiteKL ((logger (fun _ => a) (fun _ => ha)).predictive p)
        ((logger (fun _ => a) (fun _ => ha)).predictive q) = a * finiteKL p q := by
  have hm (u : FiniteLaw D) : missing u (fun _ => a) = 1-a := by
    rw [missing, ← sum_mul, u.sum_one, one_mul]
  rw [censoring_identity, hm, hm, finiteKL, mul_sum]
  by_cases h : 1 - a = 0
  · rw [h, zero_mul, zero_add]
  · rw [div_self h, klFun_one, mul_zero, zero_add]

end Censoring

/-- The same logger sees either policy. A uniform positive retention
floor bounds even the part of the regret that cannot be observed. -/
theorem regret_interval (hγ : γ ≠ 0) (h : Supported π r)
    (k : History U O n → ℝ) (hk : ∀ z, 0 ≤ k z ∧ k z ≤ 1)
    (a : ℝ) (ha : ∀ z, a ≤ k z) :
    let gap := γ * (evaluate m π r γ n b - value m r γ n b)
    let seen := visible m π r γ n b (logger k hk)
    a * gap ≤ seen ∧ seen ≤ gap := by
  refine ⟨?_, partial_lower_bound _ _ _ _ _ _ _ hγ h⟩
  rw [path_regret m π r γ hγ h]
  exact censoring_floor _ _ _ _ _ ha

theorem random_logging (hγ : γ ≠ 0) (h : Supported π r)
    (a : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) :
    visible m π r γ n b (logger (fun _ => a) (fun _ => ha)) =
      a * (γ * (evaluate m π r γ n b - value m r γ n b)) := by
  rw [path_regret m π r γ hγ h]
  exact independent_retention _ _ _ _

/-- Positive retention everywhere makes zero observed divergence an
exact test of reachable optimality, even for biased logging. -/
theorem identifies (hγ : 0 < γ) (h : Supported π r)
    (k : History U O n → ℝ) (hk : ∀ z, 0 ≤ k z ∧ k z ≤ 1)
    (a : ℝ) (ha : 0 < a) (hl : ∀ z, a ≤ k z) :
    visible m π r γ n b (logger k hk) = 0 ↔
      OnPath m π (fun i x => π i x = optimal m r γ i x) n b := by
  rw [← minimizes_iff m π r γ hγ.ne' h]
  obtain ⟨l, u⟩ := regret_interval m π r γ n b hγ.ne' h k hk a hl
  constructor
  · intro hv
    rw [hv] at l
    exact le_antisymm (le_of_sub_nonpos
      (nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_right l ha) hγ))
      (optimality m π r γ hγ h n b)
  · intro he
    rw [he, sub_self, mul_zero] at u
    exact le_antisymm u (finiteKL_nonneg _ _)


section SensorOnly

/-- An external observer sees the report sequence but not the actions. -/
def Tape (O : Type v) : ℕ → Type v
  | 0 => PUnit
  | i+1 => O × Tape O i

instance tapeFintype (i : ℕ) : Fintype (Tape O i) := by
  induction i with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ i ih =>
    letI : Fintype (Tape O i) := ih
    exact inferInstanceAs (Fintype (O × Tape O i))

def reports : (i : ℕ) → History U O i → Tape O i
  | 0, _ => PUnit.unit
  | i+1, z => (z.1.2, reports i z.2)

open scoped Classical in
def external (U : Type u) (O : Type v) [Fintype U] [Fintype O] (i : ℕ) : FiniteKernel (History U O i) (Tape O i) :=
  FiniteKernel.deterministic (reports i)

theorem readout_mean {D E : Type*} [Fintype D] [Fintype E] [DecidableEq E]
    (p : FiniteLaw D) (f : D → E) (y : E) :
    (FiniteKernel.deterministic f).predictive p y =
      expectation p (fun x => if y = f x then 1 else 0) := rfl

/-- Eliminate a history one action-report pair at a time. -/
theorem history_mean (i : ℕ) (x : B) (f : History U O (i+1) → ℝ) :
    expectation (run m π (i+1) x) f = expectation (π i x) fun a =>
      expectation (m.observationLaw x a) fun o =>
        expectation (run m π i (m.update x a o)) fun h => f ((a,o),h) := by
  change (∑ z : (U × O) × History U O i, pair m π i x z.1 *
      run m π i (m.update x z.1.1 z.1.2) z.2 * f z) = _
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [expectation, mul_sum, ← mul_assoc]
  rfl

/-- Policy invariance holds for any statistic of the reports when
both report and update are action independent, even for internal payoffs. -/
theorem passive_statistic (law : B → FiniteLaw O) (shift : B → O → B)
    (hl : ∀ x a, m.observationLaw x a = law x)
    (hs : ∀ x a o, m.update x a o = shift x o)
    (i : ℕ) (x : B) (f : Tape O i → ℝ) :
    expectation (run m π i x) (fun z => f (reports i z)) =
      expectation (run m ρ i x) (fun z => f (reports i z)) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [history_mean, history_mean]
    simp only [reports, hl, hs, mean_const]
    congr 1
    funext o
    exact ih _ (fun ys => f (o, ys))

theorem passive_external (law : B → FiniteLaw O) (shift : B → O → B)
    (hl : ∀ x a, m.observationLaw x a = law x)
    (hs : ∀ x a o, m.update x a o = shift x o) :
    (external U O n).predictive (run m π n b) =
      (external U O n).predictive (run m ρ n b) := by
  classical
  apply FiniteLaw.ext_mass
  funext y
  rw [external, readout_mean, readout_mean]
  exact passive_statistic m π ρ law shift hl hs n b (fun t => if y = t then 1 else 0)

theorem passive_invisible (law : B → FiniteLaw O) (shift : B → O → B)
    (hl : ∀ x a, m.observationLaw x a = law x)
    (hs : ∀ x a o, m.update x a o = shift x o) :
    visible m π r γ n b (external U O n) = 0 := by
  rw [visible, passive_external m π (optimal m r γ) n b law shift hl hs, finiteKL_self]

/-- A decoder may depend on the memory reconstructed so far. -/
def decode (read : B → O → U) : (i : ℕ) → B → Tape O i → History U O i
  | 0, _, _ => PUnit.unit
  | i+1, x, t => ((read x t.1, t.1), decode read i (m.update x (read x t.1) t.1) t.2)

variable (read : B → O → U)

theorem decode_run
    (hd : ∀ x a o, 0 < m.observationLaw x a o → read x o = a)
    (z : History U O n) (hz : run m π n b z ≠ 0) :
    decode m read n b (reports n z) = z := by
  induction n generalizing b with
  | zero =>
    change (PUnit.unit : PUnit) = (show PUnit from z)
    exact Subsingleton.elim _ _
  | succ i ih =>
    obtain ⟨hp, ht⟩ := mul_ne_zero_iff.mp
      (show pair m π i b z.1 * run m π i (m.update b z.1.1 z.1.2) z.2 ≠ 0 from hz)
    have ho : m.observationLaw b z.1.1 z.1.2 ≠ 0 := (mul_ne_zero_iff.mp hp).2
    have ha := hd b z.1.1 z.1.2 (lt_of_le_of_ne ((m.observationLaw b z.1.1).nonneg _) ho.symm)
    change ((read b z.1.2, z.1.2),
      decode m read i (m.update b (read b z.1.2) z.1.2) (reports i z.2)) =
        (show (U × O) × History U O i from z)
    rw [ha, ih _ z.2 ht]
    rfl

theorem deterministic_map {A C : Type*} [Fintype A] [Fintype C] [DecidableEq C]
    (u : FiniteLaw A) (v : A → C) :
    (FiniteKernel.deterministic v).predictive u = u.map v := by
  apply FiniteLaw.ext_mass
  funext y
  simp [FiniteKernel.predictive_mass, FiniteKernel.deterministic, mul_ite, eq_comm]

theorem undo_map {D E : Type*} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]
    (p : FiniteLaw D) (f : D → E) (g : E → D) (h : ∀ x, p x ≠ 0 → g (f x) = x) :
    (FiniteKernel.deterministic g).predictive ((FiniteKernel.deterministic f).predictive p) =
      p := by
  rw [deterministic_map, deterministic_map, FiniteLaw.map_comp]
  apply FiniteLaw.ext_mass
  funext x
  conv => rhs; rw [← FiniteLaw.map_id_mass p x]
  rw [FiniteLaw.map_mass, FiniteLaw.map_mass]
  apply sum_congr rfl
  intro z _
  by_cases hz : p z = 0
  · simp [hz]
  · simp [h z hz]

/-- Action identifiability on the support is sufficient for observing all
regret. A strong actuator alone does not supply a decoder. -/
theorem decoded_exact (hd : ∀ x a o, 0 < m.observationLaw x a o → read x o = a)
    (hγ : γ ≠ 0) (h : Supported π r) :
    γ * (evaluate m π r γ n b - value m r γ n b) =
      visible m π r γ n b (external U O n) := by
  classical
  apply (sufficient_iff m π r γ n b (external U O n) hγ h).mpr
  exact ⟨FiniteKernel.deterministic (decode m read n b),
    undo_map _ _ _ (decode_run m π n b read hd),
    undo_map _ _ _ (decode_run m (optimal m r γ) n b read hd)⟩

end SensorOnly

/-- Postprocessing the same record channel for both policies can only
decrease the amount of regret it reveals. -/
theorem postprocess {Z : Type*} [Fintype Z] (L : FiniteKernel Y Z) (h : Supported π r) :
    visible m π r γ n b (L.comp K) ≤ visible m π r γ n b K := by
  let p := run m π n b
  let q := run m (optimal m r γ) n b
  have hs := run_support m π (optimal m r γ) (tilted_support m π r γ h) n b
  rw [visible, visible, FiniteKernel.predictive_comp, FiniteKernel.predictive_comp,
    ← sub_nonneg, finiteKL_gap_eq_posterior _ _ L (predictive_relativeSupport _ _ K hs)
      (fun _ => K.predictive p) (fun _ => K.predictive q)]
  exact conditionalKL_nonneg _ _ _

section Patchy

/- Timestamps are retained. A missing entry erases the action and
its report together. Given the complete path, the logging coins are
independent. Their probabilities may depend on time and the local pair. -/
variable (k : ℕ → U × O → ℝ) (hk : ∀ i z, 0 ≤ k i z ∧ k i z ≤ 1)

def patch : (i : ℕ) → History U O i → FiniteLaw (Tape (Option (U × O)) i)
  | 0, _ => (show FiniteLaw PUnit from FiniteLaw.pointMass PUnit.unit)
  | i+1, z => ((logger (k i) (hk i)).row z.1).product (patch i z.2)

def retainAll : (i : ℕ) → History U O i → ℝ
  | 0, _ => 1
  | i+1, z => k i z.1 * retainAll i z.2

omit [Fintype U] [Fintype O] in
include hk in
theorem retention_bounds (i : ℕ) (z : History U O i) :
    0 ≤ retainAll k i z ∧ retainAll k i z ≤ 1 := by
  induction i with
  | zero => exact ⟨zero_le_one, le_rfl⟩
  | succ i ih =>
    rw [retainAll]
    exact ⟨mul_nonneg (hk i z.1).1 (ih z.2).1,
      (mul_le_of_le_one_left (ih z.2).1 (hk i z.1).2).trans (ih z.2).2⟩

omit [Fintype U] [Fintype O] in
theorem retention_lower (a : ℝ) (ha : 0 ≤ a) (hl : ∀ i z, a ≤ k i z)
    (i : ℕ) (z : History U O i) : a^i ≤ retainAll k i z := by
  induction i with
  | zero => exact le_of_eq (pow_zero a)
  | succ i ih =>
    rw [pow_succ', retainAll]
    exact mul_le_mul (hl i z.1) (ih z.2) (pow_nonneg ha _) (ha.trans (hl _ _))

def intact : (i : ℕ) → History U O i → Tape (Option (U × O)) i
  | 0, _ => PUnit.unit
  | i+1, z => (some z.1, intact i z.2)

/-- Full-record extraction is a *lossy* postprocessing of a patchy tape. -/
def extract : (i : ℕ) → Tape (Option (U × O)) i → Option (History U O i)
  | 0, _ => some PUnit.unit
  | i+1, ys => ys.1.bind fun z => (extract i ys.2).map fun t => (z, t)

omit [Fintype U] [Fintype O] in
theorem extract_iff (i : ℕ) (ys : Tape (Option (U × O)) i) (z : History U O i) :
    extract i ys = some z ↔ ys = intact i z := by
  induction i with
  | zero =>
    have hy : ys = (show PUnit from PUnit.unit) := @Subsingleton.elim PUnit _ _ _
    have hz : z = (show PUnit from PUnit.unit) := @Subsingleton.elim PUnit _ _ _
    rw [hy, hz]
    exact iff_of_true rfl rfl
  | succ i ih =>
    change Option (U × O) × Tape (Option (U × O)) i at ys
    change (U × O) × History U O i at z
    rcases ys with ⟨o, t⟩
    rcases z with ⟨v, h⟩
    change (o.bind fun x => (extract i t).map fun u => (x,u)) = some (v,h) ↔
      (o,t) = (some v, intact i h)
    specialize ih t h
    cases o <;> cases e : extract i t <;> simp [e] at ih ⊢ <;> simp [ih]

open scoped Classical in
theorem intact_mass (i : ℕ) (h z : History U O i) :
    patch k hk i h (intact i z) = if h = z then retainAll k i h else 0 := by
  classical
  induction i with
  | zero =>
    have he : h = z := @Subsingleton.elim PUnit _ _ _
    simp only [he, ↓reduceIte]
    rfl
  | succ i ih =>
    change (logger (k i) (hk i) h.1 (some z.1)) * patch k hk i h.2 (intact i z.2) = _
    rw [ih, retainAll]
    by_cases he : h = z
    · subst z
      simp [logger]
    · simp only [he, ↓reduceIte]
      by_cases ht : h.2 = z.2
      · have hx : h.1 ≠ z.1 := fun hx => he (Prod.ext hx ht)
        simp [logger, hx]
      · simp [ht]

open scoped Classical in
def completeRecords (U : Type u) (O : Type v) [Fintype U] [Fintype O] (i : ℕ) :
    FiniteKernel (Tape (Option (U × O)) i) (Option (History U O i)) :=
  FiniteKernel.deterministic (extract i)

include hk in
theorem patch_extraction (i : ℕ) :
    (completeRecords U O i).comp (rows (patch k hk i)) =
      logger (retainAll k i) (retention_bounds k hk i) := by
  classical
  let L := (completeRecords U O i).comp (rows (patch k hk i))
  let R := logger (retainAll k i) (retention_bounds k hk i)
  have he : ∀ h z, L h (some z) = R h (some z) := by
    intro h z
    change (∑ ys, patch k hk i h ys * (if some z = extract i ys then (1 : ℝ) else 0)) = _
    have hx (ys : Tape (Option (U × O)) i) :
        some z = extract i ys ↔ ys = intact i z := eq_comm.trans (extract_iff _ _ _)
    simp only [hx, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
    rw [intact_mass]
    rfl
  apply FiniteKernel.ext_mass
  funext h z
  cases z with
  | some z => exact he h z
  | none =>
    have hL := L.sum_one h
    have hR := R.sum_one h
    rw [Fintype.sum_option] at hL hR
    simp_rw [he] at hL
    exact add_right_cancel (hL.trans hR.symm)

theorem patch_bound (hγ : γ ≠ 0) (h : Supported π r)
    (a : ℝ) (ha : 0 ≤ a) (hl : ∀ i z, a ≤ k i z) :
    let gap := γ * (evaluate m π r γ n b - value m r γ n b)
    let seen := visible m π r γ n b (rows (patch k hk n))
    a^n * gap ≤ seen ∧ seen ≤ gap := by
  refine ⟨?_, partial_lower_bound _ _ _ _ _ _ _ hγ h⟩
  have ht := postprocess m π r γ n b (rows (patch k hk n)) (completeRecords U O n) h
  rw [patch_extraction] at ht
  exact le_trans (regret_interval m π r γ n b hγ h _ (retention_bounds k hk n)
    _ (retention_lower k a ha hl n)).1 ht

end Patchy

end
end FEP.FeedbackPaths
