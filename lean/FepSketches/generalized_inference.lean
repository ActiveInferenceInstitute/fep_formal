module
public import FepSketches.state_resolution

@[expose] public section

/-!
# Optimizing one-step generalized free energy

The straight substitution of the last predictive mixture into the state tilt
can cycle, even for two states. A half step in log weights has an exact
progress identity. The error term is precisely the state KL discarded by the
sensor. The same identity gives a geometric bound against *every* supported
competitor, without assuming an optimizer.

The optimizer is attained on the closed face supported by the prediction.
Mixing a vanishing amount of the prediction into a minimizer shows that the
minimizer charges every possible state. This permits the converse to the
fixed-point certificate, including for sparse predictions and sensors.

For a family of policies, the conditional solutions determine the
unit-precision policy tilt. The joint gap contains three divergences.
Reweighting approximate solutions preserves a uniform excess bound.
-/

namespace FEP.GeneralizedInference

open FEP.DecisionRisk FEP.FiniteInformation FEP.StateResolution FEP.VariationalDuality

noncomputable section

variable {S Y : Type*} [Fintype S] [Fintype Y]

private theorem selfSupport (a : FiniteLaw S) : ∀ s, a s ≠ 0 → 0 < a s :=
  fun s hs => lt_of_le_of_ne (a.nonneg s) hs.symm

/-- First variation up to an additive constant on the occupied face.
Values at impossible states are immaterial to a supported expectation. -/
def marginalCost (a r : FiniteLaw S) (A : FiniteKernel S Y) (c : FiniteLaw Y) (s : S) : ℝ :=
  rowCost A c (A.predictive a) s + (Real.log (a s) - Real.log (r s))

/-- An exact first-order expansion with two KL remainders. -/
theorem generalized_expansion (past : ℝ) (b a r : FiniteLaw S) (A : FiniteKernel S Y)
    (c : FiniteLaw Y) (hb : ∀ s, b s ≠ 0 → 0 < r s) (hba : ∀ s, b s ≠ 0 → 0 < a s)
    (hc : ∀ y, A.predictive r y ≠ 0 → 0 < c y) :
    generalized past b r A c = past + expectation b (marginalCost a r A c) +
      finiteKL b a + finiteKL (A.predictive b) (A.predictive a) := by
  have support := fun y hy => hc y (predictive_relativeSupport b r A hb y hy).ne'
  rw [generalized, predictiveCost_eq_rowCost_add_KL b A c (A.predictive a) support
    (predictive_relativeSupport b a A hba), finiteKL_eq_crossEntropy_sub_entropy_of_relativeSupport
      _ _ hb, finiteKL_eq_crossEntropy_sub_entropy_of_relativeSupport _ _ hba]
  simp only [expectation, marginalCost, crossEntropy, neg_mul, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

/-- The normalized geometric half step. Multiplying an occupied mass by
exp(-marginalCost/2) gives the geometric mean of that mass and the
unnormalized unit-precision tilt based on the prediction. -/
def dampedStep (a r : FiniteLaw S) (A : FiniteKernel S Y) (c : FiniteLaw Y) : FiniteLaw S :=
  ControlledMarkov.controlPosterior a (1 / 2) (marginalCost a r A c)

theorem dampedStep_pos_iff (a r : FiniteLaw S) (A : FiniteKernel S Y)
    (c : FiniteLaw Y) (s : S) : 0 < dampedStep a r A c s ↔ 0 < a s :=
  ControlledMarkov.boltzmannPosterior_pos_iff a _ s

private theorem stepSupport (a r : FiniteLaw S) (A : FiniteKernel S Y)
    (c : FiniteLaw Y) : ∀ s, dampedStep a r A c s ≠ 0 → 0 < a s :=
  EFEPolicy.controlPosterior_relativeSupport a _ _

/-- Exact progress identity. For a perfectly revealing sensor both losses
vanish and one step is already optimal on the starting face. -/
theorem damped_identity (past : ℝ) (b a r : FiniteLaw S) (A : FiniteKernel S Y)
    (c : FiniteLaw Y) (ha : ∀ s, a s ≠ 0 → 0 < r s) (hb : ∀ s, b s ≠ 0 → 0 < a s)
    (hc : ∀ y, A.predictive r y ≠ 0 → 0 < c y) :
    let d := dampedStep a r A c
    generalized past d r A c - generalized past b r A c + 2 * finiteKL b d +
      discarded d a A = discarded b a A := by
  intro d
  let L := marginalCost a r A c
  have eqn (x : FiniteLaw S) (hx : ∀ s, x s ≠ 0 → 0 < a s) :
      generalized past x r A c + discarded x a A =
        past + 2 * (finiteKL x d - Real.log (EFEPolicy.efeControlPartition a (1/2) L)) := by
    have loss : finiteKL x a - finiteKL (A.predictive x) (A.predictive a) =
        discarded x a A := finiteKL_gap_eq_posterior x a A hx _ _
    rw [generalized_expansion past x a r A c (fun s hs => ha s (hx s hs).ne') hx hc,
      ← loss]
    change past + expectation x L + _ + _ + _ = past + 2 * (finiteKL x
      (ControlledMarkov.controlPosterior a (1/2) L) - _)
    rw [← EFEPolicy.efeControl_scaled_objective_eq_kl_sub_logPartition a (1/2) L x hx]
    ring
  have self := eqn d (stepSupport a r A c)
  rw [finiteKL_self] at self
  linarith only [self, eqn b hb]

/-- Unless the step is stationary, the objective strictly decreases. -/
theorem damped_descent (past : ℝ) (a r : FiniteLaw S) (A : FiniteKernel S Y)
    (c : FiniteLaw Y) (ha : ∀ s, a s ≠ 0 → 0 < r s)
    (hc : ∀ y, A.predictive r y ≠ 0 → 0 < c y) :
    let d := dampedStep a r A c
    generalized past d r A c + 2 * finiteKL a d ≤ generalized past a r A c := by
  intro d
  have h := damped_identity past a a r A c ha (selfSupport a) hc
  have zero : discarded a a A = 0 :=
    (discarded_eq_zero_iff a a A).mpr (fun _ _ => rfl)
  have loss : 0 ≤ discarded d a A := conditionalKL_nonneg _ _ _
  linarith only [h, zero, loss]

/-- A chain of damped steps stays on precisely the initial face. -/
theorem damped_support (a r : FiniteLaw S) (A : FiniteKernel S Y) (c : FiniteLaw Y)
    (n : ℕ) (s : S) :
    0 < ((fun w => dampedStep w r A c)^[n] a) s ↔ 0 < a s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (dampedStep_pos_iff _ r A c s).trans ih

/-- After n steps the excess cost against any supported competitor is
bounded without first finding an optimum. Starting at the prediction
covers the whole feasible face. -/
theorem damped_rate (past : ℝ) (b a r : FiniteLaw S) (A : FiniteKernel S Y)
    (c : FiniteLaw Y) (ha : ∀ s, a s ≠ 0 → 0 < r s) (hb : ∀ s, b s ≠ 0 → 0 < a s)
    (hc : ∀ y, A.predictive r y ≠ 0 → 0 < c y) (n : ℕ) :
    let x := (fun w => dampedStep w r A c)^[n] a
    (2 ^ n - 1) * (generalized past x r A c - generalized past b r A c) +
      2 ^ n * finiteKL b x ≤ finiteKL b a := by
  let step := fun w => dampedStep w r A c
  have supp := damped_support a r A c
  change (2 ^ n - 1) * (generalized past (step^[n] a) r A c - generalized past b r A c) +
    2 ^ n * finiteKL b (step^[n] a) ≤ finiteKL b a
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    let x := step^[n] a
    have hx : ∀ s, x s ≠ 0 → 0 < r s :=
      fun s hs => ha s ((supp n s).mp (selfSupport x s hs)).ne'
    have hbx : ∀ s, b s ≠ 0 → 0 < x s := fun s hs => (supp n s).mpr (hb s hs)
    have loss : finiteKL b x - finiteKL (A.predictive b) (A.predictive x) =
        discarded b x A := finiteKL_gap_eq_posterior b x A hbx _ _
    have drop : 0 ≤ discarded (step x) x A := conditionalKL_nonneg _ _ _
    have update : generalized past (step x) r A c - generalized past b r A c +
        2 * finiteKL b (step x) ≤ finiteKL b x := by
      linarith only [damped_identity past b x r A c hx hbx hc, loss, drop,
        finiteKL_nonneg (A.predictive b) (A.predictive x)]
    have mono : generalized past (step x) r A c ≤ generalized past x r A c := by
      linarith only [damped_descent past x r A c hx hc, finiteKL_nonneg x (step x)]
    have pos : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    linarith only [ih, mul_le_mul_of_nonneg_left mono (sub_nonneg.mpr pos),
      mul_le_mul_of_nonneg_left update (zero_le_one.trans pos)]

/-! ## Attainment on the supported simplex -/

private def face (r : FiniteLaw S) : Set (S → ℝ) :=
  {w | (∀ s, 0 ≤ w s) ∧ (∑ s, w s) = 1 ∧ ∀ s : {i // r i = 0}, w s = 0}

private theorem mem_face (a r : FiniteLaw S) (ha : ∀ s, a s ≠ 0 → 0 < r s) :
    a.mass ∈ face r := by
  refine ⟨a.nonneg, a.sum_one, fun s => ?_⟩
  exact Classical.byContradiction fun h => (ha s h).ne' s.property

private theorem compact_face (r : FiniteLaw S) : IsCompact (face r) := by
  have closed : IsClosed (face r) := by
    unfold face
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_iInter fun i => isClosed_eq (continuous_apply i.val) continuous_const))
  apply (isCompact_Icc : IsCompact
    (Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => (1 : ℝ)))).of_isClosed_subset closed
  intro w hw
  let x : FiniteLaw S := ⟨w, hw.1, hw.2.1⟩
  exact ⟨hw.1, x.mass_le_one⟩

private def score (past : ℝ) (r : FiniteLaw S) (A : FiniteKernel S Y)
    (c : FiniteLaw Y) (w : S → ℝ) : ℝ :=
  past + ((∑ s, -w s * Real.log (r s)) - ∑ s, Real.negMulLog (w s)) +
    (((∑ y, -(∑ s, w s * A s y) * Real.log (c y)) -
      ∑ y, Real.negMulLog (∑ s, w s * A s y)) +
      ∑ s, w s * entropy (A.row s))

private theorem score_eq (past : ℝ) (a r : FiniteLaw S) (A : FiniteKernel S Y)
    (c : FiniteLaw Y) (ha : ∀ s, a s ≠ 0 → 0 < r s)
    (hc : ∀ y, A.predictive r y ≠ 0 → 0 < c y) :
    score past r A c a.mass = generalized past a r A c := by
  have h := fun y hy => hc y (predictive_relativeSupport a r A ha y hy).ne'
  rw [generalized, predictiveCost, finiteKL_eq_crossEntropy_sub_entropy_of_relativeSupport _ _ ha,
    finiteKL_eq_crossEntropy_sub_entropy_of_relativeSupport _ _ h]
  rfl

/-- The entropy expression is continuous on the compact feasible face,
including its boundary. No positive lower bound on trial atoms is needed. -/
theorem exists_minimizer (past : ℝ) (r : FiniteLaw S) (A : FiniteKernel S Y)
    (c : FiniteLaw Y) (hc : ∀ y, A.predictive r y ≠ 0 → 0 < c y) :
    ∃ a : FiniteLaw S, (∀ s, a s ≠ 0 → 0 < r s) ∧
      ∀ b : FiniteLaw S, (∀ s, b s ≠ 0 → 0 < r s) →
        generalized past a r A c ≤ generalized past b r A c := by
  have cont : Continuous (score past r A c) := by
    unfold score
    fun_prop
  obtain ⟨w, hw, hmin⟩ := (compact_face r).exists_isMinOn
    ⟨r.mass, mem_face r r (selfSupport r)⟩ cont.continuousOn
  let a : FiniteLaw S := ⟨w, hw.1, hw.2.1⟩
  have ha : ∀ s, a s ≠ 0 → 0 < r s :=
    fun s hs => lt_of_le_of_ne (r.nonneg s) (fun h => hs (hw.2.2 ⟨s, h.symm⟩))
  refine ⟨a, ha, fun b hb => ?_⟩
  rw [← score_eq past a r A c ha hc, ← score_eq past b r A c hb hc]
  exact hmin (mem_face b r hb)

private def mix (a r : FiniteLaw S) (t : ℝ) (ht : 0 < t) (ht' : t < 1) : FiniteLaw S where
  mass s := (1 - t) * a s + t * r s
  nonneg s := add_nonneg (mul_nonneg (sub_nonneg.mpr ht'.le) (a.nonneg s))
    (mul_nonneg ht.le (r.nonneg s))
  sum_one := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, a.sum_one, r.sum_one]
    ring

/-- A minimizer cannot drop a possible state. Otherwise mixing in a small
amount of the prediction forces the KL from the prediction to the mixture
above the entire available objective improvement. -/
theorem minimizer_support (past : ℝ) (a r : FiniteLaw S) (A : FiniteKernel S Y)
    (c : FiniteLaw Y) (ha : ∀ s, a s ≠ 0 → 0 < r s)
    (hc : ∀ y, A.predictive r y ≠ 0 → 0 < c y)
    (hmin : ∀ b : FiniteLaw S, (∀ s, b s ≠ 0 → 0 < r s) →
      generalized past a r A c ≤ generalized past b r A c) :
    ∀ s, r s ≠ 0 → 0 < a s := by
  intro s hs
  by_contra! h
  have zero := le_antisymm h (a.nonneg s)
  let gap := generalized past r r A c - generalized past a r A c
  have hp := selfSupport r s hs
  have hgap : 0 ≤ gap := sub_nonneg.mpr (hmin r (selfSupport r))
  let t := Real.exp (-(gap + entropy r + 1) / r s)
  have ht : 0 < t := Real.exp_pos _
  have ht' : t < 1 := by
    apply Real.exp_lt_one_iff.mpr
    exact div_neg_of_neg_of_pos (by linarith only [hgap, entropy_nonneg r]) hp
  let b := mix a r t ht ht'
  have hb : ∀ i, b i ≠ 0 → 0 < r i := by
    intro i hi
    by_cases hr : r i = 0
    · have hz : a i = 0 := Classical.byContradiction fun hn => (ha i hn).ne' hr
      exact False.elim (hi (by simp [b, mix, hr, hz]))
    exact selfSupport r i hr
  have hab : ∀ i, a i ≠ 0 → 0 < b i := fun i hi =>
    add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht') (selfSupport a i hi))
      (mul_nonneg ht.le (r.nonneg i))
  have hrb : ∀ i, r i ≠ 0 → 0 < b i := fun i hi =>
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht'.le) (a.nonneg i))
      (mul_pos ht (selfSupport r i hi))
  let L := marginalCost b r A c
  have aff : expectation b L = (1 - t) * expectation a L + t * expectation r L := by
    simp only [expectation, b, mix, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  have upper : finiteKL r b ≤ gap := by
    have hx := generalized_expansion past b b r A c hb (selfSupport b) hc
    rw [finiteKL_self, finiteKL_self] at hx
    have h1 : past + expectation a L ≤ generalized past a r A c := by
      linarith only [generalized_expansion past a b r A c ha hab hc, finiteKL_nonneg a b,
        finiteKL_nonneg (A.predictive a) (A.predictive b)]
    have h2 : past + expectation r L + finiteKL r b ≤ generalized past r r A c := by
      linarith only [generalized_expansion past r b r A c (selfSupport r) hrb hc,
        finiteKL_nonneg (A.predictive r) (A.predictive b)]
    apply le_of_mul_le_mul_left _ ht
    unfold gap
    linarith only [hmin b hb, hx, aff, mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ht'.le),
      mul_le_mul_of_nonneg_left h2 ht.le]
  have small : b s ≤ t := by
    change (1 - t) * a s + t * r s ≤ t
    rw [zero, mul_zero, zero_add]
    exact mul_le_of_le_one_right ht.le (r.mass_le_one s)
  have lower : -(r s) * Real.log t ≤ crossEntropy r b := by
    apply le_trans (mul_le_mul_of_nonpos_left (Real.log_le_log (hrb s hs) small)
      (neg_nonpos.mpr (r.nonneg s)))
    exact Finset.single_le_sum (fun i _ => mul_nonneg_of_nonpos_of_nonpos
      (neg_nonpos.mpr (r.nonneg i)) (Real.log_nonpos (b.nonneg i) (b.mass_le_one i)))
        (Finset.mem_univ s)
  rw [finiteKL_eq_crossEntropy_sub_entropy_of_relativeSupport _ _ hrb] at upper
  have value : -(r s) * Real.log t = gap + entropy r + 1 := by
    unfold t
    rw [Real.log_exp]
    field_simp
  linarith only [value, lower, upper]

/-- Necessary as well as sufficient. The optimizer has exactly the support
of the prediction, hence all reachable reports have positive reference mass. -/
theorem minimizer_is_fixed_point (past : ℝ) (a r : FiniteLaw S) (A : FiniteKernel S Y)
    (c : FiniteLaw Y) (ha : ∀ s, a s ≠ 0 → 0 < r s)
    (hc : ∀ y, A.predictive r y ≠ 0 → 0 < c y)
    (hmin : ∀ b : FiniteLaw S, (∀ s, b s ≠ 0 → 0 < r s) →
      generalized past a r A c ≤ generalized past b r A c) :
    ControlledMarkov.controlPosterior r 1 (rowCost A c (A.predictive a)) = a := by
  have hra := minimizer_support past a r A c ha hc hmin
  let d := dampedStep a r A c
  have hd := hmin d (fun s h => ha s (stepSupport a r A c s h).ne')
  have fixed : d = a := by
    apply Eq.symm
    apply (finiteKL_eq_zero_iff a d).mp
    linarith only [hd, damped_descent past a r A c ha hc, finiteKL_nonneg a d]
  let b := ControlledMarkov.controlPosterior r 1 (rowCost A c (A.predictive a))
  have hb : ∀ s, b s ≠ 0 → 0 < r s := EFEPolicy.controlPosterior_relativeSupport r _ _
  have hba : ∀ s, b s ≠ 0 → 0 < a s := fun s h => hra s (hb s h).ne'
  have prog := damped_identity past b a r A c ha hba hc
  dsimp only at prog
  rw [show dampedStep a r A c = a from fixed,
    (discarded_eq_zero_iff a a A).mpr (fun _ _ => rfl)] at prog
  have loss : finiteKL b a - finiteKL (A.predictive b) (A.predictive a) =
      discarded b a A := finiteKL_gap_eq_posterior b a A hba _ _
  have supp (x : FiniteLaw S) (hx : ∀ s, x s ≠ 0 → 0 < r s) :=
    fun y hy => hc y (predictive_relativeSupport x r A hx y hy).ne'
  rw [generalized_certificate past a r A c (A.predictive a) ha (supp a ha)
      (selfSupport _), generalized_certificate past b r A c (A.predictive a) hb (supp b hb)
      (predictive_relativeSupport b a A hba), finiteKL_self (A.predictive a)] at prog
  apply (finiteKL_eq_zero_iff b a).mp
  linarith only [prog, loss, finiteKL_self b, finiteKL_nonneg b a, finiteKL_nonneg a b]

/-- The self-consistent state tilt exists and is unique, also for sparse
forecasts. The exact excess of any competitor is the sum of two KLs by
StateResolution.generalized_fixed_point_gap. -/
theorem existsUnique_fixed_point (r : FiniteLaw S) (A : FiniteKernel S Y) (c : FiniteLaw Y)
    (hc : ∀ y, A.predictive r y ≠ 0 → 0 < c y) :
    ∃! a : FiniteLaw S, ControlledMarkov.controlPosterior r 1
      (rowCost A c (A.predictive a)) = a := by
  obtain ⟨a, ha, hmin⟩ := exists_minimizer 0 r A c hc
  refine ⟨a, minimizer_is_fixed_point 0 a r A c ha hc hmin, ?_⟩
  intro b hfix
  by_contra hne
  have hb := EFEPolicy.controlPosterior_relativeSupport r 1 (rowCost A c (A.predictive b))
  rw [hfix] at hb
  exact (not_lt.mpr (hmin b hb))
    (generalized_fixed_point_strict 0 b a r A c ha hc hfix (Ne.symm hne))

/-- An explicit geometric rate in reverse KL to the optimizer. The direct
unit-precision substitution of the state tilt is not the update here. -/
theorem damped_optimum_rate (a r : FiniteLaw S) (A : FiniteKernel S Y) (c : FiniteLaw Y)
    (hc : ∀ y, A.predictive r y ≠ 0 → 0 < c y)
    (ha : ControlledMarkov.controlPosterior r 1 (rowCost A c (A.predictive a)) = a) (n : ℕ) :
    let x := (fun w => dampedStep w r A c)^[n] r
    2 ^ n * finiteKL a x ≤ finiteKL a r := by
  have har := EFEPolicy.controlPosterior_relativeSupport r 1 (rowCost A c (A.predictive a))
  rw [ha] at har
  intro x
  have hx : ∀ s, x s ≠ 0 → 0 < r s :=
    fun s h => (damped_support r r A c n s).mp (selfSupport x s h)
  have gap : 0 ≤ generalized 0 x r A c - generalized 0 a r A c := by
    rw [generalized_fixed_point_gap 0 a x r A c hx hc ha]
    exact add_nonneg (finiteKL_nonneg _ _) (finiteKL_nonneg _ _)
  have pos : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  exact le_trans (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr pos) gap))
    (damped_rate 0 a r r A c (selfSupport r) har hc n)

/-! ## Checking a rational approximation without trusting its producer -/

/-- Clear the rational probabilities in a sensor row with a common positive
denominator D. A zero entry contributes a zeroth power, even at a null report. -/
def marginalProduct (a r : FiniteLaw S) (A : FiniteKernel S Y) (c : FiniteLaw Y)
    (D : ℕ) (m : S → Y → ℕ) (s : S) : ℝ :=
  (a s / r s) ^ D * ∏ y, (A.predictive a y / (A s y * c y)) ^ m s y

theorem marginalProduct_spec (a r : FiniteLaw S) (A : FiniteKernel S Y) (c : FiniteLaw Y)
    (D : ℕ) (m : S → Y → ℕ) (hm : ∀ s y, (m s y : ℝ) = D * A s y)
    (ha : ∀ s, 0 < a s ↔ 0 < r s) (hc : ∀ y, A.predictive r y ≠ 0 → 0 < c y)
    (s : S) (hs : 0 < r s) :
    0 < marginalProduct a r A c D m s ∧
      Real.log (marginalProduct a r A c D m s) = D * marginalCost a r A c s := by
  have has := (ha s).mpr hs
  let v := A.predictive a
  let f := fun y => (v y / (A s y * c y)) ^ m s y
  have report (y : Y) (h : A s y ≠ 0) : 0 < v y ∧ 0 < A s y * c y := by
    have p := lt_of_le_of_ne (A.nonneg s y) h.symm
    have aux (x : FiniteLaw S) (hx : 0 < x s) : 0 < A.predictive x y := by
      rw [FiniteKernel.predictive_mass]
      exact lt_of_lt_of_le (mul_pos hx p) (Finset.single_le_sum
        (fun i _ => mul_nonneg (x.nonneg i) (A.nonneg i y)) (Finset.mem_univ s))
    exact ⟨aux a has, mul_pos p (hc y (aux r hs).ne')⟩
  have positive (y : Y) : 0 < f y := by
    by_cases h : A s y = 0
    · have zero : m s y = 0 := by simpa [h] using hm s y
      simp [f, zero]
    exact pow_pos (div_pos (report y h).1 (report y h).2) _
  have sum : ∑ y, Real.log (f y) = (D : ℝ) * rowCost A c v s := by
    unfold rowCost entropy crossEntropy
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold f
    rw [Real.log_pow, hm, show (A.row s) y = A s y from rfl, Real.negMulLog_eq_neg]
    by_cases h : A s y = 0
    · simp [h]
    have p := report y h
    rw [Real.log_div p.1.ne' p.2.ne', Real.log_mul h (right_ne_zero_of_mul p.2.ne')]
    ring
  have hp : 0 < ∏ y, f y := Finset.prod_pos (fun y _ => positive y)
  have hq := pow_pos (div_pos has hs) D
  refine ⟨mul_pos hq hp, ?_⟩
  change Real.log ((a s / r s) ^ D * ∏ y, f y) = _
  rw [Real.log_mul hq.ne' hp.ne', Real.log_pow, Real.log_div has.ne' hs.ne',
    Real.log_prod (fun y _ => (positive y).ne'), sum]
  change _ = (D : ℝ) * (rowCost A c v s + (Real.log (a s) - Real.log (r s)))
  ring

private theorem mean_le (w : FiniteLaw S) (f g : S → ℝ)
    (h : ∀ s, w s ≠ 0 → f s ≤ g s) : expectation w f ≤ expectation w g := by
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : w i = 0
  · simp [hi]
  exact mul_le_mul_of_nonneg_left (h i hi) (w.nonneg i)

private theorem mean_constant (w : FiniteLaw S) (k : ℝ) :
    expectation w (fun _ => k) = k := by
  rw [expectation, ← Finset.sum_mul, w.sum_one, one_mul]

/-- One finite set of rational comparisons bounds the error against every
supported competitor, including the true optimizer. The candidate may be
rounded, and need not be an exact iterate of the damped map. -/
theorem generalized_sub_le_product_bound (past : ℝ) (b a r : FiniteLaw S)
    (A : FiniteKernel S Y) (c : FiniteLaw Y) (D : ℕ) (m : S → Y → ℕ) (ε : ℝ)
    (hD : 0 < D) (hm : ∀ s y, (m s y : ℝ) = D * A s y)
    (ha : ∀ s, 0 < a s ↔ 0 < r s) (hb : ∀ s, b s ≠ 0 → 0 < r s)
    (hc : ∀ y, A.predictive r y ≠ 0 → 0 < c y)
    (bound : ∀ i j, 0 < r i → 0 < r j →
      marginalProduct a r A c D m i ≤ (1 + D * ε) * marginalProduct a r A c D m j) :
    generalized past a r A c - generalized past b r A c ≤ ε := by
  let L := marginalCost a r A c
  let P := marginalProduct a r A c D m
  have har : ∀ s, a s ≠ 0 → 0 < r s := fun s hs => (ha s).mp (selfSupport a s hs)
  have hba : ∀ s, b s ≠ 0 → 0 < a s := fun s hs => (ha s).mpr (hb s hs)
  have span (i j : S) (hi : a i ≠ 0) (hj : b j ≠ 0) : L i - ε ≤ L j := by
    obtain ⟨hpi, li⟩ := marginalProduct_spec a r A c D m hm ha hc i (har i hi)
    obtain ⟨hpj, lj⟩ := marginalProduct_spec a r A c D m hm ha hc j (hb j hj)
    have h : P i / P j ≤ 1 + D * ε :=
      (div_le_iff₀ hpj).mpr (bound i j (har i hi) (hb j hj))
    have logle := Real.log_le_sub_one_of_pos (div_pos hpi hpj)
    rw [Real.log_div hpi.ne' hpj.ne', li, lj] at logle
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < D by exact_mod_cast hD)
    linarith only [h, logle]
  have avg : expectation a L ≤ expectation b L + ε := by
    apply le_trans _ (mean_constant a (expectation b L + ε)).le
    apply mean_le
    intro i hi
    apply sub_le_iff_le_add.mp
    exact (mean_constant b (L i - ε)).symm.le.trans
      (mean_le b _ L (fun j hj => span i j hi hj))
  rw [generalized_expansion past a a r A c har (selfSupport a) hc,
    generalized_expansion past b a r A c hb hba hc, finiteKL_self, finiteKL_self]
  linarith only [avg, finiteKL_nonneg b a, finiteKL_nonneg (A.predictive b) (A.predictive a)]

/-! ## Inferring a policy and its future states together

Each policy i has a fixed finite past cost and a prediction r i. The same
sensor and preferences apply to all policies. Future laws may be chosen
independently for each policy. No penalty couples different future laws.
-/

variable {P : Type*} [Fintype P]

/-- Observed and future cost for policy i at the proposed state law x i. -/
def policyScore (past : P → ℝ) (r : P → FiniteLaw S) (A : FiniteKernel S Y)
    (c : FiniteLaw Y) (x : P → FiniteLaw S) (i : P) : ℝ :=
  generalized (past i) (x i) (r i) A c

/-- The unit-precision policy tilt based on the complete conditional costs. -/
def policyTilt (e : FiniteLaw P) (past : P → ℝ) (r : P → FiniteLaw S)
    (A : FiniteKernel S Y) (c : FiniteLaw Y) (x : P → FiniteLaw S) : FiniteLaw P :=
  ControlledMarkov.controlPosterior e 1 (policyScore past r A c x)

/-- Finite one-future-step objective. The policy KL has coefficient one.
The admissibility conditions for the conventional KL appear in the lemmas. -/
def total (e : FiniteLaw P) (past : P → ℝ) (r : P → FiniteLaw S)
    (A : FiniteKernel S Y) (c : FiniteLaw Y) (w : FiniteLaw P) (x : P → FiniteLaw S) : ℝ :=
  finiteKL w e + expectation w (policyScore past r A c x)

theorem policyTilt_pos_iff (e : FiniteLaw P) (past : P → ℝ) (r : P → FiniteLaw S)
    (A : FiniteKernel S Y) (c : FiniteLaw Y) (x : P → FiniteLaw S) (i : P) :
    0 < policyTilt e past r A c x i ↔ 0 < e i :=
  ControlledMarkov.boltzmannPosterior_pos_iff e _ i

/-- The conditional optima exist simultaneously. No reachable-report
assumption is needed for a policy excluded by the habit prior. -/
theorem exists_policy_fixed_points (e : FiniteLaw P) (r : P → FiniteLaw S)
    (A : FiniteKernel S Y) (c : FiniteLaw Y)
    (hc : ∀ i, 0 < e i → ∀ y, A.predictive (r i) y ≠ 0 → 0 < c y) :
    ∃ a : P → FiniteLaw S, ∀ i, 0 < e i →
      ControlledMarkov.controlPosterior (r i) 1 (rowCost A c (A.predictive (a i))) = a i := by
  have localOpt (i : P) : ∃ b : FiniteLaw S, 0 < e i →
      ControlledMarkov.controlPosterior (r i) 1 (rowCost A c (A.predictive b)) = b := by
    by_cases hi : 0 < e i
    · obtain ⟨b, hb⟩ := (existsUnique_fixed_point (r i) A c (hc i hi)).exists
      exact ⟨b, fun _ => hb⟩
    exact ⟨r i, fun h => (hi h).elim⟩
  exact Classical.skolem.mp localOpt

/-- Reweight a proposed family x and compare against any supported policy
law w and family b. The extra KL is from the competitor to the new policy.
This is an algebraic identity on real scores even before checking states. -/
theorem total_comparison (e : FiniteLaw P) (past : P → ℝ) (r : P → FiniteLaw S)
    (A : FiniteKernel S Y) (c : FiniteLaw Y) (w : FiniteLaw P)
    (x b : P → FiniteLaw S) (hw : ∀ i, w i ≠ 0 → 0 < e i) :
    let v := policyTilt e past r A c x
    total e past r A c v x - total e past r A c w b + finiteKL w v =
      expectation w (fun i => policyScore past r A c x i - policyScore past r A c b i) := by
  intro v
  have gap := EFEPolicy.efeControlObjective_sub_eq_kl_of_relativeSupport
    e 1 one_ne_zero (policyScore past r A c x) w hw
  simp only [EFEPolicy.efeControlObjective, inv_one, one_mul] at gap
  change expectation w (policyScore past r A c x) + finiteKL w e -
    (expectation v (policyScore past r A c x) + finiteKL v e) = finiteKL w v at gap
  simp only [total, expectation, mul_sub, Finset.sum_sub_distrib] at gap ⊢
  linarith only [gap]

/-- At the self-consistent solution the excess separates into policy KL
and two conditional KLs. Only a policy charged by w needs a supported trial.
Each occupied optimum charges precisely the states predicted for its policy. -/
theorem total_gap (e : FiniteLaw P) (past : P → ℝ) (r : P → FiniteLaw S)
    (A : FiniteKernel S Y) (c : FiniteLaw Y) (w : FiniteLaw P)
    (x a : P → FiniteLaw S) (hw : ∀ i, w i ≠ 0 → 0 < e i)
    (hx : ∀ i, w i ≠ 0 → ∀ s, x i s ≠ 0 → 0 < r i s)
    (hc : ∀ i, 0 < e i → ∀ y, A.predictive (r i) y ≠ 0 → 0 < c y)
    (ha : ∀ i, 0 < e i →
      ControlledMarkov.controlPosterior (r i) 1 (rowCost A c (A.predictive (a i))) = a i) :
    let v := policyTilt e past r A c a
    total e past r A c w x - total e past r A c v a =
      finiteKL w v + expectation w (fun i => finiteKL (x i) (a i) +
        finiteKL (A.predictive (x i)) (A.predictive (a i))) := by
  intro v
  have h := total_comparison e past r A c w a x hw
  have cost : expectation w (fun i => policyScore past r A c a i - policyScore past r A c x i) =
      -expectation w (fun i => finiteKL (x i) (a i) +
        finiteKL (A.predictive (x i)) (A.predictive (a i))) := by
    rw [expectation, expectation, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : w i = 0
    · simp [hi]
    have hpos := hw i hi
    rw [← generalized_fixed_point_gap (past i) (a i) (x i) (r i) A c (hx i hi)
      (hc i hpos) (ha i hpos), ← mul_neg, neg_sub]
    rfl
  rw [cost] at h
  linarith only [h]

/-- Exact equality determines the policy law uniquely. It determines the
future state law only for policies of positive habit mass. -/
theorem total_minimum (e : FiniteLaw P) (past : P → ℝ) (r : P → FiniteLaw S)
    (A : FiniteKernel S Y) (c : FiniteLaw Y) (w : FiniteLaw P)
    (x a : P → FiniteLaw S) (hw : ∀ i, w i ≠ 0 → 0 < e i)
    (hx : ∀ i, w i ≠ 0 → ∀ s, x i s ≠ 0 → 0 < r i s)
    (hc : ∀ i, 0 < e i → ∀ y, A.predictive (r i) y ≠ 0 → 0 < c y)
    (ha : ∀ i, 0 < e i →
      ControlledMarkov.controlPosterior (r i) 1 (rowCost A c (A.predictive (a i))) = a i) :
    let v := policyTilt e past r A c a
    total e past r A c v a ≤ total e past r A c w x ∧
      (total e past r A c w x = total e past r A c v a ↔
        w = v ∧ ∀ i, 0 < e i → x i = a i) := by
  intro v
  let loss := fun i => finiteKL (x i) (a i) + finiteKL (A.predictive (x i)) (A.predictive (a i))
  have hn (i : P) (_ : i ∈ Finset.univ) : 0 ≤ w i * loss i :=
    mul_nonneg (w.nonneg i) (add_nonneg (finiteKL_nonneg _ _) (finiteKL_nonneg _ _))
  have hsum : 0 ≤ expectation w loss := Finset.sum_nonneg hn
  have gap : total e past r A c w x - total e past r A c v a =
      finiteKL w v + expectation w loss := total_gap e past r A c w x a hw hx hc ha
  rw [← sub_nonneg, ← sub_eq_zero, gap]
  refine ⟨add_nonneg (finiteKL_nonneg _ _) hsum, ?_⟩
  constructor
  · intro heq
    have hpol := (finiteKL_eq_zero_iff w v).mp (by linarith only [heq, hsum, finiteKL_nonneg w v])
    refine ⟨hpol, fun i hi => ?_⟩
    have hp : 0 < w i := by
      rw [hpol]
      exact (policyTilt_pos_iff e past r A c a i).mpr hi
    have zero : expectation w loss = 0 := by linarith only [heq, hsum, finiteKL_nonneg w v]
    have term := (Finset.sum_eq_zero_iff_of_nonneg hn).mp zero i (Finset.mem_univ i)
    have hs := (mul_eq_zero.mp term).resolve_left hp.ne'
    unfold loss at hs
    apply (finiteKL_eq_zero_iff _ _).mp
    linarith only [hs, finiteKL_nonneg (x i) (a i),
      finiteKL_nonneg (A.predictive (x i)) (A.predictive (a i))]
  · rintro ⟨hpol, hagree⟩
    rw [(finiteKL_eq_zero_iff w v).mpr hpol, zero_add, expectation]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : w i = 0
    · rw [hi, zero_mul]
    simp [loss, hagree i (hw i hi), finiteKL_self]

private theorem tilt_shift (e : FiniteLaw P) (g f : P → ℝ) (V : ℝ)
    (hcost : ∀ i, 0 < e i → g i = V + f i) :
    ControlledMarkov.controlPosterior e 1 g = ControlledMarkov.controlPosterior e 1 f := by
  have scaled (i : P) : e i * Real.exp (-(1 * g i)) =
      Real.exp (-V) * (e i * Real.exp (-(1 * f i))) := by
    by_cases hi : e i = 0
    · simp [hi]
    rw [hcost i (selfSupport e i hi), one_mul, one_mul, neg_add, Real.exp_add]
    ring
  apply FiniteLaw.ext_mass
  funext i
  simp only [ControlledMarkov.controlPosterior, ControlledMarkov.boltzmannPosterior,
    ControlledMarkov.boltzmannWeight, ControlledMarkov.boltzmannPartition, scaled,
    ← Finset.mul_sum, mul_div_mul_left _ _ (Real.exp_pos (-V)).ne']

/-- At the forecasts a common finite past cost cancels from normalization.
The resulting law is the unit-precision EFE tilt, even with a sparse habit. -/
theorem policyTilt_at_prediction (m : ActiveInference.GenerativeModel P S Y) (V : ℝ)
    (hc : ∀ i, 0 < m.policyPrior i → ∀ y, 0 < ActiveInference.predictedOutcome m i y →
      0 < m.preferences y) :
    policyTilt m.policyPrior (fun _ => V) (ActiveInference.predictedState m) m.likelihood
      m.preferences (ActiveInference.predictedState m) =
        ControlledMarkov.controlPosterior m.policyPrior 1 (ActiveInference.expectedFreeEnergy m) := by
  apply tilt_shift _ _ _ V
  exact fun i hi => generalized_at_prediction V m i (hc i hi)

/-- If the future problem and trial are identical across policies, only
the past costs enter the posterior odds, for any common future trial. -/
theorem policyTilt_common_future (e : FiniteLaw P) (past : P → ℝ) (r : FiniteLaw S)
    (A : FiniteKernel S Y) (c : FiniteLaw Y) (x : FiniteLaw S) :
    policyTilt e past (fun _ => r) A c (fun _ => x) =
      ControlledMarkov.controlPosterior e 1 past := by
  apply tilt_shift _ _ _ (finiteKL x r + predictiveCost x A c)
  intro i _
  unfold policyScore generalized
  ring

/-- Even when state laws may be varied independently, a shared future
problem has one common optimal law on all occupied policies. The optimal
policy law is the tilt by past costs alone. -/
theorem common_future_minimum (e : FiniteLaw P) (past : P → ℝ) (r : FiniteLaw S)
    (A : FiniteKernel S Y) (c : FiniteLaw Y)
    (hc : ∀ y, A.predictive r y ≠ 0 → 0 < c y) :
    let v := ControlledMarkov.controlPosterior e 1 past
    let J := total e past (fun _ => r) A c
    ∃ a : FiniteLaw S, (∀ s, 0 < a s ↔ 0 < r s) ∧
      ∀ (w : FiniteLaw P) (x : P → FiniteLaw S),
        (∀ i, w i ≠ 0 → 0 < e i) → (∀ i, w i ≠ 0 → ∀ s, x i s ≠ 0 → 0 < r s) →
        J v (fun _ => a) ≤ J w x ∧
          (J w x = J v (fun _ => a) ↔ w = v ∧ ∀ i, 0 < e i → x i = a) := by
  intro v J
  obtain ⟨a, ha⟩ := (existsUnique_fixed_point r A c hc).exists
  refine ⟨a, ?_, ?_⟩
  · intro s
    have h := ControlledMarkov.boltzmannPosterior_pos_iff r
      (fun i => 1 * rowCost A c (A.predictive a) i) s
    change 0 < ControlledMarkov.controlPosterior r 1 (rowCost A c (A.predictive a)) s ↔ _ at h
    rw [ha] at h
    exact h
  intro w x hw hx
  have h := total_minimum e past (fun _ => r) A c w x (fun _ => a) hw hx
    (fun _ _ => hc) (fun _ _ => ha)
  rw [policyTilt_common_future] at h
  exact h

/-- A checked approximation for one common future problem bounds the
joint error even against policy-dependent alternatives. The exact policy
weights depend only on the observed costs and the habit. -/
theorem common_future_bound (e : FiniteLaw P) (past : P → ℝ) (r : FiniteLaw S)
    (A : FiniteKernel S Y) (c : FiniteLaw Y) (w : FiniteLaw P)
    (x : FiniteLaw S) (b : P → FiniteLaw S) (ε : ℝ)
    (hw : ∀ i, w i ≠ 0 → 0 < e i)
    (hb : ∀ i, w i ≠ 0 → ∀ s, b i s ≠ 0 → 0 < r s)
    (bound : ∀ (V : ℝ) (y : FiniteLaw S), (∀ s, y s ≠ 0 → 0 < r s) →
      generalized V x r A c - generalized V y r A c ≤ ε) :
    let v := ControlledMarkov.controlPosterior e 1 past
    let J := total e past (fun _ => r) A c
    J v (fun _ => x) - J w b + finiteKL w v ≤ ε := by
  dsimp only
  rw [← policyTilt_common_future e past r A c x, total_comparison e past _ A c w _ b hw]
  apply le_trans _ (mean_constant w ε).le
  apply mean_le
  exact fun i hi => bound (past i) (b i) (hb i hi)

/-- For rational problems, a common sensor denominator and a separate
product certificate per occupied policy suffice. The bound holds against
every admissible joint competitor, with its policy KL still on the left. -/
theorem total_sub_le_product_bound (e : FiniteLaw P) (past : P → ℝ) (r : P → FiniteLaw S)
    (A : FiniteKernel S Y) (c : FiniteLaw Y) (w : FiniteLaw P)
    (x b : P → FiniteLaw S) (D : ℕ) (m : S → Y → ℕ) (ε : ℝ)
    (hD : 0 < D) (hm : ∀ s y, (m s y : ℝ) = D * A s y)
    (hw : ∀ i, w i ≠ 0 → 0 < e i)
    (hx : ∀ i, 0 < e i → ∀ s, 0 < x i s ↔ 0 < r i s)
    (hb : ∀ i, w i ≠ 0 → ∀ s, b i s ≠ 0 → 0 < r i s)
    (hc : ∀ i, 0 < e i → ∀ y, A.predictive (r i) y ≠ 0 → 0 < c y)
    (bound : ∀ i, 0 < e i → ∀ s t, 0 < r i s → 0 < r i t →
      marginalProduct (x i) (r i) A c D m s ≤
        (1 + D * ε) * marginalProduct (x i) (r i) A c D m t) :
    let v := policyTilt e past r A c x
    total e past r A c v x - total e past r A c w b + finiteKL w v ≤ ε := by
  intro v
  rw [total_comparison e past r A c w x b hw]
  apply le_trans _ (mean_constant w ε).le
  apply mean_le
  intro i hi
  have h := hw i hi
  exact generalized_sub_le_product_bound (past i) (b i) (x i) (r i) A c D m ε hD hm
    (hx i h) (hb i hi) (hc i h) (bound i h)

/-- Run n exact half steps from each prediction, then normalize the policy
weights once. This bound holds for every admissible competitor (w,b).
In particular, using the optimizer bounds the joint objective gap and
both reverse divergences at geometric rates. -/
theorem total_damped_rate (e : FiniteLaw P) (past : P → ℝ) (r : P → FiniteLaw S)
    (A : FiniteKernel S Y) (c : FiniteLaw Y) (w : FiniteLaw P)
    (b : P → FiniteLaw S) (hw : ∀ i, w i ≠ 0 → 0 < e i)
    (hb : ∀ i, w i ≠ 0 → ∀ s, b i s ≠ 0 → 0 < r i s)
    (hc : ∀ i, 0 < e i → ∀ y, A.predictive (r i) y ≠ 0 → 0 < c y) (n : ℕ) :
    let x := fun i => (fun u => dampedStep u (r i) A c)^[n] (r i)
    let v := policyTilt e past r A c x
    (2 ^ n - 1) * (total e past r A c v x - total e past r A c w b + finiteKL w v) +
      2 ^ n * expectation w (fun i => finiteKL (b i) (x i)) ≤
        expectation w (fun i => finiteKL (b i) (r i)) := by
  intro x v
  rw [total_comparison e past r A c w x b hw]
  simp only [expectation, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : w i = 0
  · simp [hi]
  have h := damped_rate (past i) (b i) (r i) (r i) A c (selfSupport _) (hb i hi) (hc i (hw i hi)) n
  rw [mul_left_comm ((2 : ℝ) ^ n - 1) (w i), mul_left_comm ((2 : ℝ) ^ n) (w i), ← mul_add]
  exact mul_le_mul_of_nonneg_left h (w.nonneg i)

/-! ## A policy comparison after a change of state resolution -/

variable {Z : Type*} [Fintype Z]

/-- Evaluate the grouped trial using a separate Bayesian lift for each
prediction. The common fine sensor can induce different sensors on cells.
The same evidence offset is retained when grouping the two observed laws. -/
def groupedTotal (e : FiniteLaw P) (q p : P → FiniteLaw S) (surprise : P → ℝ)
    (r : P → FiniteLaw S) (A : FiniteKernel S Y) (c : FiniteLaw Y)
    (C : FiniteKernel S Z) (f : P → Z → FiniteLaw S)
    (w : FiniteLaw P) (b : P → FiniteLaw Z) : ℝ :=
  finiteKL w e + expectation w (fun i =>
    generalized (observed (C.predictive (q i)) (C.predictive (p i)) (surprise i))
      (b i) (C.predictive (r i)) (A.comp (bayesReverse (r i) C (f i))) c)

/-- Compare any grouped policy and family of cell laws to the joint fine
optimum. After restoring discarded observed KL, the excess consists of
policy KL, within-cell information, lost cell KL and the two divergences
from the lifted candidate to the fine optimum. -/
theorem grouped_total_gap (e : FiniteLaw P) (q p : P → FiniteLaw S) (surprise : P → ℝ)
    (r : P → FiniteLaw S) (A : FiniteKernel S Y) (c : FiniteLaw Y)
    (C : FiniteKernel S Z) (f : P → Z → FiniteLaw S)
    (w : FiniteLaw P) (b : P → FiniteLaw Z) (a : P → FiniteLaw S)
    (hw : ∀ i, w i ≠ 0 → 0 < e i)
    (hq : ∀ i, 0 < e i → ∀ s, q i s ≠ 0 → 0 < p i s)
    (hb : ∀ i, w i ≠ 0 → ∀ z, b i z ≠ 0 → 0 < C.predictive (r i) z)
    (hc : ∀ i, 0 < e i → ∀ y, A.predictive (r i) y ≠ 0 → 0 < c y)
    (ha : ∀ i, 0 < e i →
      ControlledMarkov.controlPosterior (r i) 1 (rowCost A c (A.predictive (a i))) = a i) :
    let V := fun i => observed (q i) (p i) (surprise i)
    let v := policyTilt e V r A c a
    let R := fun i => bayesReverse (r i) C (f i)
    let x := fun i => (R i).predictive (b i)
    groupedTotal e q p surprise r A c C f w b - total e V r A c v a +
      expectation w (fun i => discarded (q i) (p i) C) =
        finiteKL w v + expectation w (fun i =>
          (within (b i) (R i) A + discarded (b i) (C.predictive (r i)) (R i)) +
          (finiteKL (x i) (a i) + finiteKL (A.predictive (x i)) (A.predictive (a i)))) := by
  intro V v R x
  have recovers (i : P) : (R i).predictive (C.predictive (r i)) = r i :=
    bayesReverse_recovers (r i) C (f i)
  have hx : ∀ i, w i ≠ 0 → ∀ s, x i s ≠ 0 → 0 < r i s := by
    intro i hi
    have h := predictive_relativeSupport (b i) (C.predictive (r i)) (R i) (hb i hi)
    rw [recovers] at h
    exact h
  have grouped : groupedTotal e q p surprise r A c C f w b - total e V r A c w x +
      expectation w (fun i => discarded (q i) (p i) C) =
      expectation w (fun i => within (b i) (R i) A + discarded (b i) (C.predictive (r i)) (R i)) := by
    rw [groupedTotal, total, add_sub_add_left_eq_sub]
    simp only [expectation, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : w i = 0
    · simp [hi]
    have h := generalized_gap (q i) (p i) C (hq i (hw i hi)) (surprise i)
      (b i) (C.predictive (r i)) (hb i hi) (R i) A c
    rw [recovers] at h
    rw [← mul_sub, ← mul_add]
    apply congrArg (w i * ·)
    exact eq_sub_iff_add_eq.mp h
  have fine := total_gap e V r A c w x a hw hx hc ha
  have add (g h : P → ℝ) : expectation w (fun i => g i + h i) =
      expectation w g + expectation w h := by
    simp only [expectation, mul_add, Finset.sum_add_distrib]
  rw [add]
  linarith only [grouped, fine]

/-- Grouping cannot improve on the joint fine optimum by more than the
weighted observed KL it discards. The same budget also pays for any shift
of the candidate policy law away from the fine optimum. -/
theorem grouped_total_lower_bound (e : FiniteLaw P) (q p : P → FiniteLaw S)
    (surprise : P → ℝ) (r : P → FiniteLaw S) (A : FiniteKernel S Y) (c : FiniteLaw Y)
    (C : FiniteKernel S Z) (f : P → Z → FiniteLaw S)
    (w : FiniteLaw P) (b : P → FiniteLaw Z) (a : P → FiniteLaw S)
    (hw : ∀ i, w i ≠ 0 → 0 < e i)
    (hq : ∀ i, 0 < e i → ∀ s, q i s ≠ 0 → 0 < p i s)
    (hb : ∀ i, w i ≠ 0 → ∀ z, b i z ≠ 0 → 0 < C.predictive (r i) z)
    (hc : ∀ i, 0 < e i → ∀ y, A.predictive (r i) y ≠ 0 → 0 < c y)
    (ha : ∀ i, 0 < e i →
      ControlledMarkov.controlPosterior (r i) 1 (rowCost A c (A.predictive (a i))) = a i) :
    let V := fun i => observed (q i) (p i) (surprise i)
    let v := policyTilt e V r A c a
    total e V r A c v a + finiteKL w v ≤ groupedTotal e q p surprise r A c C f w b +
      expectation w (fun i => discarded (q i) (p i) C) := by
  intro V v
  have gap := grouped_total_gap e q p surprise r A c C f w b a hw hq hb hc ha
  have h : finiteKL w v ≤ groupedTotal e q p surprise r A c C f w b - total e V r A c v a +
      expectation w (fun i => discarded (q i) (p i) C) := by
    rw [gap]
    apply le_add_of_nonneg_right
    exact Finset.sum_nonneg fun i _ => mul_nonneg (w.nonneg i)
      (add_nonneg (add_nonneg (within_nonneg _ _ _) (conditionalKL_nonneg _ _ _))
        (add_nonneg (finiteKL_nonneg _ _) (finiteKL_nonneg _ _)))
  linarith only [h]

end
end FEP.GeneralizedInference
