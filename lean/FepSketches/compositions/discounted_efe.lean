module
public import FepSketches.compositions.discounted_control
public import FepSketches.active_inference
public import FepSketches.temporal_inference

@[expose] public section

/-!
# Discounted active inference by Bayesian replanning

A chart gives concrete state laws and a posterior update closed on its
indices. The score at each node is the catalog expected free energy.
A separate absorbing outcome represents discounting in the existing
undiscounted sophisticated finite-horizon recursion.
-/

namespace FEPComposed.DiscountedEFE

open FEP FEP.ActiveInference FEP.ControlledMarkov FEP.TemporalInference
open FEPComposed.DiscountedControl Finset Filter
open scoped Topology

noncomputable section

variable {B A S Y : Type*} [Fintype A] [Fintype S] [Fintype Y]

/-- A belief at each index, closed under every possible observation.
Full support is required of predictions and preferences, not the prior
or each individual likelihood row. -/
structure Chart (B A S Y : Type*) [Fintype A] [Fintype S] [Fintype Y] where
  world : GenerativeModel A S Y
  belief : B → FiniteLaw S
  update : B → A → Y → B
  support : ∀ b, FullSupport (withInitialState world (belief b))
  bayes : ∀ b a y,
    belief (update b a y) = forwardFilter (belief b) (world.transition a)
      world.likelihood y ((support b).outcome_pos a y)

variable (C : Chart B A S Y) (β : ℝ) (h0 : 0 ≤ β) (h1 : β < 1)

def process : Model B A Y where
  observation b a := predictedOutcome (withInitialState C.world (C.belief b)) a
  update := C.update
  stage b a := expectedFreeEnergy (withInitialState C.world (C.belief b)) a
  discount := β
  nonneg := h0
  lt_one := h1

theorem reconstruction (b : B) (a : A) (y : Y) (s : S) :
    C.belief (C.update b a y) s * (process C β h0 h1).observation b a y =
      (C.world.transition a).predictive (C.belief b) s * C.world.likelihood s y := by
  rw [C.bayes]
  exact forwardFilter_reconstruction _ _ _ _ _ _

theorem risk_form (b : B) (a : A) :
    (process C β h0 h1).stage b a =
      risk (withInitialState C.world (C.belief b)) a +
        ambiguity (withInitialState C.world (C.belief b)) a :=
  expectedFreeEnergy_eq_risk_add_ambiguity _ _ (C.support b)

theorem stage_nonneg (b : B) (a : A) : 0 ≤ (process C β h0 h1).stage b a :=
  expectedFreeEnergy_nonneg _ _ (C.support b)

/-- A concrete closed chart: the state is read perfectly after any
strictly positive transition. No positivity of the current state is assumed. -/
def observed [DecidableEq S] (T : A → FiniteKernel S S)
    (pref : FiniteLaw S) (prior : FiniteLaw A)
    (hp : ∀ s, 0 < pref s) (ht : ∀ a s t, 0 < T a s t) : Chart S A S S where
  world := ⟨pref, T, FiniteKernel.identity, pref, prior⟩
  belief := FiniteLaw.pointMass
  update _ _ y := y
  support b := by
    have h (a : A) (s : S) : 0 < (T a).predictive (FiniteLaw.pointMass b) s := by
      simpa [FiniteKernel.predictive_mass, FiniteLaw.pointMass] using ht a b s
    refine ⟨h, ?_, hp⟩
    intro a y
    change 0 < (FiniteKernel.identity).predictive ((T a).predictive (FiniteLaw.pointMass b)) y
    rw [FiniteKernel.predictive_identity]
    exact h a y
  bayes b a y := by
    apply FiniteLaw.ext_mass
    funext s
    have h (t : S) : 0 < (T a).predictive (FiniteLaw.pointMass b) t := by
      simpa [FiniteKernel.predictive_mass, FiniteLaw.pointMass] using ht a b t
    let q := (T a).predictive (FiniteLaw.pointMass b)
    have he : (FiniteKernel.identity).predictive q y = q y := by
      rw [FiniteKernel.predictive_identity]
    change (if s = y then (1:ℝ) else 0) =
      q s * (if y = s then 1 else 0) / (FiniteKernel.identity).predictive q y
    rw [he]
    by_cases hsy : s = y
    · subst s
      simp [div_self (show q y ≠ 0 from (h y).ne')]
    · simp [hsy, Ne.symm hsy]

variable [Fintype B] [Nonempty A]

theorem infinite_backup (b : B) :
    let M := process C β h0 h1
    let v := optimalValue M (finite_attained M)
    let a := stationary M (finite_attained M) b
    v b = expectedFreeEnergy (withInitialState C.world (C.belief b)) a +
      β * ∑ y, predictedOutcome (withInitialState C.world (C.belief b)) a y *
        v (C.update b a y) :=
  stationary_eq (process C β h0 h1) (finite_attained _) b

variable (M : Model B A Y)

omit [Fintype B] [Nonempty A] [Fintype A] in
def survive (p : FiniteLaw Y) : FiniteLaw (Option Y) where
  mass
    | none => 1 - M.discount
    | some y => M.discount * p y
  nonneg y := by
    cases y with
    | none => exact sub_nonneg.mpr M.lt_one.le
    | some y => exact mul_nonneg M.nonneg (p.nonneg y)
  sum_one := by
    rw [Fintype.sum_option]
    simp only [← mul_sum, p.sum_one, mul_one, sub_add_cancel]

/-- A failed continuation draw ends the episode permanently. It does
not change the current EFE or conflate a missing report with a real one. -/
def finite : SophisticatedEFEModel (Option B) A (Option Y) where
  observationLaw
    | none, _ => by classical exact FiniteLaw.pointMass none
    | some b, a => survive M (M.observation b a)
  update
    | some b, a, some y => some (M.update b a y)
    | _, _, _ => none
  stageEFE
    | _, none, _ => 0
    | _, some b, a => M.stage b a

theorem absorbed (n : ℕ) : sophisticatedEFEValue (finite M) n none = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sophisticatedEFEValue_succ]
    simp only [finite] at ih ⊢
    simp [ih]

def truncated (n : ℕ) (b : B) := sophisticatedEFEValue (finite M) n (some b)

theorem expected_branch (n : ℕ) (b : B) (a : A) :
    (finite M).stageEFE n (some b) a +
      ∑ y, (finite M).observationLaw (some b) a y *
        sophisticatedEFEValue (finite M) n ((finite M).update (some b) a y) =
      Q M (truncated M n) b a := by
  rw [Fintype.sum_option]
  have h := absorbed M n
  simp only [Q, backup, truncated, finite, survive, mul_assoc, ← mul_sum] at h ⊢
  rw [h]
  simp

theorem transfer_step (n : ℕ) (b : B) :
    truncated M (n+1) b = bellman M (finite_attained M) (truncated M n) b := by
  change sophisticatedEFEValue _ _ _ = _
  rw [sophisticatedEFEValue_succ, expected_branch]
  refine le_antisymm ?_ (bellman_le M _ _ _ _)
  have h := sophisticatedEFEAction_le (finite M) n (some b)
    (select M (finite_attained M) (truncated M n) b)
  rw [expected_branch, expected_branch] at h
  exact h

theorem finite_transfer (n : ℕ) :
    truncated M n = (bellman M (finite_attained M))^[n] 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    exact funext (transfer_step M n)

/-- Existing sophisticated EFE values with survival probability β converge
to the stationary discounted optimum. The trial-value bound is computable. -/
theorem finite_error (n : ℕ) :
    dist (truncated M n) (optimalValue M (finite_attained M)) ≤
      dist 0 (bellman M (finite_attained M) 0) * M.discount^n / (1 - M.discount) := by
  rw [finite_transfer]
  exact iterate_bound M _ _ n

theorem sophisticated_limit (b : B) :
    Tendsto (fun n ↦ sophisticatedEFEValue (finite (process C β h0 h1)) n (some b))
      atTop (𝓝 (optimalValue (process C β h0 h1) (finite_attained _) b)) := by
  let N := process C β h0 h1
  change Tendsto (fun n ↦ truncated N n b) _ _
  simp_rw [finite_transfer]
  exact (tendsto_pi_nhds.mp (iterate_tendsto N (finite_attained _) 0)) b

omit [Fintype B] [Nonempty A] [Fintype A] [Fintype Y] in
theorem protect (q₀ q₁ z₀ z₁ ε : ℝ)
    (h₀ : |q₀-z₀| ≤ ε) (h₁ : |q₁-z₁| ≤ ε)
    (margin : 2*ε < z₁-z₀) : q₀ < q₁ := by
  obtain ⟨a₀, ha₀⟩ := abs_le.mp h₀
  obtain ⟨a₁, ha₁⟩ := abs_le.mp h₁
  linarith

/-- One finite backup and its residual can certify the actual infinite
decision. Strict separation avoids any assumption on tie breaking. -/
theorem certify (v : B → ℝ) (b : B) (a : A)
    (gap : ∀ u, u ≠ a →
      2 * (M.discount * (dist v (bellman M (finite_attained M) v) / (1 - M.discount))) <
        Q M v b u - Q M v b a) :
    stationary M (finite_attained M) b = a := by
  let H := finite_attained M
  let V := optimalValue M H
  have err (u : A) : |Q M V b u - Q M v b u| ≤
      M.discount * (dist v (bellman M H v) / (1 - M.discount)) := by
    rw [← Real.dist_eq]
    apply (Q_dist M V v b u).trans
    rw [dist_comm V v]
    exact mul_le_mul_of_nonneg_left (residual_bound M H v) M.nonneg
  by_contra ne
  have h := protect _ _ _ _ _ (err a) (err (stationary M H b)) (gap _ ne)
  exact h.not_ge (bellman_le M H V b a)

end

end FEPComposed.DiscountedEFE
