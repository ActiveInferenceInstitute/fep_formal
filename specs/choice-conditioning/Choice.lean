import FepSketches.finite_markov_dynamics
import FepSketches.variational_duality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Comparing two finite decisions with the same conditional outcome kernel.
Intervening holds the predictive state law fixed. Observing a choice conditions it.
These are explicit modeling hypotheses. Nothing here identifies interventions
from observational data without them. -/

namespace Choice

open FEP FEP.FiniteMarkovDynamics FEP.VariationalDuality Finset

variable {S C : Type*} [Fintype S] [Fintype C]

/-- The score change, scaled by the probability of seeing the choice, is the
covariance of its state-dependent probability and the payoff. -/
theorem scaled_gap (p : FiniteLaw S) (Q : FiniteKernel S C)
    (c : C) (hc : 0 < Q.predictive p c) (v : S → ℝ) :
    (expectation (Q.posterior p c hc) v - expectation p v) * Q.predictive p c =
      ∑ s, p s * (Q s c - Q.predictive p c) * v s := by
  unfold expectation
  rw [sub_mul, sum_mul, sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  rw [mul_right_comm (Q.posterior p c hc s), FiniteKernel.posterior_mul_predictive]
  ring

/-- Only on-support propensities matter. Equality for one score alone is weaker. -/
theorem unchanged_iff (p : FiniteLaw S) (Q : FiniteKernel S C)
    (c : C) (hc : 0 < Q.predictive p c) :
    Q.posterior p c hc = p ↔ ∀ s, 0 < p s → Q s c = Q.predictive p c := by
  constructor
  · intro h s hs
    have r := FiniteKernel.posterior_mul_predictive p Q c hc s
    rw [h] at r
    exact mul_left_cancel₀ hs.ne' r.symm
  · intro h
    apply FiniteLaw.ext_mass
    funext s
    apply mul_right_cancel₀ hc.ne'
    rw [FiniteKernel.posterior_mul_predictive]
    rcases (p.nonneg s).eq_or_lt with hz | hp
    · rw [← hz, zero_mul, zero_mul]
    · rw [h s hp]

/-- An observer cannot distinguish two finite state laws by a unit-range
payoff more sharply than total variation. -/
theorem score_upper (p q : FiniteLaw S) (v : S → ℝ)
    (hv : ∀ s, v s ∈ Set.Icc (0 : ℝ) 1) :
    expectation p v - expectation q v ≤ totalVariation p q := by
  have bound : (∑ s, (p s * v s - q s * v s)) ≤
      ∑ s, ((1 / 2 : ℝ) * |p s - q s| + (1 / 2 : ℝ) * (p s - q s)) := by
    apply sum_le_sum
    intro s _
    rcases le_total (q s) (p s) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hv s).2)]
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (hv s).1]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib,
      p.sum_one, q.sum_one, sub_self, mul_zero, add_zero] at bound
  exact bound

/-- A binary payoff achieves the bound. This is sharp for the class of all
unit-range scores, even if a particular experimental reward is less sensitive. -/
theorem sharp (p q : FiniteLaw S) :
    ∃ v : S → ℝ, (∀ s, v s ∈ Set.Icc (0 : ℝ) 1) ∧
      expectation p v - expectation q v = totalVariation p q := by
  classical
  let v : S → ℝ := fun s => if q s ≤ p s then 1 else 0
  refine ⟨v, ?_, ?_⟩
  · intro s
    simp only [v]
    split <;> simp
  · have h : (∑ s, (p s * v s - q s * v s)) =
        ∑ s, ((1 / 2 : ℝ) * |p s - q s| + (1 / 2 : ℝ) * (p s - q s)) := by
      apply sum_congr rfl
      intro s _
      by_cases hs : q s ≤ p s
      · simp only [v, ite_eq_left hs, abs_of_nonneg (sub_nonneg.mpr hs)]
        ring
      · simp only [v, ite_eq_right hs, abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hs))]
        ring
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib,
        p.sum_one, q.sum_one, sub_self, mul_zero, add_zero] at h
    exact h

/-- A sufficient margin for comparing two choices evaluated under different
posterior reweightings. Each candidate can have its own predictive law. -/
theorem ranking_stable (p₁ p₂ q₁ q₂ : FiniteLaw S) (v₁ v₂ : S → ℝ)
    (h₁ : ∀ s, v₁ s ∈ Set.Icc (0 : ℝ) 1) (h₂ : ∀ s, v₂ s ∈ Set.Icc (0 : ℝ) 1)
    (hgap : totalVariation p₁ q₁ + totalVariation q₂ p₂ <
      expectation p₁ v₁ - expectation p₂ v₂) :
    expectation q₂ v₂ < expectation q₁ v₁ := by
  linarith [score_upper p₁ q₁ v₁ h₁, score_upper q₂ p₂ v₂ h₂]

/-- Mask the choice with an independent draw having the same marginal.
The mask rate is 1-t. Neither the historical evidence nor the reward changes. -/
noncomputable def masked (p : FiniteLaw S) (Q : FiniteKernel S C)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : FiniteKernel S C where
  mass s c := (1 - t) * Q.predictive p c + t * Q s c
  nonneg s c :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ((Q.predictive p).nonneg c))
      (mul_nonneg ht.1 (Q.nonneg s c))
  sum_one s := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, (Q.predictive p).sum_one, Q.sum_one]
    ring

theorem masked_predictive (p : FiniteLaw S) (Q : FiniteKernel S C)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (masked p Q t ht).predictive p = Q.predictive p := by
  apply FiniteLaw.ext_mass
  funext c
  change (∑ s, p s * ((1 - t) * Q.predictive p c + t * Q s c)) = Q.predictive p c
  simp_rw [mul_add, mul_left_comm _ t]
  rw [sum_add_distrib, ← sum_mul, p.sum_one, ← mul_sum, ← FiniteKernel.predictive_mass]
  ring

/-- Positive choice mass is an explicit premise on the original channel.
The same positivity holds for every masked channel by marginal invariance. -/
theorem masked_posterior (p : FiniteLaw S) (Q : FiniteKernel S C) (c : C)
    (hc : 0 < Q.predictive p c) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (s : S) :
    (masked p Q t ht).posterior p c (by rwa [masked_predictive]) s =
      (1 - t) * p s + t * Q.posterior p c hc s := by
  apply mul_right_cancel₀ hc.ne'
  have bayes := FiniteKernel.posterior_mul_predictive p (masked p Q t ht) c
    (by rwa [masked_predictive]) s
  conv_lhs at bayes =>
    rhs
    rw [masked_predictive]
  rw [bayes, add_mul, mul_assoc t, FiniteKernel.posterior_mul_predictive]
  change p s * ((1 - t) * Q.predictive p c + t * Q s c) = _
  ring

theorem affine_score (p : FiniteLaw S) (Q : FiniteKernel S C) (c : C)
    (hc : 0 < Q.predictive p c) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (v : S → ℝ) :
    expectation ((masked p Q t ht).posterior p c (by rwa [masked_predictive])) v =
      (1 - t) * expectation p v + t * expectation (Q.posterior p c hc) v := by
  unfold expectation
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  rw [masked_posterior p Q c hc t ht]
  ring

theorem linear_distance (p : FiniteLaw S) (Q : FiniteKernel S C) (c : C)
    (hc : 0 < Q.predictive p c) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    totalVariation ((masked p Q t ht).posterior p c (by rwa [masked_predictive])) p =
      t * totalVariation (Q.posterior p c hc) p := by
  unfold totalVariation
  rw [mul_left_comm t]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro s _
  rw [masked_posterior p Q c hc t ht,
      show (1 - t) * p s + t * Q.posterior p c hc s - p s =
        t * (Q.posterior p c hc s - p s) by ring, abs_mul, abs_of_nonneg ht.1]

/-! A binary state, a binary report and three unit-range payoffs. -/
namespace Binary

noncomputable def prior : FiniteLaw Bool where
  mass _ := 1 / 2
  nonneg _ := by norm_num
  sum_one := by norm_num [Fintype.sum_bool]

noncomputable def report : FiniteKernel Bool Bool where
  mass s c := if s = c then 4 / 5 else 1 / 5
  nonneg s c := by split <;> norm_num
  sum_one s := by cases s <;> norm_num [Fintype.sum_bool]

theorem feasible : 0 < report.predictive prior false := by
  rw [FiniteKernel.predictive_mass]
  norm_num [Fintype.sum_bool, prior, report]

noncomputable def score (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (a b : ℝ) : ℝ :=
  expectation ((masked prior report t ht).posterior prior false
    (by rw [masked_predictive]; exact feasible)) (fun s => if s then b else a)

theorem score_formula (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (a b : ℝ) :
    score t ht a b = (1 - t) * ((a + b) / 2) + t * ((4 * a + b) / 5) := by
  unfold score
  rw [affine_score prior report false feasible]
  norm_num [expectation, Fintype.sum_bool, FiniteKernel.posterior, FiniteKernel.predictive_mass,
    prior, report]
  ring

/-- The middle payoff loses at both endpoints but leads strictly between
one third and five ninths. Equality is allowed in the two tie cases. -/
theorem middle_wins (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (score t ht 0 1 ≤ score t ht (2/5) (2/5) ∧
     score t ht (3/5) 0 ≤ score t ht (2/5) (2/5)) ↔
      1/3 ≤ t ∧ t ≤ 5/9 := by
  simp only [score_formula]
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

end Binary

#print axioms Binary.feasible
#print axioms Binary.score_formula
#print axioms Binary.middle_wins
#print axioms masked_predictive
#print axioms masked_posterior
#print axioms affine_score
#print axioms linear_distance
#print axioms ranking_stable
#print axioms scaled_gap
#print axioms unchanged_iff
#print axioms score_upper
#print axioms sharp

end Choice
