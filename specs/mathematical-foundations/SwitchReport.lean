import FiniteActions
import SelectiveReport

/-!
# The value of switching actions after a second report

Keep the joint mass of each event. This avoids a conditional distribution
on null reports. Both the policy and the channel may differ across domains.
-/

namespace FEP.SwitchReport

open FEP.DecisionRisk FEP.FiniteActions
open FEP.SelectiveReport (first)
noncomputable section

variable {X Y Z A : Type*} [Fintype X] [Fintype Y] [Fintype Z]

section Fixed

variable (loss : X → A → ℝ) (μ ν : X → Y → ℝ) (a b : Y → A)

def risk := ∑ y, ∑ x, μ x y * loss x (a y)

/-- Signed saving from replacing a by b, including losses on harmful switches. -/
def gain := ∑ x, ∑ y, μ x y * (loss x (a y) - loss x (b y))

theorem gain_eq : gain loss μ a b = risk loss μ a - risk loss μ b := by
  unfold gain risk
  rw [Finset.sum_comm]
  simp only [mul_sub, Finset.sum_sub_distrib]

theorem shift : gain loss ν a b - gain loss μ a b =
    gain loss (fun x y => ν x y - μ x y) a b := by
  simp only [gain, sub_mul, Finset.sum_sub_distrib]

variable [DecidableEq A]

def disagreement := ∑ x, ∑ y, if a y = b y then 0 else |ν x y - μ x y|

theorem localized : gain loss μ a b =
    ∑ x, ∑ y, if a y = b y then 0 else μ x y * (loss x (a y) - loss x (b y)) := by
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  split
  · rename_i h
    rw [h, sub_self, mul_zero]
  · rfl

/-- Only mass changes on events where the rules disagree can change the saving. -/
theorem transfer {M : ℝ} (h : ∀ x y, |loss x (a y) - loss x (b y)| ≤ M) :
    |gain loss ν a b - gain loss μ a b| ≤ disagreement μ ν a b * M := by
  rw [shift, localized, disagreement, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro x _
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro y _
  split
  · simp
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h x y) (abs_nonneg _)

end Fixed

variable [Fintype A] [Nonempty A]
  (loss : X → A → ℝ) (p : FiniteLaw X) (K : FiniteKernel X Y)

def mass (p : FiniteLaw X) (K : FiniteKernel X Y) (x : X) (y : Y) := K.joint p (x, y)

def Bayes (a : Y → A) := ∀ y, jointRisk loss p K y (a y) = best (jointRisk loss p K y)

theorem exists_bayes : ∃ a, Bayes loss p K a := by
  choose a ha using fun y => best_attained (jointRisk loss p K y)
  exact ⟨a, fun y => (ha y).symm⟩

theorem risk_lower (a : Y → A) : observedRisk loss p K ≤ risk loss (mass p K) a :=
  Finset.sum_le_sum fun y _ => best_le (jointRisk loss p K y) (a y)

theorem bayes_risk {a : Y → A} (ha : Bayes loss p K a) :
    risk loss (mass p K) a = observedRisk loss p K :=
  Finset.sum_congr rfl fun y _ => ha y

/-- A rule optimal for the refined reports gains precisely the baseline's total regret. -/
theorem bayes_gain (a : Y → A) {b : Y → A} (hb : Bayes loss p K b) :
    gain loss (mass p K) a b = ∑ y, regret loss p K y (a y) := by
  rw [gain_eq, bayes_risk loss p K hb]
  simp only [regret, Finset.sum_sub_distrib]
  rfl

theorem gain_positive_iff (a : Y → A) {b : Y → A} (hb : Bayes loss p K b) :
    0 < gain loss (mass p K) a b ↔
      ∃ y, jointRisk loss p K y (b y) < jointRisk loss p K y (a y) := by
  rw [bayes_gain loss p K a hb]
  have hn y (_ : y ∈ Finset.univ) := regret_nonneg loss p K y (a y)
  rw [lt_iff_le_and_ne, and_iff_right (Finset.sum_nonneg hn), ne_eq, eq_comm,
    Finset.sum_eq_zero_iff_of_nonneg hn]
  simp only [regret, Finset.mem_univ, forall_const, sub_eq_zero, not_forall]
  apply exists_congr
  intro y
  rw [hb y, lt_iff_le_and_ne, and_iff_right (best_le _ _), ne_comm]

/-- Reusing a source optimizer in a new domain costs at most one localized shift.
The target optimizer is required only for the certificate. -/
theorem reuse [DecidableEq A] (p' : FiniteLaw X) (K' : FiniteKernel X Y)
    {a b : Y → A} (ha : Bayes loss p K a) (hb : Bayes loss p' K' b)
    {M : ℝ} (h : ∀ x y, |loss x (a y) - loss x (b y)| ≤ M) :
    risk loss (mass p' K') a - observedRisk loss p' K' ≤
      disagreement (mass p K) (mass p' K') a b * M := by
  have ht := (abs_le.mp (transfer loss (mass p K) (mass p' K') a b h)).2
  rw [gain_eq, gain_eq, bayes_risk loss p K ha, bayes_risk loss p' K' hb] at ht
  linarith [risk_lower loss p K b]

section Joint

variable (L L' : FiniteKernel X (Y × Z)) (p' : FiniteLaw X)

def liftRule (a : Y → A) (yz : Y × Z) := a yz.1

def increment := observedRisk loss p (first L) - observedRisk loss p L

omit [Fintype A] [Nonempty A] in
theorem lift_risk (a : Y → A) :
    risk loss (mass p L) (liftRule a) = risk loss (mass p (first L)) a := by
  simp only [risk, mass, liftRule, first, FiniteKernel.joint, Fintype.sum_prod_type,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem refinement {a : Y → A} {b : Y × Z → A}
    (ha : Bayes loss p (first L) a) (hb : Bayes loss p L b) :
    increment loss p L = gain loss (mass p L) (liftRule a) b := by
  rw [increment, gain_eq, lift_risk, bayes_risk loss p (first L) ha, bayes_risk loss p L hb]

theorem increment_nonneg : 0 ≤ increment loss p L := by
  obtain ⟨a, ha⟩ := exists_bayes loss p (first L)
  obtain ⟨b, hb⟩ := exists_bayes loss p L
  rw [refinement loss p L ha hb, bayes_gain loss p L _ hb]
  exact Finset.sum_nonneg fun _ _ => regret_nonneg _ _ _ _ _

/-- Cross the original coarse policy with the new fine policy for an upper bound.
The opposite pairing gives the lower bound. Both policies may be reoptimized. -/
theorem sandwich {a a' : Y → A} {b b' : Y × Z → A}
    (ha : Bayes loss p (first L) a) (hb : Bayes loss p L b)
    (ha' : Bayes loss p' (first L') a') (hb' : Bayes loss p' L' b') :
    gain loss (mass p' L') (liftRule a') b - gain loss (mass p L) (liftRule a') b ≤
      increment loss p' L' - increment loss p L ∧
    increment loss p' L' - increment loss p L ≤
      gain loss (mass p' L') (liftRule a) b' - gain loss (mass p L) (liftRule a) b' := by
  simp only [increment, gain_eq, lift_risk, bayes_risk loss p (first L) ha,
    bayes_risk loss p L hb, bayes_risk loss p' (first L') ha', bayes_risk loss p' L' hb']
  constructor
  · linarith [risk_lower loss p' L' b, risk_lower loss p (first L) a']
  · linarith [risk_lower loss p L b', risk_lower loss p' (first L') a]

theorem value_transfer [DecidableEq A] {a a' : Y → A} {b b' : Y × Z → A}
    (ha : Bayes loss p (first L) a) (hb : Bayes loss p L b)
    (ha' : Bayes loss p' (first L') a') (hb' : Bayes loss p' L' b')
    {M : ℝ} (h : ∀ x u v, |loss x u - loss x v| ≤ M) :
    -(disagreement (mass p L) (mass p' L') (liftRule a') b * M) ≤
      increment loss p' L' - increment loss p L ∧
    increment loss p' L' - increment loss p L ≤
      disagreement (mass p L) (mass p' L') (liftRule a) b' * M := by
  obtain ⟨hl, hu⟩ := sandwich loss p L L' p' ha hb ha' hb'
  have ht (c : Y → A) (d : Y × Z → A) := abs_le.mp
    (transfer loss (mass p L) (mass p' L') (liftRule c) d (fun x _ => h x _ _))
  exact ⟨(ht a' b).1.trans hl, hu.trans (ht a b').2⟩

end Joint

end
end FEP.SwitchReport
