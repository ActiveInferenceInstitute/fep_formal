import FiniteActions

/-!
# Finite decision tests for a specified garbling

At a coarse output z, price the indicator of state x at its conditional
mean given z. This makes the two actions tie there. The value lost at z is
exactly one half of the weighted absolute deviation of the fine posterior.
-/

namespace FEP.DecisionSufficiency
open FEP.DecisionRisk FEP.JointRiskMargins FEP.FiniteInformation
noncomputable section

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- Action true pays the indicator, action false pays the fixed price. -/
def ticket (x : X) (t : ℝ) (s : X) (act : Bool) : ℝ := by
  classical
  exact if act then (if s = x then 1 else 0) else t

variable (p : FiniteLaw X) (K : FiniteKernel X Y) (G : FiniteKernel Y Z)

def price (x : X) (z : Z) : ℝ :=
  bayesReverse p (G.comp K) (fun _ => p) z x

theorem price_mem (x : X) (z : Z) : price p K G x z ∈ Set.Icc (0 : ℝ) 1 :=
  ((bayesReverse p (G.comp K) (fun _ => p)).row z).mass_mem_Icc x

theorem ticket_gap (x : X) (t : ℝ) (y : Y) :
    gap (ticket x t) p K y = p x * K x y - K.predictive p y * t := by
  classical
  rw [gap_eq, FiniteKernel.predictive_mass]
  simp [ticket, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]

def residual (x : X) (z : Z) (y : Y) : ℝ :=
  G y z * gap (ticket x (price p K G x z)) p K y

theorem residual_eq (x : X) (z : Z) (y : Y) (f : Y → FiniteLaw X) :
    residual p K G x z y = G y z * (K.predictive p y *
      (bayesReverse p K f y x - price p K G x z)) := by
  rw [residual, ticket_gap, mul_sub (K.predictive p y), bayesReverse_joint]

theorem residual_centered (x : X) (z : Z) :
    ∑ y, residual p K G x z y = 0 := by
  let l := ticket x (price p K G x z)
  have h : gap l p (G.comp K) z = 0 := by
    unfold l
    rw [ticket_gap, price, bayesReverse_joint, sub_self]
  rw [gap, jointRisk_comp, jointRisk_comp, ← Finset.sum_sub_distrib] at h
  simpa only [residual, gap, mul_sub, l] using h

private theorem centered_abs (d : Y → ℝ) (hd : ∑ y, d y = 0) :
    ∑ y, |d y| = 2 * opposed d := by
  have parts (r : ℝ) :
      max 0 r - max 0 (-r) = r ∧ |r| = max 0 r + max 0 (-r) := by
    rcases le_total 0 r with h | h
    · simp [max_eq_right h, max_eq_left (neg_nonpos.mpr h), abs_of_nonneg h]
    · simp [max_eq_left h, max_eq_right (neg_nonneg.mpr h), abs_of_nonpos h]
  have he : ∑ y, max 0 (d y) = ∑ y, max 0 (-d y) := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    simp_rw [fun y => (parts (d y)).1]
    exact hd
  simp_rw [fun y => (parts (d y)).2]
  rw [Finset.sum_add_distrib, opposed, he, min_self, two_mul]

/-- Contribution at the output that supplied the price. -/
def localLoss (x : X) (z : Z) : ℝ := opposed (residual p K G x z)

/-- The whole loss of a fixed ticket includes contributions at other outputs. -/
def testLoss (x : X) (z : Z) : ℝ :=
  value (ticket x (price p K G x z)) p K -
    value (ticket x (price p K G x z)) p (G.comp K)

theorem localLoss_le (x : X) (z : Z) :
    localLoss p K G x z ≤ testLoss p K G x z := by
  rw [testLoss, garbling_loss_eq]
  exact Finset.single_le_sum
    (f := fun w => opposed (fun y => G y w * gap (ticket x (price p K G x z)) p K y))
    (fun _ _ => opposed_nonneg _) (Finset.mem_univ z)

theorem deviation_eq (x : X) (z : Z) :
    ∑ y, |residual p K G x z y| = 2 * localLoss p K G x z :=
  centered_abs _ (residual_centered p K G x z)

/-- The decoder uses only the prior predictive report law and the garbling. -/
def decoded : FiniteKernel X Y :=
  (bayesReverse (K.predictive p) G (fun _ => K.predictive p)).comp (G.comp K)

theorem reconstruction_error (x : X) (y : Y) :
    p x * (K x y - decoded p K G x y) = ∑ z, residual p K G x z y := by
  let R := bayesReverse (K.predictive p) G (fun _ => K.predictive p)
  have step (z : Z) : residual p K G x z y =
      G y z * (p x * K x y) - p x * ((G.comp K) x z * R z y) := by
    have h : (G.comp K).predictive p z * R z y = K.predictive p y * G y z := by
      rw [FiniteKernel.predictive_comp]
      exact bayesReverse_joint _ _ _ _ _
    rw [residual, ticket_gap, mul_sub]
    congr 1
    calc
      _ = ((G.comp K).predictive p z * R z y) * price p K G x z := by rw [h]; ring
      _ = _ := by
        rw [mul_right_comm, price, bayesReverse_joint]
        ring
  simp_rw [step]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, G.sum_one, one_mul, ← Finset.mul_sum,
    mul_sub]
  rfl

/-- A finite, decision-based upper bound for statewise reconstruction error. -/
theorem row_bound (x : X) :
    (∑ y, |p x * (K x y - decoded p K G x y)|) ≤
      2 * ∑ z, localLoss p K G x z := by
  simp_rw [reconstruction_error]
  calc
    _ ≤ ∑ y, ∑ z, |residual p K G x z y| :=
      Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ = _ := by rw [Finset.sum_comm, Finset.mul_sum]; simp_rw [deviation_eq]

theorem recovery_of_tests (h : ∀ x z, testLoss p K G x z = 0) :
    RecoversExperiment p K G (bayesReverse (K.predictive p) G (fun _ => K.predictive p)) := by
  intro x hx
  apply FiniteLaw.ext_mass
  funext y
  have hz : ∀ z, localLoss p K G x z = 0 := fun z =>
    le_antisymm ((localLoss_le p K G x z).trans (h x z).le) (opposed_nonneg _)
  have hb := row_bound p K G x
  simp only [hz, Finset.sum_const_zero, mul_zero] at hb
  have he := (Finset.single_le_sum
    (f := fun j => |p x * (K x j - decoded p K G x j)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ y)).trans hb
  exact (sub_eq_zero.mp ((mul_eq_zero.mp (abs_nonpos_iff.mp he)).resolve_left hx.ne')).symm

/-- Each test is a bounded two-action decision. Recovery preserves all of them. -/
theorem tests_iff_recovery :
    (∀ x z, testLoss p K G x z = 0) ↔ ∃ R, RecoversExperiment p K G R := by
  constructor
  · exact fun h => ⟨_, recovery_of_tests p K G h⟩
  · rintro ⟨R, hR⟩ x z
    rw [testLoss, ← FiniteActions.binary_value_eq, ← FiniteActions.binary_value_eq,
      FiniteActions.value_eq_of_recovery _ p K G R hR, sub_self]

theorem tests_iff_information :
    (∀ x z, testLoss p K G x z = 0) ↔
      mutualInformation (K.joint p) = mutualInformation ((G.comp K).joint p) := by
  rw [tests_iff_recovery, mutualInformation_eq_iff_recovery]

theorem tests_iff_decisions :
    (∀ x z, testLoss p K G x z = 0) ↔
      ∀ (A : Type) [Fintype A] [Nonempty A] (loss : X → A → ℝ),
        FiniteActions.value loss p K = FiniteActions.value loss p (G.comp K) := by
  constructor
  · intro h A _ _ loss
    exact FiniteActions.value_eq_of_recovery loss p K G _ (recovery_of_tests p K G h)
  · intro h x z
    rw [testLoss, ← FiniteActions.binary_value_eq, ← FiniteActions.binary_value_eq, h, sub_self]

theorem strict_loss_iff :
    mutualInformation ((G.comp K).joint p) < mutualInformation (K.joint p) ↔
      ∃ x z, 0 < testLoss p K G x z := by
  have hn (x : X) (z : Z) : 0 ≤ testLoss p K G x z :=
    sub_nonneg.mpr (value_comp_le _ _ _ _)
  have hmi := sub_nonneg.mp ((conditionalKL_nonneg _ _ _).trans
    (garbling_recovery_le_information_loss p K G (fun _ => K.predictive p)))
  rw [lt_iff_le_and_ne, and_iff_right hmi,
    ne_comm, Ne, ← tests_iff_information]
  simp only [not_forall]
  exact exists_congr fun x => exists_congr fun z => (hn x z).lt_iff_ne'.symm

variable {A : Type*} [Fintype A] [Nonempty A]

/-- Every finite decision loss is bounded by the local deviations, scaled by
the loss range in each state. Row offsets therefore have no effect. -/
theorem value_bound (loss : X → A → ℝ) (lo hi : X → ℝ)
    (hlo : ∀ x a, lo x ≤ loss x a) (hhi : ∀ x a, loss x a ≤ hi x) :
    FiniteActions.value loss p K - FiniteActions.value loss p (G.comp K) ≤
      ∑ x, (hi x - lo x) * ∑ z, localLoss p K G x z := by
  let R := bayesReverse (K.predictive p) G (fun _ => K.predictive p)
  have h := FiniteActions.value_comp_le loss p (G.comp K) R
  refine (sub_le_sub_left h _).trans
    ((FiniteActions.value_sub_le_of_range loss p K (decoded p K G) lo hi hlo hhi).trans ?_)
  apply Finset.sum_le_sum
  intro x _
  obtain ⟨a⟩ := ‹Nonempty A›
  have hd := sub_nonneg.mpr ((hlo x a).trans (hhi x a))
  refine (mul_le_mul_of_nonneg_left (row_bound p K G x) (div_nonneg hd (by norm_num))).trans ?_
  · exact le_of_eq (by ring)

/-- An upper bound using just the observed changes in the ticket values. -/
theorem test_bound (loss : X → A → ℝ) (lo hi : X → ℝ)
    (hlo : ∀ x a, lo x ≤ loss x a) (hhi : ∀ x a, loss x a ≤ hi x) :
    FiniteActions.value loss p K - FiniteActions.value loss p (G.comp K) ≤
      ∑ x, (hi x - lo x) * ∑ z, testLoss p K G x z := by
  refine (value_bound p K G loss lo hi hlo hhi).trans (Finset.sum_le_sum fun x _ => ?_)
  obtain ⟨a⟩ := ‹Nonempty A›
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => localLoss_le p K G x z)
    (sub_nonneg.mpr ((hlo x a).trans (hhi x a)))

end
end FEP.DecisionSufficiency
