import JointRiskMargins

/-!
# Finite action sets and the cost of garbling

Weight each action's regret by the joint law before passing it through a
second channel. Minimizing the routed regret at each output gives exactly
the lost decision value. At zero loss the entire set of reports feeding
each output must admit a common optimal action, including in the presence
of ties.
-/

namespace FEP.FiniteActions

open FEP.DecisionRisk
noncomputable section

variable {X Y Z A : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Nonempty A]

/-- Minimum over the nonempty action set. -/
def best (f : A → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty f

theorem best_le (f : A → ℝ) (a : A) : best f ≤ f a :=
  Finset.inf'_le f (Finset.mem_univ a)

theorem best_attained (f : A → ℝ) : ∃ a, best f = f a := by
  obtain ⟨a, _, h⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  exact ⟨a, h⟩

private theorem best_sub (f : A → ℝ) (c : ℝ) :
    best f - c = best (fun a => f a - c) := by
  obtain ⟨a, ha⟩ := best_attained f
  obtain ⟨b, hb⟩ := best_attained (fun a => f a - c)
  exact le_antisymm (by rw [hb]; exact sub_le_sub (best_le f b) le_rfl)
    (by rw [ha]; exact best_le (fun a => f a - c) a)

private theorem sum_zero_iff (w f : Y → ℝ) (hw : ∀ y, 0 ≤ w y) (hf : ∀ y, 0 ≤ f y) :
    (∑ y, w y * f y) = 0 ↔ ∀ y, 0 < w y → f y = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun y _ => mul_nonneg (hw y) (hf y))]
  constructor
  · intro h y hy
    exact (mul_eq_zero.mp (h y (Finset.mem_univ y))).resolve_left hy.ne'
  · intro h y _
    rcases (hw y).eq_or_lt with hz | hp
    · rw [← hz, zero_mul]
    · rw [h y hp, mul_zero]

variable (loss : X → A → ℝ) (p : FiniteLaw X) (K : FiniteKernel X Y)

def jointRisk (y : Y) (a : A) : ℝ := ∑ x, K.joint p (x, y) * loss x a

def regret (y : Y) (a : A) : ℝ := jointRisk loss p K y a - best (jointRisk loss p K y)

def ruleRisk (rule : FiniteKernel Y A) : ℝ :=
  ∑ y, ∑ a, rule y a * jointRisk loss p K y a

def observedRisk : ℝ := ∑ y, best (jointRisk loss p K y)

def blindRisk : ℝ := best (fun a => ∑ x, p x * loss x a)

def value : ℝ := blindRisk loss p - observedRisk loss p K

omit [Nonempty A] [Fintype A] in
theorem jointRisk_null (y : Y) (h : K.predictive p y = 0) (a : A) :
    jointRisk loss p K y a = 0 := by
  unfold jointRisk
  apply Finset.sum_eq_zero
  intro x hx
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => (K.joint p).nonneg (i, y))).mp h x hx
  rw [hz, zero_mul]

theorem regret_nonneg (y : Y) (a : A) : 0 ≤ regret loss p K y a :=
  sub_nonneg.mpr (best_le _ _)

theorem regret_zero_iff (y : Y) (a : A) :
    regret loss p K y a = 0 ↔ ∀ b, jointRisk loss p K y a ≤ jointRisk loss p K y b := by
  rw [regret, sub_eq_zero]
  constructor
  · intro h b
    rw [h]
    exact best_le _ _
  · intro h
    obtain ⟨b, hb⟩ := best_attained (jointRisk loss p K y)
    exact le_antisymm (by rw [hb]; exact h b) (best_le _ _)

theorem ruleRisk_excess (rule : FiniteKernel Y A) :
    ruleRisk loss p K rule - observedRisk loss p K =
      ∑ y, ∑ a, rule y a * regret loss p K y a := by
  unfold ruleRisk observedRisk regret
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, rule.sum_one, one_mul]

theorem ruleRisk_eq_iff (rule : FiniteKernel Y A) :
    ruleRisk loss p K rule = observedRisk loss p K ↔
      ∀ y a, 0 < rule y a → ∀ b, jointRisk loss p K y a ≤ jointRisk loss p K y b := by
  rw [← sub_eq_zero, ruleRisk_excess, Finset.sum_eq_zero_iff_of_nonneg
    (fun y _ => Finset.sum_nonneg fun a _ => mul_nonneg (rule.nonneg y a)
      (regret_nonneg loss p K y a))]
  simp only [Finset.mem_univ, forall_const]
  apply forall_congr'
  intro y
  rw [sum_zero_iff _ _ (rule.nonneg y) (regret_nonneg loss p K y)]
  simp only [regret_zero_iff]

/-- A deterministic choice of a minimizer at each report attains the optimum
over all randomized rules. -/
theorem observedRisk_minimum :
    IsLeast (Set.range (ruleRisk loss p K)) (observedRisk loss p K) := by
  classical
  constructor
  · choose act h using fun y => best_attained (jointRisk loss p K y)
    refine ⟨FiniteKernel.deterministic act, ?_⟩
    apply Finset.sum_congr rfl
    intro y _
    simp [FiniteKernel.deterministic, h y]
  · rintro _ ⟨rule, rfl⟩
    rw [← sub_nonneg, ruleRisk_excess]
    exact Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun a _ =>
      mul_nonneg (rule.nonneg y a) (regret_nonneg loss p K y a)

omit [Nonempty A] [Fintype A] in
theorem sum_jointRisk (a : A) : ∑ y, jointRisk loss p K y a = ∑ x, p x * loss x a := by
  unfold jointRisk
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_mul, ← K.joint_fstMarginal_mass p x]
  rfl

theorem value_eq :
    value loss p K = best (fun a => ∑ y, regret loss p K y a) := by
  rw [value, blindRisk, best_sub]
  simp only [regret, Finset.sum_sub_distrib, sum_jointRisk, observedRisk]

theorem value_nonneg : 0 ≤ value loss p K := by
  obtain ⟨a, ha⟩ := best_attained (fun a => ∑ y, regret loss p K y a)
  rw [value_eq, ha]
  exact Finset.sum_nonneg fun y _ => regret_nonneg _ _ _ _ _

theorem worth_price_iff (c : ℝ) :
    observedRisk loss p K + c < blindRisk loss p ↔
      ∀ a, c < ∑ y, regret loss p K y a := by
  rw [add_comm, ← lt_sub_iff_add_lt, ← value, value_eq]
  constructor
  · exact fun h a => h.trans_le (best_le _ a)
  · intro h
    obtain ⟨a, ha⟩ := best_attained (fun a => ∑ y, regret loss p K y a)
    rw [ha]
    exact h a

variable (G : FiniteKernel Y Z)

omit [Nonempty A] [Fintype A] in
theorem jointRisk_comp (z : Z) (a : A) :
    jointRisk loss p (G.comp K) z a = ∑ y, G y z * jointRisk loss p K y a := by
  simp only [jointRisk, FiniteKernel.joint, FiniteKernel.comp, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Excess risk at output z from committing to a single action a. -/
def routedRegret (z : Z) (a : A) : ℝ := ∑ y, G y z * regret loss p K y a

theorem routedRegret_nonneg (z : Z) (a : A) : 0 ≤ routedRegret loss p K G z a :=
  Finset.sum_nonneg fun y _ => mul_nonneg (G.nonneg y z) (regret_nonneg _ _ _ _ _)

theorem garbling_loss_eq :
    value loss p K - value loss p (G.comp K) =
      ∑ z, best (routedRegret loss p K G z) := by
  have hs : observedRisk loss p K =
      ∑ z, ∑ y, G y z * best (jointRisk loss p K y) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, G.sum_one, one_mul]
    rfl
  rw [value, value, sub_sub_sub_cancel_left, hs, observedRisk, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rw [best_sub]
  apply congrArg best
  funext a
  simp only [routedRegret, regret, mul_sub, Finset.sum_sub_distrib, jointRisk_comp]

private theorem best_routed_nonneg (z : Z) : 0 ≤ best (routedRegret loss p K G z) := by
  obtain ⟨a, ha⟩ := best_attained (routedRegret loss p K G z)
  rw [ha]
  exact routedRegret_nonneg _ _ _ _ _ _

theorem value_comp_le : value loss p (G.comp K) ≤ value loss p K := by
  rw [← sub_nonneg, garbling_loss_eq]
  exact Finset.sum_nonneg fun z _ => best_routed_nonneg _ _ _ _ z

/-- Joint optimality is required across the entire set of reports feeding
one output. The common action may differ from output to output. -/
theorem garbling_preserves_iff :
    value loss p K = value loss p (G.comp K) ↔
      ∀ z, ∃ a, ∀ y, 0 < G y z → ∀ b, jointRisk loss p K y a ≤ jointRisk loss p K y b := by
  rw [← sub_eq_zero, garbling_loss_eq,
    Finset.sum_eq_zero_iff_of_nonneg (fun z _ => best_routed_nonneg loss p K G z)]
  simp only [Finset.mem_univ, forall_const]
  apply forall_congr'
  intro z
  have hz (a : A) : routedRegret loss p K G z a = 0 ↔
      ∀ y, 0 < G y z → ∀ b, jointRisk loss p K y a ≤ jointRisk loss p K y b := by
    rw [routedRegret, sum_zero_iff _ _ (fun y => G.nonneg y z)
      (fun y => regret_nonneg loss p K y a)]
    simp only [regret_zero_iff]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := best_attained (routedRegret loss p K G z)
    exact ⟨a, (hz a).mp (ha.symm.trans h)⟩
  · rintro ⟨a, ha⟩
    exact le_antisymm ((best_le _ a).trans ((hz a).mpr ha).le)
      (best_routed_nonneg _ _ _ _ z)

theorem value_congr (L : FiniteKernel X Y) (h : ∀ x, p x ≠ 0 → ∀ y, K x y = L x y) :
    value loss p K = value loss p L := by
  have he : jointRisk loss p K = jointRisk loss p L := by
    funext y a
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : p x = 0
    · simp [FiniteKernel.joint, hx]
    · simp [FiniteKernel.joint, h x hx y]
  rw [value, value, observedRisk, observedRisk, he]

/-- The loss in decision value is bounded by the prior average of the
rowwise variation distances, each scaled by that state's loss range. -/
theorem value_sub_le_of_range (L : FiniteKernel X Y) (lo hi : X → ℝ)
    (hlo : ∀ x a, lo x ≤ loss x a) (hhi : ∀ x a, loss x a ≤ hi x) :
    value loss p K - value loss p L ≤
      ∑ x, ((hi x - lo x) / 2) * ∑ y, |p x * (K x y - L x y)| := by
  choose act h using fun y => best_attained (jointRisk loss p K y)
  rw [value, value, sub_sub_sub_cancel_left, observedRisk, observedRisk,
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ y, (jointRisk loss p L y (act y) - jointRisk loss p K y (act y)) :=
      Finset.sum_le_sum fun y _ => sub_le_sub (best_le _ _) (h y).ge
    _ = ∑ x, ∑ y, p x * (K x y - L x y) * ((hi x + lo x) / 2 - loss x (act y)) := by
      simp only [jointRisk, FiniteKernel.joint, ← Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      have hc : ∑ y, p x * (K x y - L x y) * ((hi x + lo x) / 2) = 0 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, K.sum_one, L.sum_one]
        ring
      rw [← zero_add (∑ _y : Y, (_ : ℝ)), ← hc, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro y _
      apply (le_abs_self _).trans
      rw [abs_mul, mul_comm]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      exact abs_le.mpr ⟨by linarith [hhi x (act y)], by linarith [hlo x (act y)]⟩

theorem value_eq_of_recovery (R : FiniteKernel Z Y) (h : RecoversExperiment p K G R) :
    value loss p K = value loss p (G.comp K) := by
  apply le_antisymm _ (value_comp_le _ _ _ _)
  refine (value_congr loss p K (R.comp (G.comp K)) ?_).le.trans (value_comp_le _ _ _ _)
  intro x hx y
  exact congrArg (fun q : FiniteLaw Y => q y)
    (h x (lt_of_le_of_ne (p.nonneg x) hx.symm)).symm

theorem binary_value_eq (table : X → Bool → ℝ) (p : FiniteLaw X) (K : FiniteKernel X Y) :
    value table p K = JointRiskMargins.value table p K := by
  have he := (observedRisk_minimum table p K).unique
    (JointRiskMargins.observedRisk_minimum table p K)
  rw [value, JointRiskMargins.value, he]
  let f := fun a => ∑ x, p x * table x a
  have hb : best f = min (f true) (f false) := by
    refine le_antisymm (le_min (best_le _ _) (best_le _ _)) ?_
    obtain ⟨a, ha⟩ := best_attained f
    rw [ha]
    cases a
    · exact min_le_right _ _
    · exact min_le_left _ _
  rw [blindRisk, JointRiskMargins.blindRisk]
  exact congrArg (· - JointRiskMargins.observedRisk table p K) hb

end
end FEP.FiniteActions
