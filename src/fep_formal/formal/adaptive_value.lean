module
public import FepSketches.intervention
public import FepSketches.packet_fusion
public import FepSketches.efe_policy_selection

@[expose] public section

/-!
# What does the ability to condition action on evidence buy?

Compare agents on the same finite world, cost and sensor. First minimize
raw expected loss, then charge for departing from a reference policy.
The self-information of a signal and its decision value need not agree.
-/
namespace FEP.AdaptiveValue

open FEP.ControlledMarkov FEP.VariationalDuality FEP.FiniteInformation
  FEP.EFEPolicy FEP.PacketFusion FEP.Intervention Finset

noncomputable section

variable {X Y Z A : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- Joint-weighted cost avoids conditioning on zero-probability reports. -/
def row (p : FiniteLaw X) (K : FiniteKernel X Y) (c : X → A → ℝ)
    (y : Y) (a : A) : ℝ := ∑ x, p x * K x y * c x a

def cost (p : FiniteLaw X) (c : X → A → ℝ) (a : A) : ℝ := ∑ x, p x * c x a

theorem row_posterior (p : FiniteLaw X) (K : FiniteKernel X Y) (c : X → A → ℝ)
    (y : Y) (h : 0 < K.predictive p y) (a : A) :
    row p K c y a = K.predictive p y * cost (K.posterior p y h) c a := by
  rw [row, cost, mul_sum]
  apply sum_congr rfl
  intro x _
  rw [← mul_assoc, mul_comm (K.predictive p y), FiniteKernel.posterior_mul_predictive]

theorem packet_row (p : FiniteLaw X) (K : FiniteKernel X Y) (c : X → A → ℝ)
    (y : Y) (t : ℝ) (es : List (Packet X)) (he : ∀ x, weight t es x = K x y)
    (h : 0 < evidence p t es) (hy : 0 < K.predictive p y) (a : A) :
    row p K c y a = K.predictive p y * cost (fuse p t es h) c a := by
  rw [posterior_of_channel p K y t es he h hy, row_posterior p K c y hy]

theorem cost_error (p q : FiniteLaw X) (c : X → A → ℝ) (B : ℝ)
    (hc : ∀ x a, |c x a| ≤ B) (a : A) :
    |cost p c a - cost q c a| ≤ (∑ x, |p x - q x|) * B := by
  unfold cost
  rw [← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro x _
  rw [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hc x a) (abs_nonneg _)

variable [Fintype A]

section Choice
variable [Nonempty A]

def best (f : A → ℝ) : ℝ := f (finiteArgmin f)

def risk (p : FiniteLaw X) (K : FiniteKernel X Y) (c : X → A → ℝ) : ℝ :=
  ∑ y, best (row p K c y)

def gain (p : FiniteLaw X) (K : FiniteKernel X Y) (c : X → A → ℝ) : ℝ :=
  best (cost p c) - risk p K c

theorem feedback_le_fixed (p : FiniteLaw X) (K : FiniteKernel X Y) (c : X → A → ℝ)
    (a : A) : risk p K c ≤ cost p c a := by
  refine (sum_le_sum (s := univ) (fun y _ => finiteArgmin_le (row p K c y) a)).trans ?_
  unfold row cost
  rw [sum_comm]
  simp only [← sum_mul, ← mul_sum, K.sum_one, mul_one, le_refl]

theorem gain_nonneg (p : FiniteLaw X) (K : FiniteKernel X Y) (c : X → A → ℝ) :
    0 ≤ gain p K c := sub_nonneg.mpr (feedback_le_fixed p K c _)

/-- Any stochastic postprocessing, including erasure or coarsening, can
only raise the optimal risk. No strict-support hypotheses are needed. -/
theorem garbling (p : FiniteLaw X) (K : FiniteKernel X Y) (G : FiniteKernel Y Z)
    (c : X → A → ℝ) : risk p K c ≤ risk p (G.comp K) c := by
  have he (z : Z) (a : A) :
      row p (G.comp K) c z a = ∑ y, G y z * row p K c y a := by
    simp only [row, FiniteKernel.comp, mul_sum, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro x _
    ring
  calc
    risk p K c = ∑ z, ∑ y, G y z * best (row p K c y) := by
      rw [sum_comm]
      simp only [← sum_mul, G.sum_one, one_mul, risk]
    _ ≤ risk p (G.comp K) c := by
      apply sum_le_sum
      intro z _
      unfold best
      rw [he]
      exact sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (finiteArgmin_le _ _) (G.nonneg y z)

theorem best_affine (f : A → ℝ) (b w : ℝ) (hw : 0 ≤ w) :
    best (fun a => b+w*f a) = b+w*best f := by
  apply le_antisymm
  · exact finiteArgmin_le (fun a => b+w*f a) (finiteArgmin f)
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (finiteArgmin_le f _) hw)

/-- If a failed intervention has action-independent cost, the economic
value of the sensor is exactly proportional to the execution probability.
Direct exposure costs break this hypothesis. -/
theorem gain_scales (p : FiniteLaw X) (K : FiniteKernel X Y)
    (base : X → ℝ) (c : X → A → ℝ) (w : ℝ) (hw : 0 ≤ w) :
    gain p K (fun x a => mix (base x) (c x a) w) = w * gain p K c := by
  let b := fun x => (1-w)*base x
  have hc : cost p (fun x a => mix (base x) (c x a) w) =
      fun a => (∑ x, p x * b x) + w * cost p c a := by
    funext a
    simp only [cost, mix, b, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    ring
  have hr (y : Y) : row p K (fun x a => mix (base x) (c x a) w) y =
      fun a => (∑ x, p x * K x y * b x) + w * row p K c y a := by
    funext a
    simp only [row, mix, b, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    ring
  have hb : (∑ y, ∑ x, p x * K x y * b x) = ∑ x, p x * b x := by
    rw [sum_comm]
    simp only [← sum_mul, ← mul_sum, K.sum_one, mul_one]
  unfold gain risk
  rw [hc, best_affine _ _ _ hw]
  simp_rw [hr, best_affine _ _ _ hw]
  rw [sum_add_distrib, hb, ← mul_sum]
  ring

/-- A pointwise likelihood approximation may change the action. Its
decision regret is nevertheless controlled by the likelihood discrepancy. -/
theorem sensor_regret (p : FiniteLaw X) (t : ℝ) (u v : List (Packet X))
    (hu : 0 < evidence p t u) (hv : 0 < evidence p t v) (c : X → A → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hc : ∀ x a, |c x a| ≤ B) :
    cost (fuse p t u hu) c (finiteArgmin (cost (fuse p t v hv) c)) -
      best (cost (fuse p t u hu) c) ≤ 4 * B * discrepancy p t u v / evidence p t u := by
  let q := fuse p t u hu
  let r := fuse p t v hv
  have h (a : A) := abs_le.mp ((cost_error q r c B hc a).trans
    (mul_le_mul_of_nonneg_right (fusion_error p t u v hu hv) hB))
  have hm := finiteArgmin_le (cost r c) (finiteArgmin (cost q c))
  change cost q c _ - cost q c _ ≤ _
  rw [show 4 * B * discrepancy p t u v / evidence p t u =
    2 * (2 * discrepancy p t u v / evidence p t u * B) by ring]
  linarith [(h (finiteArgmin (cost r c))).2, (h (finiteArgmin (cost q c))).1]

end Choice

/-! ## Resource-aware choice

Here μ is the report distribution. For a sensor K and world law p take
μ = K.predictive p and C y a the posterior cost given y. The results also
apply to other conditional costs, including bounded-horizon plans.
-/

def blind (r : FiniteLaw A) : FiniteKernel Y A where
  mass _ a := r a
  nonneg _ := r.nonneg
  sum_one _ := r.sum_one

def response (r : FiniteLaw A) (γ : ℝ) (C : Y → A → ℝ) : FiniteKernel Y A where
  mass y := (controlPosterior r γ (C y)).mass
  nonneg y := (controlPosterior r γ (C y)).nonneg
  sum_one y := (controlPosterior r γ (C y)).sum_one

def performanceCost (μ : FiniteLaw Y) (Q : FiniteKernel Y A) (C : Y → A → ℝ) : ℝ :=
  ∑ y, μ y * expectation (Q.row y) (C y)

/-- Disintegrating the raw objective under the sensor gives the same
realized policy cost. -/
theorem conditional_cost (p : FiniteLaw X) (K : FiniteKernel X Y)
    (c : X → A → ℝ) (Q : FiniteKernel Y A) (h : ∀ y, 0 < K.predictive p y) :
    performanceCost (K.predictive p) Q (fun y => cost (K.posterior p y (h y)) c) =
      ∑ y, ∑ a, Q y a * row p K c y a := by
  unfold performanceCost expectation
  apply sum_congr rfl
  intro y _
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  rw [row_posterior p K c y (h y), mul_left_comm]
  rfl

/-- Expected policy KL splits into information about the report encoded in
the action and the price of changing the marginal action frequency. -/
theorem effort_split (μ : FiniteLaw Y) (r : FiniteLaw A) (Q : FiniteKernel Y A)
    (hm : ∀ y, 0 < μ y) (hr : ∀ a, 0 < r a) (hq : ∀ a, 0 < Q.predictive μ a) :
    conditionalKL μ Q (blind r) = mutualInformation (Q.joint μ) +
      finiteKL (Q.predictive μ) r := by
  have hcross : conditionalCrossEntropy μ Q (blind r) =
      crossEntropy (Q.predictive μ) r := by
    unfold conditionalCrossEntropy crossEntropy
    simp only [FiniteKernel.predictive_mass, FiniteKernel.row, blind, mul_sum,
      ← sum_neg_distrib, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro y _
    ring
  rw [conditionalKL_eq_crossEntropy_sub_entropy μ Q (blind r) (fun _ => hr),
    hcross, mutualInformation_eq_predictive_entropy_sub_conditional μ Q hm hq,
    finiteKL_eq_crossEntropy_sub_entropy _ _ hr]
  ring

/-- Exact excess cost of an arbitrary adaptive controller over the optimal
regularized response. Conditional KL is charged per report. -/
theorem response_gap (μ : FiniteLaw Y) (r : FiniteLaw A) (γ : ℝ)
    (C : Y → A → ℝ) (Q : FiniteKernel Y A) (hγ : 0 < γ)
    (hs : ∀ y a, Q y a ≠ 0 → 0 < r a) :
    performanceCost μ Q C + γ⁻¹ * conditionalKL μ Q (blind r) -
      (performanceCost μ (response r γ C) C +
        γ⁻¹ * conditionalKL μ (response r γ C) (blind r)) =
      γ⁻¹ * conditionalKL μ Q (response r γ C) := by
  unfold performanceCost conditionalKL
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  have hg := efeControlObjective_sub_eq_kl_of_relativeSupport r γ hγ.ne' (C y)
    (Q.row y) (hs y)
  unfold efeControlObjective at hg
  have hb : (blind r : FiniteKernel Y A).row y = r := rfl
  have ht : (response r γ C).row y = controlPosterior r γ (C y) := rfl
  rw [hb, ht]
  linear_combination μ y * hg

def netGain (μ : FiniteLaw Y) (r : FiniteLaw A) (γ : ℝ)
    (C : Y → A → ℝ) (Q : FiniteKernel Y A) : ℝ :=
  performanceCost μ (blind r) C - performanceCost μ Q C -
    γ⁻¹ * (mutualInformation (Q.joint μ) + finiteKL (Q.predictive μ) r)

/-- Value of adapting relative to a specified reference policy. Subtract
both information costs from gross savings. The exact shortfall to the
attainable bound is the conditional KL to the Gibbs response. -/
theorem adaptation_identity (μ : FiniteLaw Y) (r : FiniteLaw A) (γ : ℝ)
    (C : Y → A → ℝ) (Q : FiniteKernel Y A) (hγ : 0 < γ)
    (hm : ∀ y, 0 < μ y) (hr : ∀ a, 0 < r a) (hq : ∀ a, 0 < Q.predictive μ a) :
    netGain μ r γ C Q + γ⁻¹ * conditionalKL μ Q (response r γ C) =
      γ⁻¹ * conditionalKL μ (blind r) (response r γ C) := by
  have h0 := response_gap μ r γ C (blind r) hγ (fun _ a _ => hr a)
  have h1 := response_gap μ r γ C Q hγ (fun _ a _ => hr a)
  have hz := (conditionalKL_eq_zero_iff μ (blind r) (blind r) hm).mpr rfl
  rw [hz, mul_zero] at h0
  rw [netGain, ← effort_split μ r Q hm hr hq]
  linarith

theorem adaptation_bound (μ : FiniteLaw Y) (r : FiniteLaw A) (γ : ℝ)
    (C : Y → A → ℝ) (Q : FiniteKernel Y A) (hγ : 0 < γ)
    (hm : ∀ y, 0 < μ y) (hr : ∀ a, 0 < r a) (hq : ∀ a, 0 < Q.predictive μ a) :
    netGain μ r γ C Q ≤ γ⁻¹ * conditionalKL μ (blind r) (response r γ C) ∧
    (netGain μ r γ C Q = γ⁻¹ * conditionalKL μ (blind r) (response r γ C) ↔
      Q = response r γ C) := by
  rw [← adaptation_identity μ r γ C Q hγ hm hr hq]
  exact ⟨le_add_of_nonneg_right (mul_nonneg (inv_pos.mpr hγ).le
    (conditionalKL_nonneg _ _ _)), by
      rw [eq_comm, add_eq_left, mul_eq_zero, or_iff_right (inv_ne_zero hγ.ne'),
        conditionalKL_eq_zero_iff _ _ _ hm]⟩

theorem response_attains (μ : FiniteLaw Y) (r : FiniteLaw A) (γ : ℝ)
    (C : Y → A → ℝ) (hγ : 0 < γ) (hm : ∀ y, 0 < μ y) (hr : ∀ a, 0 < r a) :
    netGain μ r γ C (response r γ C) =
      γ⁻¹ * conditionalKL μ (blind r) (response r γ C) := by
  have hp (a : A) : 0 < (response r γ C).predictive μ a := by
    have hn : Nonempty Y := by
      by_contra he
      have : IsEmpty Y := not_nonempty_iff.mp he
      have h := μ.sum_one
      simp at h
    rw [FiniteKernel.predictive_mass]
    apply sum_pos
    · intro y _
      apply mul_pos (hm y)
      exact (boltzmannPosterior_pos_iff r (fun b => γ * C y b) a).mpr (hr a)
    · exact univ_nonempty
  exact (adaptation_bound μ r γ C _ hγ hm hr hp).2.mpr rfl

/-- The agent first observes through K, then selects an action, then pays
a terminal-state cost. Passive evolution has no dependence on the command. -/
def terminalCost (d : ControlledKernel X A) (loss : X → ℝ) (x : X) (a : A) : ℝ :=
  ∑ z, d a x z * loss z

theorem sensing_times_control [Nonempty A] (p : FiniteLaw X) (K : FiniteKernel X Y)
    (b : FiniteKernel X X) (d : ControlledKernel X A) (loss : X → ℝ)
    (w : ℝ) (hl : 0 ≤ w) (hh : w ≤ 1) :
    gain p K (terminalCost (authority b d w hl hh) loss) =
      w * gain p K (terminalCost d loss) := by
  let passive := fun x => ∑ z, b x z * loss z
  have he : terminalCost (authority b d w hl hh) loss =
      fun x a => mix (passive x) (terminalCost d loss x a) w := by
    funext x a
    simp only [terminalCost, authority, mix, passive, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro z _
    ring
  rw [he, gain_scales p K passive _ w hl]

/-- The soft policy's log odds are affine in a single gate probability,
even though its normalized probabilities are not generally affine. -/
theorem log_odds_deriv (r : FiniteLaw A) (γ : ℝ) (u v : A → ℝ) (a b : A)
    (ha : 0 < r a) (hb : 0 < r b) (w : ℝ) :
    HasDerivAt (fun t =>
      Real.log (controlPosterior r γ (fun i => mix (u i) (v i) t) a) -
      Real.log (controlPosterior r γ (fun i => mix (u i) (v i) t) b))
      (γ*((v b-u b)-(v a-u a))) w := by
  have he : (fun t =>
      Real.log (controlPosterior r γ (fun i => mix (u i) (v i) t) a) -
      Real.log (controlPosterior r γ (fun i => mix (u i) (v i) t) b)) =
      fun t => (Real.log (r a) - Real.log (r b)) +
        γ*(mix (u b) (v b) t - mix (u a) (v a) t) := by
    funext t
    unfold controlPosterior
    rw [log_boltzmannPosterior _ _ a ha, log_boltzmannPosterior _ _ b hb]
    ring
  rw [he]
  exact (((mix_deriv (u b) (v b) w).sub (mix_deriv (u a) (v a) w)).const_mul γ).const_add _

/-! ## When physical authority changes the price of using information -/

/-- Conditional cost after a gate with action-independent failure cost. -/
def gated (base : Y → ℝ) (C : Y → A → ℝ) (w : ℝ) (y : Y) (a : A) : ℝ :=
  mix (base y) (C y a) w

theorem gated_performance (μ : FiniteLaw Y) (Q : FiniteKernel Y A) (base : Y → ℝ)
    (C : Y → A → ℝ) (w : ℝ) :
    performanceCost μ Q (gated base C w) =
      mix (expectation μ base) (performanceCost μ Q C) w := by
  unfold performanceCost expectation mix
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  have h : ∑ a, Q.row y a * gated base C w y a =
      (1-w)*base y + w * ∑ a, Q.row y a * C y a := by
    calc
      _ = ∑ a, (Q.row y a * ((1-w)*base y) + w * (Q.row y a * C y a)) := by
        apply sum_congr rfl
        intro a _
        unfold gated mix
        ring
      _ = _ := by rw [sum_add_distrib, ← sum_mul, (Q.row y).sum_one, one_mul, ← mul_sum]
  rw [h]
  ring

/-- A failed attempt carries no action-specific cost. For this model
authority rescales precision *exactly*, even with forbidden actions. -/
theorem effective_precision (r : FiniteLaw A) (γ w : ℝ)
    (base : Y → ℝ) (C : Y → A → ℝ) :
    response r γ (gated base C w) = response r (γ*w) C := by
  apply FiniteKernel.ext_mass
  funext y a
  let u := fun i => γ * gated base C w y i
  let v := fun i => γ*w * C y i
  let k := Real.exp (-(γ*(1-w)*base y))
  have hw (i : A) : boltzmannWeight r u i = k * boltzmannWeight r v i := by
    have he : -u i = -(γ*(1-w)*base y) + -v i := by
      unfold u v gated mix
      ring
    rw [boltzmannWeight, he, Real.exp_add, boltzmannWeight]
    unfold k
    ring
  have hz : boltzmannPartition r u = k * boltzmannPartition r v := by
    simp only [boltzmannPartition, hw, mul_sum]
  change boltzmannWeight r u a / boltzmannPartition r u =
    boltzmannWeight r v a / boltzmannPartition r v
  rw [hw, hz]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

/-- Algebraic budget for the finite real objective. Its KL cost interpretation
requires supported policies as in effort_split. A report-dependent policy that pays
for its own change in information use can spend at most precision times
authority times its full-execution improvement over the reference. -/
theorem information_budget (μ : FiniteLaw Y) (r : FiniteLaw A) (γ w : ℝ)
    (base : Y → ℝ) (C : Y → A → ℝ) (Q : FiniteKernel Y A) (hγ : 0 < γ) :
    0 ≤ netGain μ r γ (gated base C w) Q ↔
      mutualInformation (Q.joint μ) + finiteKL (Q.predictive μ) r ≤
      γ*w*(performanceCost μ (blind r) C - performanceCost μ Q C) := by
  rw [netGain, gated_performance, gated_performance, sub_nonneg, inv_mul_le_iff₀ hγ]
  unfold mix
  ring_nf

/-- At zero external authority, costly deviations from the reference
cannot break even in a purely external task. This says nothing about
a position with separate internal payoff. -/
theorem passive_break_even (μ : FiniteLaw Y) (r : FiniteLaw A) (γ : ℝ)
    (base : Y → ℝ) (C : Y → A → ℝ) (Q : FiniteKernel Y A) (hγ : 0 < γ)
    (hm : ∀ y, 0 < μ y) (hr : ∀ a, 0 < r a) (hq : ∀ a, 0 < Q.predictive μ a) :
    0 ≤ netGain μ r γ (gated base C 0) Q ↔ Q = blind r := by
  rw [information_budget μ r γ 0 base C Q hγ, mul_zero, zero_mul,
    ← effort_split μ r Q hm hr hq, ← conditionalKL_eq_zero_iff μ Q (blind r) hm]
  exact ⟨fun h => le_antisymm h (conditionalKL_nonneg μ Q (blind r)), le_of_eq⟩

namespace Dynamic

open FEP.PolicyTrees FEP.ActiveInference

variable {B U O S : Type*} [Fintype B] [Fintype U] [Fintype O] [Fintype S]

/-- The clock is the number of stages left *after* this choice. -/
abbrev Rule (B U : Type*) [Fintype U] := ℕ → B → FiniteLaw U

def Supported (π r : Rule B U) : Prop :=
  ∀ n b a, π n b a ≠ 0 → 0 < r n b a

variable (m : PolicyTreeModel B U O) (π r : Rule B U) (γ : ℝ)

/-- A choice precedes its report. The update may retain the entire history. -/
def nextValue (v : B → ℝ) (b : B) (a : U) : ℝ :=
  expectation (m.observationLaw b a) (fun o => v (m.update b a o))

def step (n : ℕ) (b : B) (v : B → ℝ) : ℝ :=
  expectation (π n b) (nextValue m v b)

/-- On-policy occupation integral, without a stationarity assumption. -/
def total (f : ℕ → B → ℝ) : ℕ → B → ℝ
  | 0, _ => 0
  | n+1, b => f n b + step m π n b (total f n)

/-- Only visited nodes constrain a minimizing rule. -/
def OnPath (P : ℕ → B → Prop) : ℕ → B → Prop
  | 0, _ => True
  | n+1, b => P n b ∧ ∀ a, 0 < π n b a → ∀ o, 0 < m.observationLaw b a o →
      OnPath P n (m.update b a o)

theorem mean_nonneg {D : Type*} [Fintype D] (p : FiniteLaw D)
    (v : D → ℝ) (h : ∀ d, 0 ≤ v d) : 0 ≤ expectation p v :=
  sum_nonneg fun d _ => mul_nonneg (p.nonneg d) (h d)

theorem mean_zero_iff {D : Type*} [Fintype D] (p : FiniteLaw D)
    (v : D → ℝ) (h : ∀ d, 0 ≤ v d) :
    expectation p v = 0 ↔ ∀ d, 0 < p d → v d = 0 := by
  rw [expectation, sum_eq_zero_iff_of_nonneg
    (fun d _ => mul_nonneg (p.nonneg d) (h d))]
  constructor
  · exact fun e d hd => (mul_eq_zero.mp (e d (mem_univ d))).resolve_left hd.ne'
  · intro e d _
    rcases (p.nonneg d).eq_or_lt with hd | hd
    · rw [← hd, zero_mul]
    · rw [e d hd, mul_zero]

theorem total_nonneg (f : ℕ → B → ℝ) (h : ∀ n b, 0 ≤ f n b) (n : ℕ) (b : B) :
    0 ≤ total m π f n b := by
  induction n generalizing b with
  | zero => exact le_rfl
  | succ n ih =>
    rw [total]
    exact add_nonneg (h n b) (mean_nonneg _ _ fun _ =>
      mean_nonneg _ _ fun _ => ih _)

theorem total_zero_iff (f : ℕ → B → ℝ) (h : ∀ n b, 0 ≤ f n b)
    (P : ℕ → B → Prop) (e : ∀ n b, f n b = 0 ↔ P n b) (n : ℕ) (b : B) :
    total m π f n b = 0 ↔ OnPath m π P n b := by
  induction n generalizing b with
  | zero => simp [total, OnPath]
  | succ n ih =>
    have hn : ∀ a, 0 ≤ nextValue m (total m π f n) b a :=
      fun _ => mean_nonneg _ _ fun _ => total_nonneg m π f h n _
    rw [total, OnPath, step, add_eq_zero_iff_of_nonneg (h n b)
      (mean_nonneg _ _ hn), e, mean_zero_iff _ _ hn]
    simp only [nextValue, mean_zero_iff _ _ (fun _ => total_nonneg m π f h n _), ih]

theorem total_linear (f g : ℕ → B → ℝ) (c : ℝ) (n : ℕ) (b : B) :
    total m π (fun i x => f i x + c * g i x) n b =
      total m π f n b + c * total m π g n b := by
  induction n generalizing b with
  | zero => simp [total]
  | succ n ih =>
    simp only [total, step, nextValue, expectation, ih, mul_add, mul_sum, sum_add_distrib]
    ring_nf

/-- A potential difference telescopes under the *candidate* dynamics. -/
theorem telescope (v : ℕ → B → ℝ) (hv : ∀ b, v 0 b = 0) (n : ℕ) (b : B) :
    total m π (fun i x => v (i+1) x - step m π i x (v i)) n b = v n b := by
  induction n generalizing b with
  | zero => exact (hv b).symm
  | succ n ih => rw [total, funext ih, sub_add_cancel]

def backup (n : ℕ) (v : B → ℝ) (b : B) (a : U) : ℝ :=
  m.stageCost n b a + nextValue m v b a

def value : ℕ → B → ℝ
  | 0, _ => 0
  | n+1, b =>
    let q := backup m n (value n) b
    efeControlObjective (r n b) γ q (controlPosterior (r n b) γ q)

def optimal (n : ℕ) (b : B) : FiniteLaw U :=
  controlPosterior (r n b) γ (backup m n (value m r γ n) b)

def evaluate : ℕ → B → ℝ :=
  total m π (fun i x => efeControlObjective (r i x) γ (m.stageCost i x) (π i x))

theorem optimal_supported : Supported (optimal m r γ) r :=
  fun _ _ => controlPosterior_relativeSupport _ _ _

theorem residual (hγ : γ ≠ 0) (h : Supported π r) (i : ℕ) (x : B) :
    efeControlObjective (r i x) γ (m.stageCost i x) (π i x) =
      (value m r γ (i+1) x - step m π i x (value m r γ i)) +
      γ⁻¹ * finiteKL (π i x) (optimal m r γ i x) := by
  rw [optimal, ← efeControlObjective_sub_eq_kl_of_relativeSupport _ γ hγ _ _ (h i x),
    value]
  simp only [step, efeControlObjective, expectation, backup, mul_add, sum_add_distrib]
  ring

/-- Finite-horizon performance difference, valid even for a sparse reference. -/
theorem regret (hγ : γ ≠ 0) (h : Supported π r) (n : ℕ) (b : B) :
    evaluate m π r γ n b - value m r γ n b =
      γ⁻¹ * total m π (fun i x => finiteKL (π i x) (optimal m r γ i x)) n b := by
  unfold evaluate
  simp_rw [residual m π r γ hγ h]
  rw [total_linear, telescope m π _ (fun _ => rfl)]
  ring

theorem optimality (hγ : 0 < γ) (h : Supported π r) (n : ℕ) (b : B) :
    value m r γ n b ≤ evaluate m π r γ n b := by
  rw [← sub_nonneg, regret m π r γ hγ.ne' h]
  exact mul_nonneg (inv_nonneg.mpr hγ.le)
    (total_nonneg _ _ _ (fun _ _ => finiteKL_nonneg _ _) _ _)

theorem attained (hγ : γ ≠ 0) (n : ℕ) (b : B) :
    evaluate m (optimal m r γ) r γ n b = value m r γ n b := by
  rw [← sub_eq_zero, regret _ _ _ _ hγ (optimal_supported _ _ _)]
  have z : ∀ i x, total m (optimal m r γ) (fun _ _ => 0) i x = 0 := by
    intro i x
    induction i generalizing x with
    | zero => rfl
    | succ i ih => simp [total, step, nextValue, expectation, ih]
  simp [finiteKL_self, z]

theorem minimizes_iff (hγ : γ ≠ 0) (h : Supported π r) (n : ℕ) (b : B) :
    evaluate m π r γ n b = value m r γ n b ↔
      OnPath m π (fun i x => π i x = optimal m r γ i x) n b := by
  rw [← sub_eq_zero, regret _ _ _ _ hγ h, mul_eq_zero, or_iff_right (inv_ne_zero hγ)]
  exact total_zero_iff _ _ _ (fun _ _ => finiteKL_nonneg _ _) _
    (fun _ _ => finiteKL_eq_zero_iff _ _) _ _

variable {Z' : Type*} [Fintype Z'] (s : PolicyTreeModel B U Z')

/-- Signed error in one backup, using the surrogate's own continuation.
Both the report law and the update may change, even the report alphabet. -/
def discrepancy (i : ℕ) (x : B) (a : U) : ℝ :=
  backup m i (value s r γ i) x a - backup s i (value s r γ i) x a

theorem transfer (hγ : γ ≠ 0) (h : Supported π r) (n : ℕ) (b : B) :
    evaluate m π r γ n b - value s r γ n b =
      total m π (fun i x => expectation (π i x) (discrepancy m r γ s i x) +
        γ⁻¹ * finiteKL (π i x) (optimal s r γ i x)) n b := by
  have he : ∀ i x, efeControlObjective (r i x) γ (m.stageCost i x) (π i x) =
      (value s r γ (i+1) x - step m π i x (value s r γ i)) + 1 *
      (expectation (π i x) (discrepancy m r γ s i x) +
        γ⁻¹ * finiteKL (π i x) (optimal s r γ i x)) := by
    intro i x
    rw [optimal, ← efeControlObjective_sub_eq_kl_of_relativeSupport _ γ hγ _ _ (h i x),
      value]
    simp only [step, discrepancy, efeControlObjective, expectation, backup, mul_add,
      mul_sub, sum_add_distrib, sum_sub_distrib]
    ring
  unfold evaluate
  simp_rw [he]
  rw [total_linear, telescope m π _ (fun _ => rfl)]
  ring

theorem mean_mono {D : Type*} [Fintype D] (p : FiniteLaw D) {f g : D → ℝ}
    (h : ∀ x, f x ≤ g x) : expectation p f ≤ expectation p g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (p.nonneg x)

theorem mean_const {D : Type*} [Fintype D] (p : FiniteLaw D) (c : ℝ) :
    expectation p (fun _ => c) = c := by
  rw [expectation, ← sum_mul, p.sum_one, one_mul]

theorem total_mono {f g : ℕ → B → ℝ} (h : ∀ i x, f i x ≤ g i x) (n : ℕ) (b : B) :
    total m π f n b ≤ total m π g n b := by
  induction n generalizing b with
  | zero => exact le_rfl
  | succ n ih =>
    rw [total, total]
    exact add_le_add (h n b) (mean_mono _ fun _ => mean_mono _ fun _ => ih _)

theorem total_const (c : ℝ) (n : ℕ) (b : B) :
    total m π (fun _ _ => c) n b = n * c := by
  induction n generalizing b with
  | zero => simp [total]
  | succ n ih =>
    have hc : nextValue m (total m π (fun _ _ => c) n) b = fun _ => n * c := by
      funext a
      simp only [nextValue, ih, mean_const]
    rw [total, step, hc, mean_const, Nat.cast_succ]
    ring

/-- A uniform interval on the Bellman discrepancy suffices. Its *width*
controls transfer regret, so a common bias is harmless. -/
theorem transfer_bound (hγ : 0 < γ) (lo hi : ℝ)
    (e : ∀ i x a, lo ≤ discrepancy m r γ s i x a ∧ discrepancy m r γ s i x a ≤ hi)
    (n : ℕ) (b : B) :
    evaluate m (optimal s r γ) r γ n b - value m r γ n b ≤ n * (hi - lo) := by
  have lower : (n : ℝ) * lo ≤ value m r γ n b - value s r γ n b := by
    rw [← attained m r γ hγ.ne' n b, transfer _ _ _ _ s hγ.ne' (optimal_supported _ _ _),
      ← total_const m (optimal m r γ) lo n b]
    apply total_mono
    intro i x
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (inv_nonneg.mpr hγ.le) (finiteKL_nonneg _ _))
    rw [← mean_const (optimal m r γ i x) lo]
    exact mean_mono _ fun a => (e i x a).1
  have upper : evaluate m (optimal s r γ) r γ n b - value s r γ n b ≤ n * hi := by
    rw [transfer _ _ _ _ s hγ.ne' (optimal_supported _ _ _),
      ← total_const m (optimal s r γ) hi n b]
    apply total_mono
    intro i x
    rw [finiteKL_self, mul_zero, add_zero, ← mean_const (optimal s r γ i x) hi]
    exact mean_mono _ fun a => (e i x a).2
  linarith

variable (M : EFEPolicyTreeModel B S U O)

/-- Equality of primitives transports *every* controller, including
the optimizer and transfer bound, between the two EFE descriptions. -/
theorem efe_model_eq : efePolicyTreeModel M = riskAmbiguityPolicyTreeModel M := by
  unfold efePolicyTreeModel riskAmbiguityPolicyTreeModel
  congr 1
  funext _ b a
  exact expectedFreeEnergy_eq_risk_add_ambiguity _ _ (M.support b)

abbrev Recognition (B U O S : Type*) [Fintype S] :=
  ℕ → B → U → O → FiniteLaw S

def bayes (_ : ℕ) (b : B) (a : U) (o : O) : FiniteLaw S :=
  posteriorState (M.generative b) a o ((M.support b).outcome_pos a o)

variable (q : Recognition B U O S)

/-- Posterior-form VFE minus evidence surprisal, averaged in the
generative report law. For a log-density reading require recognition
supported on the posterior. No such premise is needed for totalized KL. -/
def excess (i : ℕ) (b : B) : ℝ :=
  expectation (π i b) fun a =>
    expectation (predictedOutcome (M.generative b) a) fun o =>
      variationalFreeEnergy (M.generative b) a o ((M.support b).outcome_pos a o)
        (q i b a o) - outcomeSurprisal (M.generative b) a o

theorem excess_eq (i : ℕ) (b : B) :
    excess π M q i b = expectation (π i b) fun a =>
      expectation (predictedOutcome (M.generative b) a) fun o =>
        finiteKL (q i b a o) (bayes M i b a o) := by
  simp only [excess, variationalFreeEnergy, add_sub_cancel_right, bayes]

theorem excess_nonneg (i : ℕ) (b : B) : 0 ≤ excess π M q i b := by
  rw [excess_eq]
  exact mean_nonneg _ _ fun _ => mean_nonneg _ _ fun _ => finiteKL_nonneg _ _

def Recognizes (i : ℕ) (b : B) : Prop :=
  ∀ a, 0 < π i b a → ∀ o, q i b a o = bayes M i b a o

theorem excess_zero_iff (i : ℕ) (b : B) :
    excess π M q i b = 0 ↔ Recognizes π M q i b := by
  rw [excess_eq, mean_zero_iff _ _ (fun _ => mean_nonneg _ _ fun _ => finiteKL_nonneg _ _)]
  unfold Recognizes
  apply forall_congr'
  intro a
  rw [mean_zero_iff _ _ (fun _ => finiteKL_nonneg _ _)]
  simp only [finiteKL_eq_zero_iff, (M.support b).outcome_pos, forall_const]

/-- Joint score with a distinct recognition weight. The update and the
report distribution are held fixed as q varies. -/
def joint (η : ℝ) : ℕ → B → ℝ :=
  total (efePolicyTreeModel M) π fun i b =>
    efeControlObjective (r i b) γ ((efePolicyTreeModel M).stageCost i b) (π i b) +
      η * excess π M q i b

theorem joint_gap (η : ℝ) (hγ : γ ≠ 0) (h : Supported π r) (n : ℕ) (b : B) :
    joint π r γ M q η n b - value (riskAmbiguityPolicyTreeModel M) r γ n b =
      γ⁻¹ * total (efePolicyTreeModel M) π (fun i x =>
        finiteKL (π i x) (optimal (efePolicyTreeModel M) r γ i x)) n b +
      η * total (efePolicyTreeModel M) π (excess π M q) n b := by
  rw [joint, total_linear, ← efe_model_eq, ← regret _ _ _ _ hγ h, evaluate]
  ring

theorem joint_minimum (η : ℝ) (hγ : 0 < γ) (hl : 0 ≤ η)
    (h : Supported π r) (n : ℕ) (b : B) :
    value (efePolicyTreeModel M) r γ n b ≤ joint π r γ M q η n b := by
  rw [joint, total_linear]
  exact le_add_of_le_of_nonneg (optimality _ _ _ _ hγ h _ _)
    (mul_nonneg hl (total_nonneg _ _ _ (excess_nonneg _ _ _) _ _))

theorem joint_exact_iff (η : ℝ) (hγ : 0 < γ) (hl : 0 < η)
    (h : Supported π r) (n : ℕ) (b : B) :
    joint π r γ M q η n b = value (efePolicyTreeModel M) r γ n b ↔
      OnPath (efePolicyTreeModel M) π (fun i x =>
        π i x = optimal (efePolicyTreeModel M) r γ i x) n b ∧
      OnPath (efePolicyTreeModel M) π (Recognizes π M q) n b := by
  rw [joint, total_linear, ← minimizes_iff _ _ _ _ hγ.ne' h,
    ← total_zero_iff _ _ _ (excess_nonneg π M q) _ (excess_zero_iff π M q)]
  change evaluate _ _ _ _ _ _ + _ = _ ↔ _
  have ha := optimality (efePolicyTreeModel M) π r γ hγ h n b
  have hb := total_nonneg (efePolicyTreeModel M) π _ (excess_nonneg π M q) n b
  constructor
  · intro he
    have hz : η * total (efePolicyTreeModel M) π (excess π M q) n b = 0 := by
      exact le_antisymm (by linarith) (mul_nonneg hl.le hb)
    exact ⟨by linarith, (mul_eq_zero.mp hz).resolve_left hl.ne'⟩
  · rintro ⟨h₁,h₂⟩
    rw [h₁,h₂,mul_zero,add_zero]

theorem joint_attained (η : ℝ) (hγ : γ ≠ 0) (n : ℕ) (b : B) :
    joint (optimal (efePolicyTreeModel M) r γ) r γ M (bayes M) η n b =
      value (efePolicyTreeModel M) r γ n b := by
  rw [joint, total_linear]
  have hz := (total_zero_iff (efePolicyTreeModel M) (optimal (efePolicyTreeModel M) r γ)
    _ (excess_nonneg (optimal (efePolicyTreeModel M) r γ) M (bayes M)) _ (excess_zero_iff _ M (bayes M)) n b).mpr
  have ht : OnPath (efePolicyTreeModel M) (optimal (efePolicyTreeModel M) r γ)
      (Recognizes (optimal (efePolicyTreeModel M) r γ) M (bayes M)) n b := by
    clear hz
    induction n generalizing b with
    | zero => trivial
    | succ n ih => exact ⟨fun _ _ _ => rfl, fun _ _ _ _ => ih _⟩
  rw [hz ht, mul_zero, add_zero]
  exact attained _ _ _ hγ _ _

/-- The recognition gap can depend on the action. A controller that
anticipates an imperfect recognizer therefore faces a modified cost. -/
def priced (η : ℝ) : PolicyTreeModel B U O :=
  { efePolicyTreeModel M with
    stageCost := fun i x a => (efePolicyTreeModel M).stageCost i x a + η *
      expectation (predictedOutcome (M.generative x) a) (fun o =>
        finiteKL (q i x a o) (bayes M i x a o)) }

theorem priced_evaluation (η : ℝ) (n : ℕ) (b : B) :
    evaluate (priced M q η) π r γ n b = joint π r γ M q η n b := by
  have he : ∀ i x, efeControlObjective (r i x) γ ((priced M q η).stageCost i x) (π i x) =
      efeControlObjective (r i x) γ ((efePolicyTreeModel M).stageCost i x) (π i x) +
        η * excess π M q i x := by
    intro i x
    rw [excess_eq]
    simp only [efeControlObjective, priced, expectation, mul_add, sum_add_distrib, mul_sum]
    rw [add_right_comm]
    congr 1
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro o _
    ring
  unfold evaluate joint
  simp_rw [he]
  induction n generalizing b with
  | zero => rfl
  | succ n ih => rw [total, total, funext ih]; rfl

theorem adapts (η : ℝ) (hγ : 0 < γ) (h : Supported π r) (n : ℕ) (b : B) :
    joint (optimal (priced M q η) r γ) r γ M q η n b ≤ joint π r γ M q η n b := by
  rw [← priced_evaluation, ← priced_evaluation, attained _ _ _ hγ.ne']
  exact optimality _ _ _ _ hγ h _ _

/-- Adapting can reduce recognition loss by changing occupancy, at
the cost of control regret measured in the original EFE problem. -/
theorem adaptation_budget (η : ℝ) (hγ : 0 < γ) (n : ℕ) (b : B) :
    let m := efePolicyTreeModel M
    let a := optimal (priced M q η) r γ
    let d := optimal m r γ
    γ⁻¹ * total m a (fun i x => finiteKL (a i x) (d i x)) n b ≤
      η * (total m d (excess d M q) n b - total m a (excess a M q) n b) := by
  let m := efePolicyTreeModel M
  let d := optimal m r γ
  let a := optimal (priced M q η) r γ
  have hu := adapts d r γ M q η hγ (optimal_supported _ _ _) n b
  have he := joint_gap a r γ M q η hγ.ne' (optimal_supported _ _ _) n b
  rw [← efe_model_eq] at he
  have hd : joint d r γ M q η n b =
      value m r γ n b + η * total m d (excess d M q) n b := by
    rw [joint, total_linear, ← attained m r γ hγ.ne' n b]
    rfl
  rw [hd] at hu
  dsimp only
  rw [mul_sub]
  linarith

end Dynamic

end

end FEP.AdaptiveValue
