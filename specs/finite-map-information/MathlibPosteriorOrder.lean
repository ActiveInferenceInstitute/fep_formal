import MathlibRandomization
import FepSketches.policy_tree
import Mathlib.Analysis.Convex.Jensen

/-!
# One-prior convex order of finite posterior laws

Signals label atoms of a posterior law, so equal posterior vectors accumulate
their probabilities automatically. Zero-mass signals may have arbitrary
fallback laws. A full-support reference prior lets posterior tests detect
every failed simulation, including those separated by a different prior.
-/

namespace FEP.DeficiencyCertificate

open FEP.PolicyTrees FEP.FiniteInformation
open scoped BigOperators

noncomputable section

variable {Θ X Y A : Type*} [Fintype Θ] [Fintype X] [Fintype Y] [Fintype A]

def posteriorMean (P : FiniteKernel Θ X) (ρ : FiniteLaw Θ)
    (f : X → FiniteLaw Θ) (φ : (Θ → ℝ) → ℝ) : ℝ :=
  ∑ x, P.predictive ρ x * φ (sensedBelief ρ P x (f x)).mass

theorem posteriorMean_fallback (P : FiniteKernel Θ X) (ρ : FiniteLaw Θ)
    (f g : X → FiniteLaw Θ) (φ : (Θ → ℝ) → ℝ) :
    posteriorMean P ρ f φ = posteriorMean P ρ g φ := by
  apply Finset.sum_congr rfl
  intro x _
  rcases ((P.predictive ρ).nonneg x).eq_or_lt with hx | hx
  · rw [← hx, zero_mul, zero_mul]
  · simp only [sensedBelief, dite_eq_left hx]

/-- Probability vectors as a convex subset of the ambient Euclidean coordinates. -/
def simplexSet (Θ : Type*) [Fintype Θ] : Set (Θ → ℝ) :=
  {r | (∀ i, 0 ≤ r i) ∧ ∑ i, r i = 1}

theorem simplexSet_convex : Convex ℝ (simplexSet Θ) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hp.2, hq.2, mul_one, hab]

def posteriorOrder (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y) (ρ : FiniteLaw Θ)
    (f : X → FiniteLaw Θ) (g : Y → FiniteLaw Θ) : Prop :=
  ∀ φ : (Θ → ℝ) → ℝ, ConvexOn ℝ (simplexSet Θ) φ →
    posteriorMean Q ρ g φ ≤ posteriorMean P ρ f φ

/-- Signal coupling whose conditional mean of fine posteriors is the coarse posterior. -/
def posteriorCoupling (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y) (ρ : FiniteLaw Θ)
    (f : X → FiniteLaw Θ) (g : Y → FiniteLaw Θ) : Prop :=
  ∃ C : FiniteLaw (X × Y), C.fstMarginal = P.predictive ρ ∧ C.sndMarginal = Q.predictive ρ ∧
    ∀ y i, (∑ x, C (x, y) * sensedBelief ρ P x (f x) i) =
      Q.predictive ρ y * sensedBelief ρ Q y (g y) i

theorem simulation_coupling (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y) (ρ : FiniteLaw Θ)
    (f : X → FiniteLaw Θ) (g : Y → FiniteLaw Θ)
    (hs : ∃ K : FiniteKernel X Y, FiniteKernel.comp K P = Q) :
    posteriorCoupling P Q ρ f g := by
  obtain ⟨K, rfl⟩ := hs
  refine ⟨K.joint (P.predictive ρ), FiniteLaw.ext_mass (funext
    (FiniteKernel.joint_fstMarginal_mass _ _)), (FiniteKernel.predictive_comp ρ K P).symm, ?_⟩
  intro y i
  rw [sensedBelief_reconstruction]
  change ∑ x, P.predictive ρ x * K x y * sensedBelief ρ P x (f x) i =
    ρ i * ∑ x, P i x * K x y
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_right_comm, sensedBelief_reconstruction, mul_assoc]

/-- Normalize occupied rows of the coupling and use the target marginal
on all other rows. No division by a null probability is needed. -/
theorem coupling_simulation (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y) (ρ : FiniteLaw Θ)
    (f : X → FiniteLaw Θ) (g : Y → FiniteLaw Θ) (hρ : ∀ i, 0 < ρ i)
    (hc : posteriorCoupling P Q ρ f g) :
    ∃ K : FiniteKernel X Y, FiniteKernel.comp K P = Q := by
  obtain ⟨C, hx, _, hm⟩ := hc
  have row (x : X) : ∑ y, C (x, y) = P.predictive ρ x :=
    congrArg (fun m : FiniteLaw X => m x) hx
  let D (x : X) (y : Y) := if 0 < P.predictive ρ x then C (x, y) / P.predictive ρ x
    else Q.predictive ρ y
  have hn (x : X) (y : Y) : 0 ≤ D x y := by
    unfold D
    split
    · exact div_nonneg (C.nonneg _) ((P.predictive ρ).nonneg _)
    · exact (Q.predictive ρ).nonneg _
  have hr (x : X) : ∑ y, D x y = 1 := by
    by_cases h : 0 < P.predictive ρ x
    · simp only [D, ite_eq_left h, ← Finset.sum_div, row, div_self h.ne']
    · simp only [D, ite_eq_right h, FiniteLaw.sum_one]
  have hD (x : X) (y : Y) : P.predictive ρ x * D x y = C (x, y) := by
    rcases ((P.predictive ρ).nonneg x).eq_or_lt with h | h
    · rw [← h, zero_mul]
      exact le_antisymm (C.nonneg _) ((Finset.single_le_sum
        (fun z _ => C.nonneg (x, z)) (Finset.mem_univ y)).trans_eq ((row x).trans h.symm))
    · unfold D
      rw [ite_eq_left h, mul_div_cancel₀ _ h.ne']
  refine ⟨⟨D, hn, hr⟩, FiniteKernel.ext_mass ?_⟩
  funext i y
  apply mul_left_cancel₀ (hρ i).ne'
  change ρ i * (∑ x, P i x * D x y) = ρ i * Q i y
  rw [← sensedBelief_reconstruction ρ Q y (g y), ← hm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_assoc, ← sensedBelief_reconstruction ρ P x (f x), mul_right_comm, hD]

/-- Conditional finite Jensen, including empty columns of a signal coupling. -/
theorem coupling_convex_order (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y) (ρ : FiniteLaw Θ)
    (f : X → FiniteLaw Θ) (g : Y → FiniteLaw Θ) (hc : posteriorCoupling P Q ρ f g) :
    posteriorOrder P Q ρ f g := by
  obtain ⟨C, hx, hy, hm⟩ := hc
  let b (x : X) := (sensedBelief ρ P x (f x)).mass
  let a (y : Y) := (sensedBelief ρ Q y (g y)).mass
  have cols (y : Y) : ∑ x, C (x, y) = Q.predictive ρ y :=
    congrArg (fun m : FiniteLaw Y => m y) hy
  have rows (x : X) : ∑ y, C (x, y) = P.predictive ρ x :=
    congrArg (fun m : FiniteLaw X => m x) hx
  intro φ hφ
  have cond (y : Y) : Q.predictive ρ y * φ (a y) ≤ ∑ x, C (x, y) * φ (b x) := by
    rcases ((Q.predictive ρ).nonneg y).eq_or_lt with h | h
    · have hz := (Finset.sum_eq_zero_iff_of_nonneg
        (fun x _ => C.nonneg (x, y))).mp ((cols y).trans h.symm)
      rw [← h, zero_mul]
      exact (Finset.sum_eq_zero (fun x hmem => by rw [hz x hmem, zero_mul])).symm.le
    let w (x : X) := C (x, y) / Q.predictive ρ y
    have hw : ∑ x, w x = 1 := by unfold w; rw [← Finset.sum_div, cols, div_self h.ne']
    have hbar : ∑ x, w x • b x = a y := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w, b, a]
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, hm, mul_div_cancel_left₀ _ h.ne']
    have hb (x : X) : b x ∈ simplexSet Θ :=
      ⟨(sensedBelief ρ P x (f x)).nonneg, (sensedBelief ρ P x (f x)).sum_one⟩
    have hj := hφ.map_sum_le (fun x _ => div_nonneg (C.nonneg (x,y)) h.le) hw (fun x _ => hb x)
    rw [hbar] at hj
    apply (mul_le_mul_of_nonneg_left hj h.le).trans_eq
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by
      rw [smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ h.ne']
  exact (Finset.sum_le_sum (s := Finset.univ) fun y _ => cond y).trans_eq (by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, rows]
    rfl)

/-- A negative Bayes envelope reweighted from ρ to the decision problem's prior. -/
def decisionTest [Nonempty A] (ρ p : FiniteLaw Θ) (ℓ : Θ → A → ℝ) (r : Θ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a => -(∑ i, r i * (p i * ℓ i a / ρ i)))

theorem decisionTest_convex [Nonempty A] (ρ p : FiniteLaw Θ) (ℓ : Θ → A → ℝ) :
    ConvexOn ℝ (simplexSet Θ) (decisionTest ρ p ℓ) := by
  refine ⟨simplexSet_convex, ?_⟩
  intro r _ s _ a b ha hb _
  refine Finset.sup'_le _ _ fun x _ => ?_
  let L (v : Θ → ℝ) (z : A) := -(∑ i, v i * (p i * ℓ i z / ρ i))
  have h (v : Θ → ℝ) : L v x ≤ decisionTest ρ p ℓ v :=
    Finset.le_sup' (L v) (Finset.mem_univ x)
  refine le_trans (le_of_eq ?_) (add_le_add
    (mul_le_mul_of_nonneg_left (h r) ha) (mul_le_mul_of_nonneg_left (h s) hb))
  simp only [L, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

/-- Weight cancellation needs only the reference prior to have full support.
No signal probability is cancelled. -/
theorem decisionTest_mean [Nonempty A] (P : FiniteKernel Θ X) (ρ p : FiniteLaw Θ)
    (f : X → FiniteLaw Θ) (ℓ : Θ → A → ℝ) (hρ : ∀ i, 0 < ρ i) :
    posteriorMean P ρ f (decisionTest ρ p ℓ) = -decisionRisk P p ℓ := by
  rw [decisionRisk, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x _
  let L (a : A) := -(∑ i, sensedBelief ρ P x (f x) i * (p i * ℓ i a / ρ i))
  have hs (a : A) : P.predictive ρ x * L a = -actionCost P p ℓ x a := by
    unfold L
    rw [mul_neg, Finset.mul_sum, actionCost]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, sensedBelief_reconstruction]
    field_simp [(hρ i).ne']
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty L
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (actionCost P p ℓ x)
  change P.predictive ρ x * Finset.univ.sup' Finset.univ_nonempty L =
    -Finset.univ.inf' Finset.univ_nonempty (actionCost P p ℓ x)
  apply le_antisymm
  · rw [ha, hs]
    exact neg_le_neg (Finset.inf'_le _ (Finset.mem_univ a))
  · rw [hb, ← hs]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' _ (Finset.mem_univ b))
      ((P.predictive ρ).nonneg x)

variable [Nonempty Θ] [Nonempty Y]

theorem convex_order_simulation (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y) (ρ : FiniteLaw Θ)
    (f : X → FiniteLaw Θ) (g : Y → FiniteLaw Θ) (hρ : ∀ i, 0 < ρ i)
    (ho : posteriorOrder P Q ρ f g) :
    ∃ K : FiniteKernel X Y, FiniteKernel.comp K P = Q := by
  obtain ⟨p, ℓ, _, hgap⟩ := attaining_decision P Q
  have hi := ho _ (decisionTest_convex ρ p ℓ)
  rw [decisionTest_mean Q ρ p g ℓ hρ, decisionTest_mean P ρ p f ℓ hρ] at hi
  exact (deficiency_eq_zero_iff P Q).mp
    (le_antisymm (hgap.symm.trans_le (sub_nonpos.mpr (neg_le_neg_iff.mp hi)))
      (deficiency_nonneg P Q))

/-- The one-prior posterior comparison, a martingale signal coupling and
a stochastic simulation are equivalent on finite experiments. -/
theorem posterior_comparison (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y) (ρ : FiniteLaw Θ)
    (f : X → FiniteLaw Θ) (g : Y → FiniteLaw Θ) (hρ : ∀ i, 0 < ρ i) :
    ((∃ K : FiniteKernel X Y, FiniteKernel.comp K P = Q) ↔ posteriorCoupling P Q ρ f g) ∧
    (posteriorCoupling P Q ρ f g ↔ posteriorOrder P Q ρ f g) ∧
    (posteriorOrder P Q ρ f g ↔ ∃ K : FiniteKernel X Y, FiniteKernel.comp K P = Q) := by
  have a := simulation_coupling P Q ρ f g
  have b := coupling_convex_order P Q ρ f g
  have c := convex_order_simulation P Q ρ f g hρ
  exact ⟨⟨a, coupling_simulation P Q ρ f g hρ⟩, ⟨b, a ∘ c⟩, ⟨c, b ∘ a⟩⟩

theorem posterior_equivalence [Nonempty X] (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y)
    (ρ : FiniteLaw Θ) (f : X → FiniteLaw Θ) (g : Y → FiniteLaw Θ) (hρ : ∀ i, 0 < ρ i) :
    experimentDistance P Q = 0 ↔
      ∀ φ, ConvexOn ℝ (simplexSet Θ) φ → posteriorMean P ρ f φ = posteriorMean Q ρ g φ := by
  rw [experimentDistance_eq_zero_iff, ← (posterior_comparison P Q ρ f g hρ).2.2,
    ← (posterior_comparison Q P ρ g f hρ).2.2]
  exact ⟨fun h φ hφ => le_antisymm (h.2 φ hφ) (h.1 φ hφ),
    fun h => ⟨fun φ hφ => (h φ hφ).symm.le, fun φ hφ => (h φ hφ).le⟩⟩

/-! ## Separating and limiting examples -/

def bitPrior : FiniteLaw Bool := FiniteLaw.uniform

def splitBit : FiniteKernel Bool (Bool × Bool) where
  mass i z := if i = z.1 then 1 / 2 else 0
  nonneg _ _ := by split <;> norm_num
  sum_one i := by cases i <;> norm_num [Fintype.sum_prod_type, Fintype.sum_bool]

def perfectBit : FiniteKernel Bool Bool := FiniteKernel.identity

/-- Splitting every signal into two equiprobable labels and then forgetting
the auxiliary label gives genuine mutual simulation between different alphabets. -/
theorem split_bit_equivalent : experimentDistance perfectBit splitBit = 0 := by
  rw [experimentDistance_eq_zero_iff]
  refine ⟨⟨splitBit, FiniteKernel.comp_identity_right _⟩,
    ⟨FiniteKernel.deterministic Prod.fst, FiniteKernel.ext_mass ?_⟩⟩
  funext i y
  cases i <;> cases y <;>
    norm_num [perfectBit, splitBit, FiniteKernel.comp, FiniteKernel.identity,
      FiniteKernel.deterministic, Fintype.sum_prod_type, Fintype.sum_bool]

/-- Equal posterior distributions here means equality of every real test,
including the indicator of any set of posterior vectors. -/
theorem split_bit_posterior_law (f : Bool → FiniteLaw Bool)
    (g : Bool × Bool → FiniteLaw Bool) (φ : (Bool → ℝ) → ℝ) :
    posteriorMean perfectBit bitPrior f φ = posteriorMean splitBit bitPrior g φ := by
  have hp (x : Bool) : sensedBelief bitPrior perfectBit x (f x) = FiniteLaw.pointMass x := by
    apply FiniteLaw.ext_mass
    funext i
    have h := sensedBelief_reconstruction bitPrior perfectBit x (f x) i
    cases x <;> cases i <;>
      norm_num [bitPrior, FiniteLaw.uniform, perfectBit, FiniteKernel.identity,
        FiniteKernel.deterministic, FiniteLaw.pointMass, FiniteKernel.predictive_mass,
        Fintype.sum_bool] at h ⊢ <;> linarith
  have hs (z : Bool × Bool) : sensedBelief bitPrior splitBit z (g z) =
      FiniteLaw.pointMass z.1 := by
    apply FiniteLaw.ext_mass
    funext i
    have h := sensedBelief_reconstruction bitPrior splitBit z (g z) i
    obtain ⟨x,y⟩ := z
    cases x <;> cases i <;>
      norm_num [bitPrior, FiniteLaw.uniform, splitBit, FiniteLaw.pointMass,
        FiniteKernel.predictive_mass, Fintype.sum_bool] at h ⊢ <;> linarith
  simp only [posteriorMean, hp, hs]
  norm_num [bitPrior, FiniteLaw.uniform, splitBit, perfectBit, FiniteKernel.identity,
    FiniteKernel.deterministic, FiniteKernel.predictive_mass, Fintype.sum_bool,
    Fintype.sum_prod_type]
  ring

def fairPair : FiniteLaw (Bool × Bool) := bitPrior.product bitPrior

def firstBit : FiniteKernel (Bool × Bool) Bool := FiniteKernel.deterministic Prod.fst
def secondBit : FiniteKernel (Bool × Bool) Bool := FiniteKernel.deterministic Prod.snd

/-- Absolute deviation of a bit probability from a half, expressed in the two
coordinates of the event that this bit is true. -/
def bitDeviation (u v : Bool × Bool) (r : Bool × Bool → ℝ) : ℝ :=
  |r u + r v - 1 / 2|

theorem bitDeviation_convex (u v : Bool × Bool) :
    ConvexOn ℝ (simplexSet (Bool × Bool)) (bitDeviation u v) := by
  refine ⟨simplexSet_convex, ?_⟩
  intro r _ s _ a b ha hb hab
  simp only [bitDeviation, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h : a * r u + b * s u + (a * r v + b * s v) - 1 / 2 =
      a * (r u + r v - 1 / 2) + b * (s u + s v - 1 / 2) := by
    linear_combination (1 / 2) * hab
  rw [h]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])

/-- The two coordinate observations have the same scalar information. -/
theorem fair_bits_equal_information :
    mutualInformation (firstBit.joint fairPair) = Real.log 2 ∧
      mutualInformation (secondBit.joint fairPair) = Real.log 2 := by
  have hρ (i : Bool × Bool) : 0 < fairPair i := by
    norm_num [fairPair, FiniteLaw.product, bitPrior, FiniteLaw.uniform]
  have h1 (y : Bool) : 0 < firstBit.predictive fairPair y := by
    cases y <;> norm_num [FiniteKernel.predictive_mass, firstBit, Fintype.sum_prod_type,
      Fintype.sum_bool, FiniteKernel.deterministic, fairPair, FiniteLaw.product, bitPrior,
      FiniteLaw.uniform]
  have h2 (y : Bool) : 0 < secondBit.predictive fairPair y := by
    cases y <;> norm_num [FiniteKernel.predictive_mass, secondBit, Fintype.sum_prod_type,
      Fintype.sum_bool, FiniteKernel.deterministic, fairPair, FiniteLaw.product, bitPrior,
      FiniteLaw.uniform]
  rw [mutualInformation_eq_predictive_entropy_sub_conditional _ _ hρ h1,
    mutualInformation_eq_predictive_entropy_sub_conditional _ _ hρ h2]
  constructor <;>
    norm_num [FiniteKernel.predictive_mass, firstBit, secondBit, Fintype.sum_prod_type,
      Fintype.sum_bool, FiniteKernel.deterministic, fairPair, FiniteLaw.product, bitPrior,
      FiniteLaw.uniform, FiniteKernel.row, entropy, conditionalEntropy, Real.negMulLog_eq_neg,
      show Real.log (1 / 2) = -Real.log 2 by rw [one_div, Real.log_inv]] <;> ring

/-- The convex posterior tests distinguish the two directions despite the equal MI. -/
theorem fair_bits_separation :
    let f := fun _ : Bool => fairPair
    let φ := bitDeviation (true,false) (true,true)
    let ψ := bitDeviation (false,true) (true,true)
    posteriorMean firstBit fairPair f φ = 1 / 2 ∧ posteriorMean secondBit fairPair f φ = 0 ∧
    posteriorMean firstBit fairPair f ψ = 0 ∧ posteriorMean secondBit fairPair f ψ = 1 / 2 := by
  norm_num [posteriorMean, sensedBelief, FiniteKernel.posterior,
    FiniteKernel.predictive_mass, firstBit, secondBit, Fintype.sum_prod_type,
    Fintype.sum_bool, FiniteKernel.deterministic, fairPair, FiniteLaw.product, bitPrior,
    FiniteLaw.uniform, bitDeviation]

theorem fair_bits_incomparable :
    (¬ ∃ K, FiniteKernel.comp K firstBit = secondBit) ∧
    (¬ ∃ K, FiniteKernel.comp K secondBit = firstBit) := by
  let f := fun _ : Bool => fairPair
  obtain ⟨h₁,h₂,h₃,h₄⟩ := fair_bits_separation
  constructor
  · intro hs
    have h := coupling_convex_order _ _ fairPair f f (simulation_coupling _ _ _ _ _ hs)
      _ (bitDeviation_convex (false,true) (true,true))
    rw [h₃, h₄] at h
    norm_num at h
  · intro hs
    have h := coupling_convex_order _ _ fairPair f f (simulation_coupling _ _ _ _ _ hs)
      _ (bitDeviation_convex (true,false) (true,true))
    rw [h₁, h₂] at h
    norm_num at h

/-- Under a point prior the posterior tests see just one atom. This cannot
detect the failure to simulate the perfect bit on the other truth. -/
theorem point_prior_obstruction :
    let ρ := FiniteLaw.pointMass false
    (∀ φ, posteriorMean blindBit ρ (fun _ => ρ) φ =
      posteriorMean perfectBit ρ (fun _ => ρ) φ) ∧ 0 < deficiency blindBit perfectBit := by
  constructor
  · intro φ
    norm_num [posteriorMean, sensedBelief, FiniteKernel.posterior, FiniteKernel.predictive_mass,
      blindBit, perfectBit, FiniteKernel.identity, FiniteKernel.deterministic,
      FiniteLaw.pointMass, Fintype.sum_bool]
    congr 1
    funext i
    cases i <;> norm_num
  · change 0 < deficiency blindBit (FiniteKernel.identity : FiniteKernel Bool Bool)
    rw [bit_randomization.2.2.2.1]
    norm_num
#print axioms posteriorMean_fallback
#print axioms simplexSet_convex
#print axioms simulation_coupling
#print axioms coupling_simulation
#print axioms coupling_convex_order
#print axioms decisionTest_convex
#print axioms decisionTest_mean
#print axioms convex_order_simulation
#print axioms posterior_comparison
#print axioms posterior_equivalence
#print axioms split_bit_equivalent
#print axioms split_bit_posterior_law
#print axioms bitDeviation_convex
#print axioms fair_bits_equal_information
#print axioms fair_bits_separation
#print axioms fair_bits_incomparable
#print axioms point_prior_obstruction

end

end FEP.DeficiencyCertificate
