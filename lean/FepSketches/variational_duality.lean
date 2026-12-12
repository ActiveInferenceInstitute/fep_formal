module
public import FepSketches.finite_information
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

@[expose] public section

/-!
# Finite and measure-native variational information bounds

The results here use the normalized `FiniteLaw`/`FiniteKernel` substrate.  All
logarithmic identities expose full-support premises.  In particular, no result
identifies the existing totalized real-valued KL with an extended divergence at
zero reference mass.

The separate native entropy inequality uses probability measures, an
integrable potential under the candidate, and an integrable exponential under
the reference. Its `ℝ≥0∞` bound retains infinite native KL. Equality after
`ENNReal.ofReal` clipping is not an optimizer characterization; the finite real
tilt identity records the actual gap.
-/

namespace FEP.VariationalDuality

open FEP FEP.FiniteInformation Finset InformationTheory
open scoped BigOperators

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- Expectation of a real potential under a finite law. -/
def expectation (law : FiniteLaw α) (potential : α → ℝ) : ℝ :=
  ∑ x, law x * potential x

/-- Data sufficient to certify a normalized finite Gibbs optimizer.  The
pointwise log-density identity is explicit, as are both support assumptions. -/
structure GibbsCertificate (α : Type*) [Fintype α] where
  reference : FiniteLaw α
  optimizer : FiniteLaw α
  potential : α → ℝ
  logPartition : ℝ
  reference_pos : ∀ x, 0 < reference x
  optimizer_pos : ∀ x, 0 < optimizer x
  log_optimizer : ∀ x,
    Real.log (optimizer x) =
      Real.log (reference x) + potential x - logPartition

/-- A closed non-vacuity witness: the uniform law is the Gibbs optimizer for a
zero potential, with log partition zero. -/
noncomputable def uniformZeroPotentialGibbs [Nonempty α] :
    GibbsCertificate α where
  reference := FiniteLaw.uniform
  optimizer := FiniteLaw.uniform
  potential _ := 0
  logPartition := 0
  reference_pos _ := by
    change 0 < ((Fintype.card α : ℝ)⁻¹)
    exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  optimizer_pos _ := by
    change 0 < ((Fintype.card α : ℝ)⁻¹)
    exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  log_optimizer _ := by simp

/-- Donsker--Varadhan objective for a finite potential and reference law. -/
noncomputable def dvObjective
    (certificate : GibbsCertificate α) (candidate : FiniteLaw α) : ℝ :=
  expectation candidate certificate.potential -
    finiteKL candidate certificate.reference

/-- Free-energy form of the same finite variational objective. -/
noncomputable def gibbsFreeEnergy
    (certificate : GibbsCertificate α) (candidate : FiniteLaw α) : ℝ :=
  finiteKL candidate certificate.reference -
    expectation candidate certificate.potential

/-- Exact finite Gibbs identity: the duality gap is KL to the certified Gibbs
optimizer. -/
theorem dvObjective_eq_logPartition_sub_kl
    (certificate : GibbsCertificate α) (candidate : FiniteLaw α) :
    dvObjective certificate candidate =
      certificate.logPartition -
        finiteKL candidate certificate.optimizer := by
  unfold dvObjective
  rw [finiteKL_eq_crossEntropy_sub_entropy candidate certificate.reference
      certificate.reference_pos,
    finiteKL_eq_crossEntropy_sub_entropy candidate certificate.optimizer
      certificate.optimizer_pos]
  simp only [expectation, crossEntropy, entropy]
  have hlog := certificate.log_optimizer
  simp_rw [hlog]
  simp_rw [mul_sub, mul_add]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hpartition :
      (∑ x, candidate x * certificate.logPartition) =
        certificate.logPartition := by
    rw [← Finset.sum_mul, candidate.sum_one, one_mul]
  have hneg (f : α → ℝ) :
      (∑ x, -candidate x * f x) = -(∑ x, candidate x * f x) := by
    simp_rw [neg_mul]
    rw [Finset.sum_neg_distrib]
  rw [hneg (fun x => Real.log (certificate.reference x)),
    hneg certificate.potential,
    hneg (fun _ => certificate.logPartition), hpartition]
  ring

/-- Finite Donsker--Varadhan upper bound. -/
theorem dvObjective_le_logPartition
    (certificate : GibbsCertificate α) (candidate : FiniteLaw α) :
    dvObjective certificate candidate ≤ certificate.logPartition := by
  rw [dvObjective_eq_logPartition_sub_kl]
  linarith [finiteKL_nonneg candidate certificate.optimizer]

/-- The explicit Gibbs optimizer attains the Donsker--Varadhan bound. -/
theorem dvObjective_optimizer (certificate : GibbsCertificate α) :
    dvObjective certificate certificate.optimizer =
      certificate.logPartition := by
  rw [dvObjective_eq_logPartition_sub_kl, finiteKL_self, sub_zero]

/-- The uniform zero-potential certificate attains objective value zero. -/
theorem uniformZeroPotentialGibbs_objective [Nonempty α] :
    dvObjective (uniformZeroPotentialGibbs (α := α))
        (uniformZeroPotentialGibbs (α := α)).optimizer = 0 := by
  exact dvObjective_optimizer (uniformZeroPotentialGibbs (α := α))

/-- Attainment uniquely identifies the normalized Gibbs optimizer. -/
theorem dvObjective_eq_logPartition_iff
    (certificate : GibbsCertificate α) (candidate : FiniteLaw α) :
    dvObjective certificate candidate = certificate.logPartition ↔
      candidate = certificate.optimizer := by
  rw [dvObjective_eq_logPartition_sub_kl]
  constructor
  · intro h
    have hzero : finiteKL candidate certificate.optimizer = 0 := by
      linarith
    exact (finiteKL_eq_zero_iff candidate certificate.optimizer).mp hzero
  · rintro rfl
    rw [finiteKL_self, sub_zero]

/-- Gibbs' variational principle in free-energy form. -/
theorem neg_logPartition_le_gibbsFreeEnergy
    (certificate : GibbsCertificate α) (candidate : FiniteLaw α) :
    -certificate.logPartition ≤ gibbsFreeEnergy certificate candidate := by
  have h := dvObjective_le_logPartition certificate candidate
  simpa [dvObjective, gibbsFreeEnergy] using neg_le_neg h

/-- The Gibbs optimizer exactly minimizes finite free energy. -/
theorem gibbsFreeEnergy_optimizer (certificate : GibbsCertificate α) :
    gibbsFreeEnergy certificate certificate.optimizer =
      -certificate.logPartition := by
  have h := dvObjective_optimizer certificate
  simpa [dvObjective, gibbsFreeEnergy] using congrArg Neg.neg h

/-! ## Coordinate and mean-field decompositions -/

/-- An ELBO-like score defined as negative divergence from a reference joint. -/
noncomputable def jointELBO
    (actualPrior referencePrior : FiniteLaw α)
    (actualKernel referenceKernel : FiniteKernel α β) : ℝ :=
  -finiteKL (actualKernel.joint actualPrior)
    (referenceKernel.joint referencePrior)

/-- Coordinate ELBO decomposition into a marginal score and expected
conditional divergence. -/
theorem jointELBO_coordinate_decomposition
    (actualPrior referencePrior : FiniteLaw α)
    (actualKernel referenceKernel : FiniteKernel α β)
    (hprior : ∀ x, 0 < referencePrior x)
    (hkernel : ∀ x y, 0 < referenceKernel x y) :
    jointELBO actualPrior referencePrior actualKernel referenceKernel =
      -finiteKL actualPrior referencePrior -
        conditionalKL actualPrior actualKernel referenceKernel := by
  rw [jointELBO,
    finiteKL_joint_chain_rule actualPrior referencePrior actualKernel
      referenceKernel hprior hkernel]
  ring

/-- Mean-field coordinate free energy with one factor held fixed. -/
noncomputable def meanFieldCoordinateFreeEnergy
    (fixed : FiniteLaw α) (candidate target : FiniteLaw β) : ℝ :=
  finiteKL (fixed.product candidate) (fixed.product target)

/-- With full support, the mean-field coordinate objective reduces exactly to
KL of the varying factor. -/
theorem meanFieldCoordinateFreeEnergy_eq
    (fixed : FiniteLaw α) (candidate target : FiniteLaw β)
    (hfixed : ∀ x, 0 < fixed x) (htarget : ∀ y, 0 < target y) :
    meanFieldCoordinateFreeEnergy fixed candidate target =
      finiteKL candidate target := by
  rw [meanFieldCoordinateFreeEnergy,
    finiteKL_product fixed fixed candidate target hfixed htarget,
    finiteKL_self, zero_add]

/-- The target factor is the unique optimum of the supported mean-field
coordinate objective. -/
theorem meanFieldCoordinate_optimum_iff
    (fixed : FiniteLaw α) (candidate target : FiniteLaw β)
    (hfixed : ∀ x, 0 < fixed x) (htarget : ∀ y, 0 < target y) :
    meanFieldCoordinateFreeEnergy fixed candidate target = 0 ↔
      candidate = target := by
  rw [meanFieldCoordinateFreeEnergy_eq fixed candidate target hfixed htarget,
    finiteKL_eq_zero_iff]

/-! ## Fixed-sample Jensen bound -/

/-- Finite weighted Jensen inequality for positive importance weights.  A
product-law IWAE construction can instantiate `sampling` with its fixed-size
sample law; positivity prevents use of `Real.log 0 = 0`. -/
theorem expected_log_weight_le_log_expected_weight
    (sampling : FiniteLaw α) (weight : α → ℝ)
    (hweight : ∀ x, 0 < weight x) :
    ∑ x, sampling x * Real.log (weight x) ≤
      Real.log (∑ x, sampling x * weight x) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := Finset.univ) (w := fun x => sampling x) (p := weight)
    (fun x _ => sampling.nonneg x) sampling.sum_one
    (fun x _ => hweight x)
  simpa [smul_eq_mul, Function.comp_def] using h

/-- Independent product law for a fixed number of finite samples. -/
def iidProductLaw (base : FiniteLaw α) (sampleCount : ℕ) :
    FiniteLaw (Fin sampleCount → α) where
  mass sample := ∏ index, base (sample index)
  nonneg sample := Finset.prod_nonneg fun index _ =>
    base.nonneg (sample index)
  sum_one := by
    rw [← Fintype.prod_sum]
    simp [base.sum_one]

@[simp]
theorem iidProductLaw_mass
    (base : FiniteLaw α) (sampleCount : ℕ)
    (sample : Fin sampleCount → α) :
    iidProductLaw base sampleCount sample =
      ∏ index, base (sample index) :=
  rfl

/-- Arithmetic mean of importance weights in one fixed-size sample tuple. -/
noncomputable def sampleMeanWeight (sampleCount : ℕ) (weight : α → ℝ)
    (sample : Fin sampleCount → α) : ℝ :=
  (∑ index, weight (sample index)) / sampleCount

omit [Fintype α] in
/-- A positive sample count and pointwise positive weights make every sample
mean positive. -/
theorem sampleMeanWeight_pos
    (sampleCount : ℕ) [NeZero sampleCount]
    (weight : α → ℝ) (hweight : ∀ x, 0 < weight x)
    (sample : Fin sampleCount → α) :
    0 < sampleMeanWeight sampleCount weight sample := by
  have hcountNat : 0 < sampleCount := Nat.pos_of_ne_zero (NeZero.ne sampleCount)
  have hcountReal : 0 < (sampleCount : ℝ) := by
    exact_mod_cast hcountNat
  exact div_pos
    (Finset.sum_pos (fun index _ => hweight (sample index))
      Finset.univ_nonempty)
    hcountReal

/-- Fixed-sample IWAE Jensen component under the explicit IID product law.
This proves only the finite Jensen bound; identifying the expected sample mean
with model evidence requires a separate importance-ratio theorem. -/
theorem fixedSampleImportanceJensen
    (base : FiniteLaw α) (sampleCount : ℕ) [NeZero sampleCount]
    (weight : α → ℝ) (hweight : ∀ x, 0 < weight x) :
    ∑ sample, iidProductLaw base sampleCount sample *
        Real.log (sampleMeanWeight sampleCount weight sample) ≤
      Real.log (∑ sample, iidProductLaw base sampleCount sample *
        sampleMeanWeight sampleCount weight sample) :=
  expected_log_weight_le_log_expected_weight
    (iidProductLaw base sampleCount)
    (sampleMeanWeight sampleCount weight)
    (sampleMeanWeight_pos sampleCount weight hweight)

/-! ## Finite-channel data processing -/

/-- Swap the coordinates of a finite joint law. -/
def swapLaw (joint : FiniteLaw (α × β)) : FiniteLaw (β × α) where
  mass pair := joint (pair.2, pair.1)
  nonneg pair := joint.nonneg (pair.2, pair.1)
  sum_one := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simpa [Fintype.sum_prod_type] using joint.sum_one

/-- Totalized finite KL is invariant under coordinate swap. -/
theorem finiteKL_swap (actual reference : FiniteLaw (α × β)) :
    finiteKL (swapLaw actual) (swapLaw reference) =
      finiteKL actual reference := by
  unfold finiteKL
  simp only [swapLaw]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

/-- Reverse finite channel at positive predictive mass. -/
noncomputable def reverseKernel
    (prior : FiniteLaw α) (channel : FiniteKernel α β)
    (hpredictive : ∀ y, 0 < channel.predictive prior y) :
    FiniteKernel β α where
  mass y x := channel.posterior prior y (hpredictive y) x
  nonneg y x := (channel.posterior prior y (hpredictive y)).nonneg x
  sum_one y := (channel.posterior prior y (hpredictive y)).sum_one

/-- Prediction followed by the reverse channel is the swapped original joint. -/
theorem reverseKernel_joint
    (prior : FiniteLaw α) (channel : FiniteKernel α β)
    (hpredictive : ∀ y, 0 < channel.predictive prior y) :
    (reverseKernel prior channel hpredictive).joint
        (channel.predictive prior) = swapLaw (channel.joint prior) := by
  apply FiniteLaw.ext_mass
  funext pair
  change channel.predictive prior pair.1 *
      channel.posterior prior pair.1 (hpredictive pair.1) pair.2 =
    prior pair.2 * channel pair.2 pair.1
  rw [mul_comm]
  exact channel.posterior_mul_predictive prior pair.1
    (hpredictive pair.1) pair.2

/-- The conditional KL of a channel with itself is zero. -/
theorem conditionalKL_self
    (prior : FiniteLaw α) (channel : FiniteKernel α β) :
    conditionalKL prior channel channel = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  rw [finiteKL_self, mul_zero]

/-- A shared full-support channel preserves prior KL in the corresponding
joint laws. -/
theorem finiteKL_joint_sameKernel
    (actual reference : FiniteLaw α) (channel : FiniteKernel α β)
    (hreference : ∀ x, 0 < reference x)
    (hchannel : ∀ x y, 0 < channel x y) :
    finiteKL (channel.joint actual) (channel.joint reference) =
      finiteKL actual reference := by
  rw [finiteKL_joint_chain_rule actual reference channel channel hreference
      hchannel,
    conditionalKL_self, add_zero]

/-- Finite-channel KL data-processing inequality under explicit full support.
The assumptions justify both reverse kernels and every logarithmic chain rule;
no claim is made for extended divergence at a zero reference atom. -/
theorem finiteChannel_dataProcessing
    (actual reference : FiniteLaw α) (channel : FiniteKernel α β)
    [Nonempty α]
    (hactual : ∀ x, 0 < actual x)
    (hreference : ∀ x, 0 < reference x)
    (hchannel : ∀ x y, 0 < channel x y) :
    finiteKL (channel.predictive actual) (channel.predictive reference) ≤
      finiteKL actual reference := by
  have hactualPredictive : ∀ y, 0 < channel.predictive actual y := by
    intro y
    simp only [FiniteKernel.predictive_mass]
    exact Finset.sum_pos (fun x _ =>
      mul_pos (hactual x) (hchannel x y)) Finset.univ_nonempty
  have hreferencePredictive : ∀ y, 0 < channel.predictive reference y := by
    intro y
    simp only [FiniteKernel.predictive_mass]
    exact Finset.sum_pos (fun x _ =>
      mul_pos (hreference x) (hchannel x y)) Finset.univ_nonempty
  have hreverseReference : ∀ y x,
      0 < reverseKernel reference channel hreferencePredictive y x := by
    intro y x
    change 0 < reference x * channel x y /
      channel.predictive reference y
    exact div_pos (mul_pos (hreference x) (hchannel x y))
      (hreferencePredictive y)
  have hle := finiteKL_prior_le_joint
    (channel.predictive actual) (channel.predictive reference)
    (reverseKernel actual channel hactualPredictive)
    (reverseKernel reference channel hreferencePredictive)
    hreferencePredictive hreverseReference
  rw [reverseKernel_joint actual channel hactualPredictive,
    reverseKernel_joint reference channel hreferencePredictive,
    finiteKL_swap,
    finiteKL_joint_sameKernel actual reference channel hreference hchannel] at hle
  exact hle

/-! ### Deterministic channel boundaries -/

/-- The deterministic identity channel preserves finite KL exactly.  Its
off-diagonal zero entries show why the positive-channel theorem above does
not cover every normalized finite channel. -/
theorem finiteChannel_identity_preservesKL [DecidableEq α]
    (actual reference : FiniteLaw α) :
    finiteKL (FiniteKernel.identity.predictive actual)
        (FiniteKernel.identity.predictive reference) =
      finiteKL actual reference := by
  rw [FiniteKernel.predictive_identity, FiniteKernel.predictive_identity]

/-- Forgetting every input state sends every law to the same unit point mass.
This is a deterministic coarsening, rather than a positive-noise channel. -/
theorem constantChannel_predictive (law : FiniteLaw α) :
    (FiniteKernel.deterministic (fun _ : α => ())).predictive law =
      FiniteLaw.pointMass () := by
  apply FiniteLaw.ext_mass
  funext x
  cases x
  simp [FiniteKernel.predictive_mass, FiniteKernel.deterministic,
    FiniteLaw.pointMass, law.sum_one]

/-- Complete deterministic coarsening removes all divergence between its
output laws, even when the input laws differ. -/
theorem constantChannel_KL_zero (actual reference : FiniteLaw α) :
    finiteKL
        ((FiniteKernel.deterministic (fun _ : α => ())).predictive actual)
        ((FiniteKernel.deterministic (fun _ : α => ())).predictive reference) = 0 := by
  rw [constantChannel_predictive, constantChannel_predictive, finiteKL_self]

/-- Unequal normalized input laws give a strict deterministic-coarsening
comparison.  No extended-divergence claim is made at singular reference
atoms; this theorem states the repository's totalized finite convention. -/
theorem constantChannel_KL_strict (actual reference : FiniteLaw α)
    (hne : actual ≠ reference) :
    finiteKL
        ((FiniteKernel.deterministic (fun _ : α => ())).predictive actual)
        ((FiniteKernel.deterministic (fun _ : α => ())).predictive reference) <
      finiteKL actual reference := by
  rw [constantChannel_KL_zero]
  exact lt_of_le_of_ne (finiteKL_nonneg actual reference)
    (Ne.symm ((finiteKL_eq_zero_iff actual reference).not.mpr hne))

/-! ## Finite constrained maximum entropy -/

/-- One affine equality constraint on a finite law.  Its statistic has the
prescribed expectation `target`; normalization remains owned by `FiniteLaw`. -/
structure AffineMomentConstraint (α : Type*) where
  statistic : α → ℝ
  target : ℝ

/-- Exact feasibility for a finite list of affine moment constraints. -/
def SatisfiesMomentConstraints
    (law : FiniteLaw α) (constraints : List (AffineMomentConstraint α)) : Prop :=
  ∀ constraint ∈ constraints,
    expectation law constraint.statistic = constraint.target

/-- The signed affine Lagrange potential associated with a finite constraint
list.  Positive temperature scales this potential in the certificate below. -/
noncomputable def constraintPotential
    (constraints : List (AffineMomentConstraint α))
    (multipliers : Fin constraints.length → ℝ) (x : α) : ℝ :=
  ∑ index : Fin constraints.length,
    multipliers index *
      ((constraints.get index).statistic x - (constraints.get index).target)

/-- Independently checkable data for a finite constrained-entropy optimum.
The Gibbs law has full support, the reference is exactly uniform, its signed
potential is a finite affine combination of the listed constraint residuals,
the temperature is strictly positive, and the optimizer is feasible.  This
structure supplies a multiplier; it does not assert automatic dual attainment
from affine feasibility or a Slater condition. -/
structure ConstrainedEntropyCertificate (α : Type*) [Fintype α] [Nonempty α]
    where
  constraints : List (AffineMomentConstraint α)
  multipliers : Fin constraints.length → ℝ
  temperature : ℝ
  temperature_pos : 0 < temperature
  gibbs : GibbsCertificate α
  reference_eq_uniform : gibbs.reference = FiniteLaw.uniform
  potential_eq : ∀ x,
    gibbs.potential x =
      constraintPotential constraints multipliers x / temperature
  optimizer_feasible :
    SatisfiesMomentConstraints gibbs.optimizer constraints

/-- Zero temperature is outside the supplied finite Gibbs-certificate regime.
No division-by-zero convention is used to manufacture a boundary optimizer. -/
theorem zeroTemperature_not_certified [Nonempty α]
    (certificate : ConstrainedEntropyCertificate α) :
    certificate.temperature ≠ 0 :=
  ne_of_gt certificate.temperature_pos

/-- A supplied full-support finite-multiplier certificate exhibits a feasible
entropy maximizer and proves that it is unique.  This is a KKT/certificate
result: neither multiplier existence nor strong duality is inferred from
feasibility. -/
theorem constrainedEntropy_existsUnique_of_certificate [Nonempty α]
    (certificate : ConstrainedEntropyCertificate α) :
    SatisfiesMomentConstraints certificate.gibbs.optimizer
        certificate.constraints ∧
      ∀ candidate : FiniteLaw α,
        SatisfiesMomentConstraints candidate certificate.constraints →
          entropy candidate ≤ entropy certificate.gibbs.optimizer ∧
            (entropy candidate = entropy certificate.gibbs.optimizer ↔
              candidate = certificate.gibbs.optimizer) := by
  have hUniformPos :
      ∀ x, 0 < (FiniteLaw.uniform : FiniteLaw α) x := by
    intro x
    change 0 < ((Fintype.card α : ℝ)⁻¹)
    exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hUniformCrossEntropy :
      ∀ law : FiniteLaw α,
        crossEntropy law (FiniteLaw.uniform : FiniteLaw α) =
          -Real.log ((Fintype.card α : ℝ)⁻¹) := by
    intro law
    unfold crossEntropy FiniteLaw.uniform
    simp_rw [neg_mul]
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul, law.sum_one, one_mul]
  have hFeasiblePotentialZero :
      ∀ law : FiniteLaw α,
        SatisfiesMomentConstraints law certificate.constraints →
          expectation law certificate.gibbs.potential = 0 := by
    intro law hFeasible
    have hConstraintPotential :
        expectation law
            (constraintPotential certificate.constraints
              certificate.multipliers) = 0 := by
      unfold expectation constraintPotential
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro index _
      have hMoment := hFeasible
        (certificate.constraints.get index)
        (List.get_mem certificate.constraints index)
      simp only [expectation] at hMoment
      have hCentered :
          (∑ x, law x *
            ((certificate.constraints.get index).statistic x -
              (certificate.constraints.get index).target)) = 0 := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, law.sum_one,
          one_mul, hMoment, sub_self]
      calc
        (∑ x, law x *
            (certificate.multipliers index *
              ((certificate.constraints.get index).statistic x -
                (certificate.constraints.get index).target))) =
            certificate.multipliers index *
              ∑ x, law x *
                ((certificate.constraints.get index).statistic x -
                  (certificate.constraints.get index).target) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro x _
              ring
        _ = 0 := by rw [hCentered, mul_zero]
    unfold expectation at hConstraintPotential ⊢
    calc
      (∑ x, law x * certificate.gibbs.potential x) =
          ∑ x, (law x *
            constraintPotential certificate.constraints
              certificate.multipliers x) / certificate.temperature := by
            apply Finset.sum_congr rfl
            intro x _
            rw [certificate.potential_eq x]
            ring
      _ = (∑ x, law x *
          constraintPotential certificate.constraints
            certificate.multipliers x) / certificate.temperature := by
            rw [Finset.sum_div]
      _ = 0 := by rw [hConstraintPotential, zero_div]
  refine ⟨certificate.optimizer_feasible, ?_⟩
  intro candidate hCandidateFeasible
  have hCandidatePotential :=
    hFeasiblePotentialZero candidate hCandidateFeasible
  have hOptimizerPotential :=
    hFeasiblePotentialZero certificate.gibbs.optimizer
      certificate.optimizer_feasible
  have hCandidateBound :=
    dvObjective_le_logPartition certificate.gibbs candidate
  have hOptimizerValue := dvObjective_optimizer certificate.gibbs
  have hKLDominates :
      finiteKL certificate.gibbs.optimizer
          (FiniteLaw.uniform : FiniteLaw α) ≤
        finiteKL candidate (FiniteLaw.uniform : FiniteLaw α) := by
    rw [dvObjective, hCandidatePotential,
      certificate.reference_eq_uniform] at hCandidateBound
    rw [dvObjective, hOptimizerPotential,
      certificate.reference_eq_uniform] at hOptimizerValue
    linarith
  constructor
  · rw [finiteKL_eq_crossEntropy_sub_entropy candidate
        (FiniteLaw.uniform : FiniteLaw α) hUniformPos,
      finiteKL_eq_crossEntropy_sub_entropy certificate.gibbs.optimizer
        (FiniteLaw.uniform : FiniteLaw α) hUniformPos,
      hUniformCrossEntropy candidate,
      hUniformCrossEntropy certificate.gibbs.optimizer] at hKLDominates
    linarith
  · constructor
    · intro hEntropy
      have hKLEq :
          finiteKL candidate (FiniteLaw.uniform : FiniteLaw α) =
            finiteKL certificate.gibbs.optimizer
              (FiniteLaw.uniform : FiniteLaw α) := by
        rw [finiteKL_eq_crossEntropy_sub_entropy candidate
              (FiniteLaw.uniform : FiniteLaw α) hUniformPos,
          finiteKL_eq_crossEntropy_sub_entropy certificate.gibbs.optimizer
            (FiniteLaw.uniform : FiniteLaw α) hUniformPos,
          hUniformCrossEntropy candidate,
          hUniformCrossEntropy certificate.gibbs.optimizer,
          hEntropy]
      have hAttains :
          dvObjective certificate.gibbs candidate =
            certificate.gibbs.logPartition := by
        calc
          dvObjective certificate.gibbs candidate =
              -finiteKL candidate
                (FiniteLaw.uniform : FiniteLaw α) := by
                  simp [dvObjective, hCandidatePotential,
                    certificate.reference_eq_uniform]
          _ = -finiteKL certificate.gibbs.optimizer
                (FiniteLaw.uniform : FiniteLaw α) := by rw [hKLEq]
          _ = dvObjective certificate.gibbs
                certificate.gibbs.optimizer := by
                  simp [dvObjective, hOptimizerPotential,
                    certificate.reference_eq_uniform]
          _ = certificate.gibbs.logPartition :=
            dvObjective_optimizer certificate.gibbs
      exact (dvObjective_eq_logPartition_iff certificate.gibbs candidate).mp
        hAttains
    · rintro rfl
      rfl

/-! ### A checkable relative-interior `Fin 3` certificate -/

/-- First moment on the ordered three-state carrier. -/
def fin3FirstMoment : Fin 3 → ℝ := ![0, 1, 2]

/-- Second moment on the ordered three-state carrier. -/
def fin3SecondMoment : Fin 3 → ℝ := ![0, 1, 4]

/-- The uniform `Fin 3` law has first moment `1` and second moment `5 / 3`.
These two affine constraints give a concrete interior moment problem. -/
noncomputable def fin3InteriorMomentConstraints :
    List (AffineMomentConstraint (Fin 3)) :=
  [ { statistic := fin3FirstMoment, target := 1 },
    { statistic := fin3SecondMoment, target := 5 / 3 } ]

/-- Zero multipliers and unit positive temperature certify the full-support
uniform solution of the concrete two-moment `Fin 3` problem. -/
noncomputable def fin3InteriorMomentCertificate :
    ConstrainedEntropyCertificate (Fin 3) where
  constraints := fin3InteriorMomentConstraints
  multipliers _ := 0
  temperature := 1
  temperature_pos := by norm_num
  gibbs := uniformZeroPotentialGibbs
  reference_eq_uniform := rfl
  potential_eq x := by
    simp [uniformZeroPotentialGibbs, constraintPotential]
  optimizer_feasible := by
    intro constraint hConstraint
    simp only [fin3InteriorMomentConstraints, List.mem_cons,
      List.not_mem_nil, or_false] at hConstraint
    rcases hConstraint with rfl | rfl <;>
      norm_num [expectation, uniformZeroPotentialGibbs, FiniteLaw.uniform,
        fin3FirstMoment, fin3SecondMoment, Fin.sum_univ_succ]

/-- The explicit `Fin 3` optimizer is strictly positive, feasible, and the
unique maximum-entropy law among all laws satisfying both moments. -/
theorem fin3InteriorMoment_uniqueEntropyMaximizer :
    (∀ x, 0 < fin3InteriorMomentCertificate.gibbs.optimizer x) ∧
      SatisfiesMomentConstraints
        fin3InteriorMomentCertificate.gibbs.optimizer
        fin3InteriorMomentConstraints ∧
      ∀ candidate : FiniteLaw (Fin 3),
        SatisfiesMomentConstraints candidate fin3InteriorMomentConstraints →
          entropy candidate ≤
              entropy fin3InteriorMomentCertificate.gibbs.optimizer ∧
            (entropy candidate =
                entropy fin3InteriorMomentCertificate.gibbs.optimizer ↔
              candidate = fin3InteriorMomentCertificate.gibbs.optimizer) := by
  refine ⟨fin3InteriorMomentCertificate.gibbs.optimizer_pos, ?_⟩
  exact constrainedEntropy_existsUnique_of_certificate
    fin3InteriorMomentCertificate

/-! ### Boundary support without a full-support Gibbs form -/

/-- Requiring all mass at state zero is an affine boundary constraint. -/
def fin3BoundaryConstraint : AffineMomentConstraint (Fin 3) where
  statistic := ![1, 0, 0]
  target := 1

def fin3BoundaryConstraints : List (AffineMomentConstraint (Fin 3)) :=
  [fin3BoundaryConstraint]

/-- The boundary constraint forces the point mass at zero.  This theorem uses
the restricted feasible support directly and makes no finite-multiplier or
full-support Gibbs assertion. -/
theorem fin3Boundary_feasible_iff_pointMassZero (law : FiniteLaw (Fin 3)) :
    SatisfiesMomentConstraints law fin3BoundaryConstraints ↔
      law = FiniteLaw.pointMass (0 : Fin 3) := by
  constructor
  · intro hFeasible
    have hMoment := hFeasible fin3BoundaryConstraint (by
      simp [fin3BoundaryConstraints])
    norm_num [expectation, fin3BoundaryConstraint,
      Fin.sum_univ_succ] at hMoment
    have hSum := law.sum_one
    norm_num [Fin.sum_univ_succ] at hSum
    have hOne : law (1 : Fin 3) = 0 := by
      linarith [law.nonneg (1 : Fin 3), law.nonneg (2 : Fin 3)]
    have hTwo : law (2 : Fin 3) = 0 := by
      linarith [law.nonneg (1 : Fin 3), law.nonneg (2 : Fin 3)]
    apply FiniteLaw.ext_mass
    funext x
    fin_cases x
    · simp [FiniteLaw.pointMass, hMoment]
    · simp [FiniteLaw.pointMass, hOne]
    · simp [FiniteLaw.pointMass, hTwo]
  · rintro rfl
    intro constraint hConstraint
    simp only [fin3BoundaryConstraints, List.mem_singleton] at hConstraint
    subst constraint
    norm_num [expectation, fin3BoundaryConstraint, FiniteLaw.pointMass,
      Fin.sum_univ_succ]

/-- The support-forcing point mass is the unique feasible entropy maximizer.
This is the boundary result; it is intentionally separate from the positive-
temperature full-support certificate theorem. -/
theorem fin3Boundary_uniqueEntropyMaximizer :
    SatisfiesMomentConstraints (FiniteLaw.pointMass (0 : Fin 3))
        fin3BoundaryConstraints ∧
      ∀ candidate : FiniteLaw (Fin 3),
        SatisfiesMomentConstraints candidate fin3BoundaryConstraints →
          entropy candidate ≤ entropy (FiniteLaw.pointMass (0 : Fin 3)) ∧
            (entropy candidate = entropy (FiniteLaw.pointMass (0 : Fin 3)) ↔
              candidate = FiniteLaw.pointMass (0 : Fin 3)) := by
  constructor
  · exact (fin3Boundary_feasible_iff_pointMassZero
      (FiniteLaw.pointMass (0 : Fin 3))).2 rfl
  · intro candidate hFeasible
    have hCandidate :=
      (fin3Boundary_feasible_iff_pointMassZero candidate).1 hFeasible
    subst candidate
    exact ⟨le_rfl, ⟨fun _ => rfl, fun _ => rfl⟩⟩

/-! ### Infeasible and redundant constraints -/

/-- An impossible affine constraint: a probability law cannot place mass two
on one atom. -/
def fin3InfeasibleConstraint : AffineMomentConstraint (Fin 3) where
  statistic := ![1, 0, 0]
  target := 2

def fin3InfeasibleConstraints : List (AffineMomentConstraint (Fin 3)) :=
  [fin3InfeasibleConstraint]

/-- Infeasibility is discharged before any multiplier, entropy, or duality
claim is considered. -/
theorem fin3Infeasible_no_feasibleLaw :
    ¬ ∃ law : FiniteLaw (Fin 3),
      SatisfiesMomentConstraints law fin3InfeasibleConstraints := by
  rintro ⟨law, hFeasible⟩
  have hMoment := hFeasible fin3InfeasibleConstraint (by
    simp [fin3InfeasibleConstraints])
  norm_num [expectation, fin3InfeasibleConstraint,
    Fin.sum_univ_succ] at hMoment
  linarith [law.mass_le_one (0 : Fin 3)]

/-- The first-moment-equals-one constraint, named so duplication is visible. -/
def fin3MeanOneConstraint : AffineMomentConstraint (Fin 3) where
  statistic := fin3FirstMoment
  target := 1

/-- A finite list containing the same affine equality twice. -/
def fin3RedundantConstraints : List (AffineMomentConstraint (Fin 3)) :=
  [fin3MeanOneConstraint, fin3MeanOneConstraint]

/-- Duplicating an affine moment equality does not change the feasible set. -/
theorem fin3Redundant_feasible_iff (law : FiniteLaw (Fin 3)) :
    SatisfiesMomentConstraints law fin3RedundantConstraints ↔
      expectation law fin3FirstMoment = 1 := by
  simp [SatisfiesMomentConstraints, fin3RedundantConstraints,
    fin3MeanOneConstraint]

/-! ## Rate--distortion weak duality -/

/-- Expected distortion under a finite source--code joint law. -/
def expectedDistortion
    (joint : FiniteLaw (α × β)) (distortion : α → β → ℝ) : ℝ :=
  ∑ pair, joint pair * distortion pair.1 pair.2

/-- Finite rate--distortion Lagrangian. -/
noncomputable def rateDistortionLagrangian
    (joint : FiniteLaw (α × β)) (distortion : α → β → ℝ)
    (multiplier : ℝ) : ℝ :=
  mutualInformation joint + multiplier * expectedDistortion joint distortion

/-- Weak duality for any separately certified rate and distortion lower
bounds.  Optimizer existence is intentionally not asserted. -/
theorem rateDistortion_weak_duality
    (joint : FiniteLaw (α × β)) (distortion : α → β → ℝ)
    (multiplier rateLower distortionLower : ℝ)
    (hmultiplier : 0 ≤ multiplier)
    (hrate : rateLower ≤ mutualInformation joint)
    (hdistortion : distortionLower ≤ expectedDistortion joint distortion) :
    rateLower + multiplier * distortionLower ≤
      rateDistortionLagrangian joint distortion multiplier := by
  unfold rateDistortionLagrangian
  exact add_le_add hrate (mul_le_mul_of_nonneg_left hdistortion hmultiplier)

/-! ### Actual finite rate--distortion optimization -/

/-- Relative support, including shared zero atoms, suffices for the finite
logarithmic KL identity. -/
theorem finiteKL_eq_crossEntropy_sub_entropy_of_relativeSupport
    (p q : FiniteLaw α) (hsupport : ∀ x, p x ≠ 0 → 0 < q x) :
    finiteKL p q = crossEntropy p q - entropy p := by
  have hpoint : ∀ x,
      q x * klFun (p x / q x) =
        (-p x * Real.log (q x) - Real.negMulLog (p x)) + (q x - p x) := by
    intro x
    by_cases hp : p x = 0
    · simp [hp, klFun_zero]
    · exact weighted_klFun_eq_log_score (hsupport x hp)
  simp_rw [finiteKL, hpoint]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hnorm : (∑ x : α, (q x - p x)) = 0 := by
    rw [Finset.sum_sub_distrib, q.sum_one, p.sum_one, sub_self]
  rw [hnorm, add_zero]
  rfl

/-- Joint support is contained in the support of the product marginals. -/
theorem joint_supported_by_productMarginals (joint : FiniteLaw (α × β)) :
    ∀ xy, joint xy ≠ 0 →
      0 < (joint.fstMarginal.product joint.sndMarginal) xy := by
  classical
  rintro ⟨x, y⟩ hmass
  have hpos : 0 < joint (x, y) :=
    lt_of_le_of_ne (joint.nonneg (x, y)) (Ne.symm hmass)
  have hfst : 0 < joint.fstMarginal x := by
    change 0 < ∑ z : β, joint (x, z)
    exact lt_of_lt_of_le hpos
      (Finset.single_le_sum (fun z _ => joint.nonneg (x, z)) (Finset.mem_univ y))
  have hsnd : 0 < joint.sndMarginal y := by
    change 0 < ∑ z : α, joint (z, y)
    exact lt_of_lt_of_le hpos
      (Finset.single_le_sum (fun z _ => joint.nonneg (z, y)) (Finset.mem_univ x))
  exact mul_pos hfst hsnd

/-- The entropy expression for finite mutual information is valid even at
unused marginal states.  Zero joint atoms remove the corresponding log
terms before any logarithmic product identity is invoked. -/
theorem mutualInformation_eq_entropy_marginals_without_support
    (joint : FiniteLaw (α × β)) :
    mutualInformation joint =
      entropy joint.fstMarginal + entropy joint.sndMarginal - entropy joint := by
  have hlog : ∀ xy : α × β,
      -joint xy * Real.log ((joint.fstMarginal.product joint.sndMarginal) xy) =
        -joint xy * Real.log (joint.fstMarginal xy.1) +
          -joint xy * Real.log (joint.sndMarginal xy.2) := by
    intro xy
    by_cases hmass : joint xy = 0
    · simp [hmass]
    · have hproduct := joint_supported_by_productMarginals joint xy hmass
      have hfst : joint.fstMarginal xy.1 ≠ 0 := by
        intro hzero
        change 0 < joint.fstMarginal xy.1 * joint.sndMarginal xy.2 at hproduct
        simp [hzero] at hproduct
      have hsnd : joint.sndMarginal xy.2 ≠ 0 := by
        intro hzero
        change 0 < joint.fstMarginal xy.1 * joint.sndMarginal xy.2 at hproduct
        simp [hzero] at hproduct
      change -joint xy * Real.log
        (joint.fstMarginal xy.1 * joint.sndMarginal xy.2) = _
      rw [Real.log_mul hfst hsnd, mul_add]
  have hcross :
      crossEntropy joint (joint.fstMarginal.product joint.sndMarginal) =
        entropy joint.fstMarginal + entropy joint.sndMarginal := by
    simp only [crossEntropy, hlog, Finset.sum_add_distrib,
      entropy, Fintype.sum_prod_type]
    congr 1
    · simp [Real.negMulLog_eq_neg, FiniteLaw.fstMarginal,
        neg_mul, ← Finset.sum_mul, Finset.sum_neg_distrib]
    · rw [Finset.sum_comm]
      simp [Real.negMulLog_eq_neg, FiniteLaw.sndMarginal,
        neg_mul, ← Finset.sum_mul, Finset.sum_neg_distrib]
  rw [mutualInformation,
    finiteKL_eq_crossEntropy_sub_entropy_of_relativeSupport _ _
      (joint_supported_by_productMarginals joint), hcross]

/-- A fixed-source joint is feasible exactly when its distortion respects the
budget.  This predicate imposes constraints, not an optimizer certificate. -/
def RateDistortionFeasible (source : FiniteLaw α) (distortion : α → β → ℝ)
    (budget : ℝ) (joint : FiniteLaw (α × β)) : Prop :=
  joint.fstMarginal = source ∧ expectedDistortion joint distortion ≤ budget

/-- Coordinate realization of the same feasible set on the existing finite
law's mass function.  No second probability carrier is introduced. -/
def rateDistortionFeasibleMasses (source : FiniteLaw α)
    (distortion : α → β → ℝ) (budget : ℝ) : Set (α × β → ℝ) :=
  {weights | (∀ xy, 0 ≤ weights xy) ∧
    (∀ x, ∑ y : β, weights (x, y) = source x) ∧
    (∑ xy : α × β, weights xy * distortion xy.1 xy.2) ≤ budget}

/-- The entropy-form information objective is continuous on all mass
coordinates, including boundary atoms. -/
noncomputable def mutualInformationOfMasses (weights : α × β → ℝ) : ℝ :=
  (∑ x : α, Real.negMulLog (∑ y : β, weights (x, y))) +
    (∑ y : β, Real.negMulLog (∑ x : α, weights (x, y))) -
      ∑ xy : α × β, Real.negMulLog (weights xy)

theorem continuous_mutualInformationOfMasses :
    Continuous (mutualInformationOfMasses : (α × β → ℝ) → ℝ) := by
  unfold mutualInformationOfMasses
  fun_prop

theorem mutualInformationOfMasses_eq (joint : FiniteLaw (α × β)) :
    mutualInformationOfMasses joint.mass = mutualInformation joint := by
  rw [mutualInformation_eq_entropy_marginals_without_support]
  rfl

/-- The coordinate constraints form a closed set. -/
theorem isClosed_rateDistortionFeasibleMasses (source : FiniteLaw α)
    (distortion : α → β → ℝ) (budget : ℝ) :
    IsClosed (rateDistortionFeasibleMasses source distortion budget) := by
  unfold rateDistortionFeasibleMasses
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_iInter fun xy => ?_).inter
    ((isClosed_iInter fun x => ?_).inter ?_)
  · exact isClosed_le continuous_const (continuous_apply xy)
  · exact isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_le (by fun_prop) continuous_const

/-- Every feasible coordinate is a normalized finite law. -/
def rateDistortionLawOfMasses (source : FiniteLaw α)
    (distortion : α → β → ℝ) (budget : ℝ) (weights : α × β → ℝ)
    (hweights : weights ∈ rateDistortionFeasibleMasses source distortion budget) :
    FiniteLaw (α × β) where
  mass := weights
  nonneg := hweights.1
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [hweights.2.1]
    exact source.sum_one

theorem rateDistortionLawOfMasses_feasible (source : FiniteLaw α)
    (distortion : α → β → ℝ) (budget : ℝ) (weights : α × β → ℝ)
    (hweights : weights ∈ rateDistortionFeasibleMasses source distortion budget) :
    RateDistortionFeasible source distortion budget
      (rateDistortionLawOfMasses source distortion budget weights hweights) := by
  refine ⟨?_, hweights.2.2⟩
  apply FiniteLaw.ext_mass
  funext x
  exact hweights.2.1 x

theorem rateDistortionFeasible_mass_mem (source : FiniteLaw α)
    (distortion : α → β → ℝ) (budget : ℝ) (joint : FiniteLaw (α × β))
    (hjoint : RateDistortionFeasible source distortion budget joint) :
    joint.mass ∈ rateDistortionFeasibleMasses source distortion budget := by
  refine ⟨joint.nonneg, ?_, hjoint.2⟩
  intro x
  exact congrArg (fun law : FiniteLaw α => law x) hjoint.1

/-- Fixed source mass and nonnegativity bound each coordinate by one, so the
closed feasible set is compact even on faces with zero atoms. -/
theorem isCompact_rateDistortionFeasibleMasses (source : FiniteLaw α)
    (distortion : α → β → ℝ) (budget : ℝ) :
    IsCompact (rateDistortionFeasibleMasses source distortion budget) := by
  classical
  apply (isCompact_Icc : IsCompact
    (Set.Icc (fun _ : α × β => (0 : ℝ)) (fun _ => (1 : ℝ)))).of_isClosed_subset
    (isClosed_rateDistortionFeasibleMasses source distortion budget)
  intro weights hweights
  refine ⟨hweights.1, ?_⟩
  rintro ⟨x, y⟩
  calc
    weights (x, y) ≤ ∑ z : β, weights (x, z) :=
      Finset.single_le_sum (fun z _ => hweights.1 (x, z)) (Finset.mem_univ y)
    _ = source x := hweights.2.1 x
    _ ≤ 1 := source.mass_le_one x

/-- Every nonempty finite fixed-source distortion problem has an attained
information minimum.  Existence follows from compactness and continuity,
without a supplied optimizer, multiplier, or full-support certificate. -/
theorem rateDistortion_exists_minimizer (source : FiniteLaw α)
    (distortion : α → β → ℝ) (budget : ℝ)
    (hfeasible : ∃ joint, RateDistortionFeasible source distortion budget joint) :
    ∃ optimizer : FiniteLaw (α × β),
      RateDistortionFeasible source distortion budget optimizer ∧
        ∀ candidate : FiniteLaw (α × β),
          RateDistortionFeasible source distortion budget candidate →
            mutualInformation optimizer ≤ mutualInformation candidate := by
  rcases hfeasible with ⟨witness, hwitness⟩
  have hnonempty : (rateDistortionFeasibleMasses source distortion budget).Nonempty :=
    ⟨witness.mass, rateDistortionFeasible_mass_mem source distortion budget witness hwitness⟩
  obtain ⟨weights, hweights, hminimum⟩ :=
    (isCompact_rateDistortionFeasibleMasses source distortion budget).exists_isMinOn
      hnonempty continuous_mutualInformationOfMasses.continuousOn
  let optimizer := rateDistortionLawOfMasses source distortion budget weights hweights
  refine ⟨optimizer,
    rateDistortionLawOfMasses_feasible source distortion budget weights hweights, ?_⟩
  intro candidate hcandidate
  have h := hminimum (rateDistortionFeasible_mass_mem source distortion budget
    candidate hcandidate)
  change mutualInformationOfMasses optimizer.mass ≤
    mutualInformationOfMasses candidate.mass at h
  simpa only [mutualInformationOfMasses_eq] using h

/-- The Lagrangian dual value is an infimum over every joint with the fixed
source marginal.  The distortion constraint enters through its multiplier;
no component lower bound or minimizing law is assumed. -/
noncomputable def rateDistortionDualValue (source : FiniteLaw α)
    (distortion : α → β → ℝ) (budget multiplier : ℝ) : ℝ :=
  sInf {value | ∃ joint : FiniteLaw (α × β), joint.fstMarginal = source ∧
    value = rateDistortionLagrangian joint distortion multiplier - multiplier * budget}

theorem expectedDistortion_nonneg (joint : FiniteLaw (α × β))
    (distortion : α → β → ℝ) (hdistortion : ∀ x y, 0 ≤ distortion x y) :
    0 ≤ expectedDistortion joint distortion :=
  Finset.sum_nonneg fun xy _ => mul_nonneg (joint.nonneg xy)
    (hdistortion xy.1 xy.2)

theorem rateDistortionDual_bddBelow (source : FiniteLaw α)
    (distortion : α → β → ℝ) (budget multiplier : ℝ)
    (hdistortion : ∀ x y, 0 ≤ distortion x y) (hmultiplier : 0 ≤ multiplier) :
    BddBelow {value | ∃ joint : FiniteLaw (α × β), joint.fstMarginal = source ∧
      value = rateDistortionLagrangian joint distortion multiplier - multiplier * budget} := by
  refine ⟨-multiplier * budget, ?_⟩
  rintro value ⟨joint, _, rfl⟩
  unfold rateDistortionLagrangian
  have hMI := mutualInformation_nonneg joint
  have hdist := mul_nonneg hmultiplier (expectedDistortion_nonneg joint distortion hdistortion)
  linarith

/-- Genuine weak duality: the infimum-derived dual value is a lower bound on
the information of every distortion-feasible fixed-source joint. -/
theorem rateDistortionDual_le_feasible_information (source : FiniteLaw α)
    (distortion : α → β → ℝ) (budget multiplier : ℝ)
    (hdistortion : ∀ x y, 0 ≤ distortion x y) (hmultiplier : 0 ≤ multiplier)
    (joint : FiniteLaw (α × β))
    (hjoint : RateDistortionFeasible source distortion budget joint) :
    rateDistortionDualValue source distortion budget multiplier ≤ mutualInformation joint := by
  have hbound := rateDistortionDual_bddBelow source distortion budget multiplier
    hdistortion hmultiplier
  calc
    rateDistortionDualValue source distortion budget multiplier ≤
        rateDistortionLagrangian joint distortion multiplier - multiplier * budget :=
      csInf_le hbound ⟨joint, hjoint.1, rfl⟩
    _ ≤ mutualInformation joint := by
      unfold rateDistortionLagrangian
      have h := mul_le_mul_of_nonneg_left hjoint.2 hmultiplier
      linarith

/-- Zero multiplier gives dual value zero, witnessed by any independent
source--code law.  This remains a dual statement even at infeasible budgets. -/
theorem rateDistortionDual_zeroMultiplier [Nonempty β] (source : FiniteLaw α)
    (distortion : α → β → ℝ) (budget : ℝ) :
    rateDistortionDualValue source distortion budget 0 = 0 := by
  classical
  let witness := source.product (FiniteLaw.pointMass (Classical.arbitrary β))
  have hsource : witness.fstMarginal = source := FiniteLaw.product_fstMarginal _ _
  have hwitness : rateDistortionLagrangian witness distortion 0 - 0 * budget = 0 := by
    simp [witness, rateDistortionLagrangian, mutualInformation_product_eq_zero]
  have hbounded : BddBelow {value | ∃ joint : FiniteLaw (α × β),
      joint.fstMarginal = source ∧
        value = rateDistortionLagrangian joint distortion 0 - 0 * budget} := by
    refine ⟨0, ?_⟩
    rintro value ⟨joint, _, rfl⟩
    simpa [rateDistortionLagrangian] using mutualInformation_nonneg joint
  apply le_antisymm
  · change sInf _ ≤ 0
    apply csInf_le hbounded
    exact ⟨witness, hsource, hwitness.symm⟩
  · change 0 ≤ sInf _
    refine le_csInf ?_ ?_
    · exact ⟨0, witness, hsource, hwitness.symm⟩
    · rintro value ⟨joint, _, rfl⟩
      simpa [rateDistortionLagrangian] using mutualInformation_nonneg joint

/-- A negative budget cannot be met by a nonnegative distortion. -/
theorem rateDistortion_infeasible_of_negativeBudget (source : FiniteLaw α)
    (distortion : α → β → ℝ) (budget : ℝ)
    (hdistortion : ∀ x y, 0 ≤ distortion x y) (hbudget : budget < 0) :
    ¬ ∃ joint, RateDistortionFeasible source distortion budget joint := by
  rintro ⟨joint, hjoint⟩
  have hnonneg := expectedDistortion_nonneg joint distortion hdistortion
  linarith [hjoint.2]

/-! ### Boolean Hamming-distortion witnesses -/

/-- Unit Hamming distortion on a Boolean source and reproduction alphabet. -/
def boolHammingDistortion (source code : Bool) : ℝ := if source = code then 0 else 1

theorem boolHammingDistortion_nonneg (source code : Bool) :
    0 ≤ boolHammingDistortion source code := by
  unfold boolHammingDistortion
  split <;> norm_num

/-- Every independent reproduction of a fair Boolean source has distortion
one half, regardless of the reproduction law. -/
theorem boolIndependent_distortion (code : FiniteLaw Bool) :
    expectedDistortion ((FiniteLaw.uniform : FiniteLaw Bool).product code)
      boolHammingDistortion = 1 / 2 := by
  have hsum : code false + code true = 1 := by
    have h := code.sum_one
    rw [Fintype.sum_bool] at h
    linarith
  simp [expectedDistortion, FiniteLaw.product, boolHammingDistortion,
    FiniteLaw.uniform, Fintype.sum_prod_type]
  linarith

/-- Above the independent-reproduction threshold, every independent code law
is a genuine information minimizer. -/
theorem boolIndependent_minimizer (budget : ℝ) (hbudget : (1 : ℝ) / 2 ≤ budget)
    (code : FiniteLaw Bool) :
    RateDistortionFeasible FiniteLaw.uniform boolHammingDistortion budget
        (FiniteLaw.uniform.product code) ∧
      ∀ candidate : FiniteLaw (Bool × Bool),
        RateDistortionFeasible FiniteLaw.uniform boolHammingDistortion budget candidate →
          mutualInformation ((FiniteLaw.uniform : FiniteLaw Bool).product code) ≤
            mutualInformation candidate := by
  refine ⟨⟨FiniteLaw.product_fstMarginal _ _, ?_⟩, ?_⟩
  · rw [boolIndependent_distortion]
    exact hbudget
  · intro candidate _
    rw [mutualInformation_product_eq_zero]
    exact mutualInformation_nonneg candidate

/-- At budget one half the information minimizer is not unique: constant
false and constant true reproductions have distinct joint laws. -/
theorem boolHalfBudget_distinct_minimizers :
    ∃ left right : FiniteLaw (Bool × Bool), left ≠ right ∧
      (RateDistortionFeasible FiniteLaw.uniform boolHammingDistortion (1 / 2) left ∧
        ∀ candidate, RateDistortionFeasible FiniteLaw.uniform boolHammingDistortion
          (1 / 2) candidate → mutualInformation left ≤ mutualInformation candidate) ∧
      (RateDistortionFeasible FiniteLaw.uniform boolHammingDistortion (1 / 2) right ∧
        ∀ candidate, RateDistortionFeasible FiniteLaw.uniform boolHammingDistortion
          (1 / 2) candidate → mutualInformation right ≤ mutualInformation candidate) := by
  refine ⟨FiniteLaw.uniform.product (FiniteLaw.pointMass false),
    FiniteLaw.uniform.product (FiniteLaw.pointMass true), ?_,
    boolIndependent_minimizer _ le_rfl _, boolIndependent_minimizer _ le_rfl _⟩
  intro heq
  have hatom := congrArg (fun joint : FiniteLaw (Bool × Bool) => joint (false, false)) heq
  norm_num [FiniteLaw.product, FiniteLaw.uniform, FiniteLaw.pointMass] at hatom

/-- A nondegenerate binary-symmetric joint: fair source and code marginals,
with crossover probability one quarter. -/
noncomputable def boolQuarterDistortionJoint : FiniteLaw (Bool × Bool) where
  mass xy := if xy.1 = xy.2 then 3 / 8 else 1 / 8
  nonneg xy := by split <;> norm_num
  sum_one := by
    simp [Fintype.sum_prod_type]
    norm_num

theorem boolQuarterDistortionJoint_fstMarginal :
    boolQuarterDistortionJoint.fstMarginal = FiniteLaw.uniform := by
  apply FiniteLaw.ext_mass
  funext x
  cases x <;> norm_num [FiniteLaw.fstMarginal, boolQuarterDistortionJoint,
    FiniteLaw.uniform, Fintype.sum_bool]

theorem boolQuarterDistortionJoint_feasible :
    RateDistortionFeasible FiniteLaw.uniform boolHammingDistortion (1 / 4)
      boolQuarterDistortionJoint := by
  refine ⟨boolQuarterDistortionJoint_fstMarginal, ?_⟩
  norm_num [expectedDistortion, boolQuarterDistortionJoint, boolHammingDistortion,
    Fintype.sum_prod_type, Fintype.sum_bool]

/-- Below one-half distortion, every feasible fair-source joint has strictly
positive information.  A zero-information joint would be independent and
therefore have distortion one half. -/
theorem boolFeasible_information_pos (budget : ℝ) (hbudget : budget < (1 : ℝ) / 2)
    (joint : FiniteLaw (Bool × Bool))
    (hjoint : RateDistortionFeasible FiniteLaw.uniform boolHammingDistortion budget joint) :
    0 < mutualInformation joint := by
  by_contra hpositive
  have hzero : mutualInformation joint = 0 :=
    le_antisymm (le_of_not_gt hpositive) (mutualInformation_nonneg joint)
  have hindependent := (mutualInformation_eq_zero_iff joint).mp hzero
  have hdistortion : expectedDistortion joint boolHammingDistortion = 1 / 2 := by
    rw [hindependent, hjoint.1]
    exact boolIndependent_distortion joint.sndMarginal
  linarith [hjoint.2]

/-- An informative interior-budget problem has an attained, strictly
positive information optimum.  Its existence is the compactness theorem,
not a declaration that the explicit crossover witness is optimal. -/
theorem boolQuarterBudget_exists_positive_minimizer :
    ∃ optimizer : FiniteLaw (Bool × Bool),
      RateDistortionFeasible FiniteLaw.uniform boolHammingDistortion (1 / 4) optimizer ∧
        0 < mutualInformation optimizer ∧
          ∀ candidate, RateDistortionFeasible FiniteLaw.uniform boolHammingDistortion
            (1 / 4) candidate → mutualInformation optimizer ≤ mutualInformation candidate := by
  obtain ⟨optimizer, hfeasible, hminimum⟩ := rateDistortion_exists_minimizer
    (FiniteLaw.uniform : FiniteLaw Bool) boolHammingDistortion (1 / 4)
      ⟨boolQuarterDistortionJoint, boolQuarterDistortionJoint_feasible⟩
  exact ⟨optimizer, hfeasible,
    boolFeasible_information_pos _ (by norm_num) optimizer hfeasible, hminimum⟩

/-- Perfect reproduction of a fair Boolean source. -/
noncomputable def boolZeroDistortionJoint : FiniteLaw (Bool × Bool) where
  mass xy := if xy.1 = xy.2 then 1 / 2 else 0
  nonneg xy := by split <;> norm_num
  sum_one := by simp [Fintype.sum_prod_type]

theorem boolZeroDistortionJoint_feasible :
    RateDistortionFeasible FiniteLaw.uniform boolHammingDistortion 0
      boolZeroDistortionJoint := by
  refine ⟨?_, ?_⟩
  · apply FiniteLaw.ext_mass
    funext x
    cases x <;> norm_num [FiniteLaw.fstMarginal, boolZeroDistortionJoint,
      FiniteLaw.uniform, Fintype.sum_bool]
  · norm_num [expectedDistortion, boolZeroDistortionJoint, boolHammingDistortion,
      Fintype.sum_prod_type, Fintype.sum_bool]

/-- Zero budget forces zero mass on both mismatched atoms, so the fair-source
perfect-reproduction law is the unique feasible law and hence the unique
minimizer.  Uniqueness is derived from constraints rather than asserted. -/
theorem boolZeroBudget_unique_feasible (joint : FiniteLaw (Bool × Bool))
    (hjoint : RateDistortionFeasible FiniteLaw.uniform boolHammingDistortion 0 joint) :
    joint = boolZeroDistortionJoint := by
  have hoffdiag : joint (true, false) + joint (false, true) ≤ 0 := by
    simpa [expectedDistortion, boolHammingDistortion, Fintype.sum_prod_type]
      using hjoint.2
  have htf : joint (true, false) = 0 := by
    linarith [joint.nonneg (true, false), joint.nonneg (false, true)]
  have hft : joint (false, true) = 0 := by
    linarith [joint.nonneg (true, false), joint.nonneg (false, true)]
  have htrue := congrArg (fun law : FiniteLaw Bool => law true) hjoint.1
  have hfalse := congrArg (fun law : FiniteLaw Bool => law false) hjoint.1
  have htt : joint (true, true) = 1 / 2 := by
    simpa [FiniteLaw.fstMarginal, FiniteLaw.uniform, htf] using htrue
  have hff : joint (false, false) = 1 / 2 := by
    simpa [FiniteLaw.fstMarginal, FiniteLaw.uniform, hft] using hfalse
  apply FiniteLaw.ext_mass
  funext xy
  rcases xy with ⟨x, y⟩
  cases x <;> cases y <;> simp [boolZeroDistortionJoint, htf, hft, htt, hff]

/-! ## Gibbs maximum entropy under a mean-energy constraint -/

/-- Unnormalized partition function `Z(β) = ∑ exp(-β E)`. -/
noncomputable def energyPartition (E : α → ℝ) (β : ℝ) : ℝ :=
  ∑ x, Real.exp (-β * E x)

/-- The energy partition function is strictly positive. -/
theorem energyPartition_pos [Nonempty α] (E : α → ℝ) (β : ℝ) :
    0 < energyPartition E β :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- The Gibbs law `p_β(x) = exp(-β E x) / Z(β)`. -/
noncomputable def energyGibbsLaw [Nonempty α] (E : α → ℝ) (β : ℝ) :
    FiniteLaw α where
  mass x := Real.exp (-β * E x) / energyPartition E β
  nonneg x := div_nonneg (Real.exp_pos _).le (energyPartition_pos E β).le
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self (energyPartition_pos E β).ne'

/-- Every atom of the Gibbs law is positive. -/
theorem energyGibbsLaw_pos [Nonempty α] (E : α → ℝ) (β : ℝ) (x : α) :
    0 < energyGibbsLaw E β x :=
  div_pos (Real.exp_pos _) (energyPartition_pos E β)

/-- Entropy decomposition against the Gibbs law:
`H(q) = β⟨E⟩_q + log Z - KL(q ‖ p_β)`. -/
theorem entropy_eq_energy_add_logPartition_sub_kl [Nonempty α]
    (E : α → ℝ) (β : ℝ) (q : FiniteLaw α) :
    entropy q = β * expectation q E + Real.log (energyPartition E β) -
      finiteKL q (energyGibbsLaw E β) := by
  rw [finiteKL_eq_crossEntropy_sub_entropy q _ (energyGibbsLaw_pos E β)]
  have hlog : ∀ x, -(q x) * Real.log (energyGibbsLaw E β x) =
      q x * (β * E x) + q x * Real.log (energyPartition E β) := by
    intro x
    change -(q x) * Real.log (Real.exp (-β * E x) / energyPartition E β) = _
    rw [Real.log_div (Real.exp_pos _).ne' (energyPartition_pos E β).ne',
      Real.log_exp]
    ring
  have hce : crossEntropy q (energyGibbsLaw E β) =
      β * expectation q E + Real.log (energyPartition E β) := by
    unfold crossEntropy expectation
    rw [Finset.sum_congr rfl fun x _ => hlog x, Finset.sum_add_distrib,
      ← Finset.sum_mul, q.sum_one, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hce]
  ring

/-- Gibbs maximum entropy: among all finite laws with the same mean energy as
`p_β`, the Gibbs law has maximal entropy, and uniquely so. -/
theorem energyGibbs_maxEntropy [Nonempty α] (E : α → ℝ) (β : ℝ)
    (q : FiniteLaw α)
    (hq : expectation q E = expectation (energyGibbsLaw E β) E) :
    entropy q ≤ entropy (energyGibbsLaw E β) ∧
      (entropy q = entropy (energyGibbsLaw E β) ↔ q = energyGibbsLaw E β) := by
  have hq' := entropy_eq_energy_add_logPartition_sub_kl E β q
  have hg := entropy_eq_energy_add_logPartition_sub_kl E β
    (energyGibbsLaw E β)
  rw [finiteKL_self] at hg
  rw [hq] at hq'
  refine ⟨?_, ?_⟩
  · linarith [finiteKL_nonneg q (energyGibbsLaw E β)]
  · rw [← finiteKL_eq_zero_iff]
    constructor <;> intro h <;> linarith

/-- Strict form: a mean-energy-matched law different from `p_β` has strictly
smaller entropy. -/
theorem energyGibbs_entropy_lt_of_ne [Nonempty α] (E : α → ℝ) (β : ℝ)
    (q : FiniteLaw α)
    (hq : expectation q E = expectation (energyGibbsLaw E β) E)
    (hne : q ≠ energyGibbsLaw E β) :
    entropy q < entropy (energyGibbsLaw E β) :=
  lt_of_le_of_ne (energyGibbs_maxEntropy E β q hq).1
    fun h => hne ((energyGibbs_maxEntropy E β q hq).2.mp h)

/-- With the zero energy, the Gibbs law is uniform. -/
theorem energyGibbsLaw_zero_energy [Nonempty α] (β : ℝ) :
    energyGibbsLaw (fun _ : α => (0 : ℝ)) β = FiniteLaw.uniform := by
  apply FiniteLaw.ext_mass
  funext x
  simp [energyGibbsLaw, energyPartition, FiniteLaw.uniform]

/-- Strict constrained witness on `Bool`: with zero energy every law meets the
mean-energy constraint, and the biased law has entropy strictly below the
Gibbs (uniform) law. -/
theorem boolBiased_entropy_lt_zeroEnergyGibbs (β : ℝ) :
    entropy boolBiased <
      entropy (energyGibbsLaw (fun _ : Bool => (0 : ℝ)) β) := by
  have hne : boolBiased ≠ energyGibbsLaw (fun _ : Bool => (0 : ℝ)) β := by
    rw [energyGibbsLaw_zero_energy]
    intro h
    have := congrArg (fun r : FiniteLaw Bool => r.mass true) h
    simp [boolBiased, FiniteLaw.uniform] at this
    norm_num at this
  refine energyGibbs_entropy_lt_of_ne _ β boolBiased ?_ hne
  simp [expectation]

/-! ## Helmholtz free energy on finite laws

For energies `E` and temperature `T > 0`, the Gibbs law `exp (-E/T) / Z(T)`
satisfies the exact Helmholtz decomposition
`⟨E⟩_q - T H(q) = F(T) + T KL(q ‖ p_T)` with `F(T) = -T log Z(T)`.  This is a
finite-law identification of `F` with a variational free energy; it does not
alter the abstract `dF/dT = -S` statement for unspecified `U, S`. -/

/-- Partition function `Z(T) = ∑ exp (-E x / T)`. -/
noncomputable def helmholtzPartition (E : α → ℝ) (T : ℝ) : ℝ :=
  ∑ x, Real.exp (-E x / T)

/-- Helmholtz free energy `F(T) = -T log Z(T)`. -/
noncomputable def helmholtzFreeEnergy (E : α → ℝ) (T : ℝ) : ℝ :=
  -T * Real.log (helmholtzPartition E T)

theorem helmholtzPartition_pos [Nonempty α] (E : α → ℝ) (T : ℝ) :
    0 < helmholtzPartition E T :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- Gibbs law with mass `exp (-E x / T) / Z(T)`. -/
noncomputable def helmholtzGibbsLaw [Nonempty α] (E : α → ℝ) (T : ℝ) :
    FiniteLaw α where
  mass x := Real.exp (-E x / T) / helmholtzPartition E T
  nonneg x := div_nonneg (Real.exp_pos _).le (helmholtzPartition_pos E T).le
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self (helmholtzPartition_pos E T).ne'

theorem helmholtzGibbsLaw_pos [Nonempty α] (E : α → ℝ) (T : ℝ) (x : α) :
    0 < helmholtzGibbsLaw E T x :=
  div_pos (Real.exp_pos _) (helmholtzPartition_pos E T)

theorem log_helmholtzGibbsLaw [Nonempty α] (E : α → ℝ) (T : ℝ) (x : α) :
    Real.log (helmholtzGibbsLaw E T x) =
      -E x / T - Real.log (helmholtzPartition E T) := by
  change Real.log (Real.exp (-E x / T) / helmholtzPartition E T) = _
  rw [Real.log_div (Real.exp_pos _).ne' (helmholtzPartition_pos E T).ne',
    Real.log_exp]

/-- Helmholtz decomposition: mean energy minus `T` times entropy equals the
free energy plus `T` times the KL divergence to the Gibbs law. -/
theorem helmholtz_decomposition [Nonempty α] (E : α → ℝ) {T : ℝ} (hT : 0 < T)
    (q : FiniteLaw α) :
    expectation q E - T * entropy q =
      helmholtzFreeEnergy E T + T * finiteKL q (helmholtzGibbsLaw E T) := by
  rw [finiteKL_eq_crossEntropy_sub_entropy q _ (helmholtzGibbsLaw_pos E T)]
  have hcross : crossEntropy q (helmholtzGibbsLaw E T) =
      expectation q E / T + Real.log (helmholtzPartition E T) := by
    unfold crossEntropy expectation
    simp_rw [log_helmholtzGibbsLaw]
    have h : ∀ x, -q x * (-E x / T - Real.log (helmholtzPartition E T)) =
        q x * E x / T + q x * Real.log (helmholtzPartition E T) := by
      intro x; ring
    simp_rw [h]
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, q.sum_one,
      one_mul]
  rw [hcross]
  unfold helmholtzFreeEnergy
  field_simp
  ring

/-- Variational characterisation: the Gibbs free energy lower-bounds the
variational free energy of every law. -/
theorem helmholtzFreeEnergy_le [Nonempty α] (E : α → ℝ) {T : ℝ} (hT : 0 < T)
    (q : FiniteLaw α) :
    helmholtzFreeEnergy E T ≤ expectation q E - T * entropy q := by
  rw [helmholtz_decomposition E hT q]
  have := mul_nonneg hT.le (finiteKL_nonneg q (helmholtzGibbsLaw E T))
  linarith

/-- Equality holds exactly at the Gibbs law. -/
theorem helmholtzFreeEnergy_eq_iff [Nonempty α] (E : α → ℝ) {T : ℝ}
    (hT : 0 < T) (q : FiniteLaw α) :
    expectation q E - T * entropy q = helmholtzFreeEnergy E T ↔
      q = helmholtzGibbsLaw E T := by
  rw [helmholtz_decomposition E hT q, ← finiteKL_eq_zero_iff]
  constructor
  · intro h
    have : T * finiteKL q (helmholtzGibbsLaw E T) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hT.ne'
  · intro h
    rw [h, mul_zero, add_zero]

/-- Strict inequality away from the Gibbs law. -/
theorem helmholtzFreeEnergy_lt [Nonempty α] (E : α → ℝ) {T : ℝ} (hT : 0 < T)
    (q : FiniteLaw α) (hq : q ≠ helmholtzGibbsLaw E T) :
    helmholtzFreeEnergy E T < expectation q E - T * entropy q := by
  refine lt_of_le_of_ne (helmholtzFreeEnergy_le E hT q) fun h => hq ?_
  exact (helmholtzFreeEnergy_eq_iff E hT q).mp h.symm

/-- Entropy of the Gibbs law in terms of the energy-weighted Boltzmann sum. -/
theorem entropy_helmholtzGibbsLaw [Nonempty α] (E : α → ℝ) {T : ℝ}
    (hT : 0 < T) :
    entropy (helmholtzGibbsLaw E T) =
      (∑ x, Real.exp (-E x / T) * E x) / (T * helmholtzPartition E T) +
        Real.log (helmholtzPartition E T) := by
  have hZ := (helmholtzPartition_pos E T).ne'
  have hterm : ∀ x, Real.negMulLog (helmholtzGibbsLaw E T x) =
      Real.exp (-E x / T) * E x / (T * helmholtzPartition E T) +
        Real.exp (-E x / T) / helmholtzPartition E T *
          Real.log (helmholtzPartition E T) := by
    intro x
    rw [Real.negMulLog, log_helmholtzGibbsLaw]
    change -(Real.exp (-E x / T) / helmholtzPartition E T) * _ = _
    field_simp
    ring
  unfold entropy
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul,
    ← Finset.sum_div]
  have : (∑ x, Real.exp (-E x / T)) / helmholtzPartition E T = 1 :=
    div_self hZ
  rw [this, one_mul]

/-- Thermodynamic derivative: `dF/dT = -S(p_T)`. -/
theorem hasDerivAt_helmholtzFreeEnergy [Nonempty α] (E : α → ℝ) {T : ℝ}
    (hT : 0 < T) :
    HasDerivAt (helmholtzFreeEnergy E) (-entropy (helmholtzGibbsLaw E T)) T := by
  have hterm : ∀ x, HasDerivAt (fun t : ℝ => Real.exp (-E x / t))
      (Real.exp (-E x / T) * (E x / T ^ 2)) T := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -E x / t) (E x / T ^ 2) T := by
      have := (hasDerivAt_inv hT.ne').const_mul (-E x)
      convert this using 1
      · funext t; simp [div_eq_mul_inv]
      · field_simp
    exact h1.exp
  have hZ : HasDerivAt (helmholtzPartition E)
      (∑ x, Real.exp (-E x / T) * (E x / T ^ 2)) T := by
    have := HasDerivAt.fun_sum (u := Finset.univ) (fun x _ => hterm x)
    convert this using 1
    funext t; simp [helmholtzPartition]
  have hlog := hZ.log (helmholtzPartition_pos E T).ne'
  have hF := (hasDerivAt_id T).neg.mul hlog
  have hfun : helmholtzFreeEnergy E =
      (-id) * fun y => Real.log (helmholtzPartition E y) := by
    funext t; simp [helmholtzFreeEnergy]
  rw [hfun]
  refine hF.congr_deriv ?_
  have hZpos := helmholtzPartition_pos E T
  rw [entropy_helmholtzGibbsLaw E hT]
  simp only [id, Pi.neg_apply]
  have : (∑ x, Real.exp (-E x / T) * (E x / T ^ 2)) =
      (∑ x, Real.exp (-E x / T) * E x) / T ^ 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [this]
  field_simp
  ring

/-- Two-level energy: `0` on `false`, `1` on `true`. -/
def helmholtzBoolEnergy : Bool → ℝ := fun b => if b then 1 else 0

theorem helmholtzPartition_bool (T : ℝ) :
    helmholtzPartition helmholtzBoolEnergy T = Real.exp (-1 / T) + 1 := by
  simp [helmholtzPartition, helmholtzBoolEnergy]

/-- Non-vacuity: at every positive temperature the uniform (non-Gibbs) law on
the two-level system has strictly larger variational free energy than `F(T)`. -/
theorem helmholtz_bool_uniform_gt {T : ℝ} (hT : 0 < T) :
    helmholtzFreeEnergy helmholtzBoolEnergy T <
      expectation (FiniteLaw.uniform : FiniteLaw Bool) helmholtzBoolEnergy -
        T * entropy (FiniteLaw.uniform : FiniteLaw Bool) := by
  apply helmholtzFreeEnergy_lt _ hT
  intro h
  have h0 := congrArg (fun p : FiniteLaw Bool => p.mass false) h
  have hZ : helmholtzPartition helmholtzBoolEnergy T = Real.exp (-1 / T) + 1 :=
    helmholtzPartition_bool T
  have hZpos := helmholtzPartition_pos helmholtzBoolEnergy T
  simp only [FiniteLaw.uniform, helmholtzGibbsLaw, helmholtzBoolEnergy,
    Fintype.card_bool] at h0
  rw [hZ] at h0
  simp only [Bool.false_eq_true, ↓reduceIte, neg_zero, zero_div,
    Real.exp_zero] at h0
  have hpos : 0 < Real.exp (-1 / T) := Real.exp_pos _
  have h1 : Real.exp (-1 / T) = 1 := by
    field_simp at h0
    push_cast at h0
    have e : -1 / T = -(1 / T) := by ring
    rw [e]
    linarith
  have h2 := Real.exp_eq_one_iff _ |>.mp h1
  have : (0 : ℝ) < 1 / T := by positivity
  have : -1 / T = -(1 / T) := by ring
  linarith

/-! ## Joint-slice variational free energy with derived surprisal -/

/-- Variational free energy of `q` against the unnormalised joint slice
`x ↦ prior x * kernel x y` at observation `y`.  Surprisal is not an argument:
it appears only after the slice is factored through the posterior. -/
noncomputable def jointSliceVFE (prior : FiniteLaw α)
    (kernel : FiniteKernel α β) (y : β) (q : FiniteLaw α) : ℝ :=
  ∑ x, q x * (Real.log (q x) - Real.log (prior x * kernel x y))

/-- Surprisal of `y`, derived as negative log predictive evidence. -/
noncomputable def evidenceSurprisal (prior : FiniteLaw α)
    (kernel : FiniteKernel α β) (y : β) : ℝ :=
  -Real.log (kernel.predictive prior y)

/-- Finite carrier, not the measure-theoretic route.  With a strictly positive
joint slice and positive evidence, KL to the unnormalised joint slice equals
KL to the exact Bayes posterior plus the derived surprisal. -/
theorem jointSliceVFE_eq_kl_add_surprisal (prior : FiniteLaw α)
    (kernel : FiniteKernel α β) (y : β)
    (hy : 0 < kernel.predictive prior y)
    (hjoint : ∀ x, 0 < prior x * kernel x y) (q : FiniteLaw α) :
    jointSliceVFE prior kernel y q =
      finiteKL q (kernel.posterior prior y hy) +
        evidenceSurprisal prior kernel y := by
  have hpost : ∀ x, 0 < kernel.posterior prior y hy x := fun x =>
    div_pos (hjoint x) hy
  rw [finiteKL_eq_crossEntropy_sub_entropy q _ hpost]
  have hlog : ∀ x, Real.log (kernel.posterior prior y hy x) =
      Real.log (prior x * kernel x y) -
        Real.log (kernel.predictive prior y) := fun x =>
    Real.log_div (hjoint x).ne' hy.ne'
  unfold jointSliceVFE crossEntropy entropy evidenceSurprisal
  simp_rw [hlog, Real.negMulLog_eq_neg]
  have h1 : ∑ x, -(q x) * (Real.log (prior x * kernel x y) -
        Real.log (kernel.predictive prior y)) =
      ∑ x, (-(q x * Real.log (prior x * kernel x y))) +
        (∑ x, q x) * Real.log (kernel.predictive prior y) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h1, q.sum_one]
  have h2 : ∑ x, q x * (Real.log (q x) - Real.log (prior x * kernel x y)) =
      ∑ x, (q x * Real.log (q x)) +
        ∑ x, (-(q x * Real.log (prior x * kernel x y))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h2, Finset.sum_neg_distrib]
  simp only [Finset.sum_neg_distrib]
  ring

/-- Joint-slice free energy bounds derived surprisal from above. -/
theorem jointSliceVFE_ge_surprisal (prior : FiniteLaw α)
    (kernel : FiniteKernel α β) (y : β)
    (hy : 0 < kernel.predictive prior y)
    (hjoint : ∀ x, 0 < prior x * kernel x y) (q : FiniteLaw α) :
    evidenceSurprisal prior kernel y ≤ jointSliceVFE prior kernel y q := by
  rw [jointSliceVFE_eq_kl_add_surprisal prior kernel y hy hjoint q]
  linarith [finiteKL_nonneg q (kernel.posterior prior y hy)]

/-- The bound is tight exactly at the Bayes posterior. -/
theorem jointSliceVFE_eq_surprisal_iff (prior : FiniteLaw α)
    (kernel : FiniteKernel α β) (y : β)
    (hy : 0 < kernel.predictive prior y)
    (hjoint : ∀ x, 0 < prior x * kernel x y) (q : FiniteLaw α) :
    jointSliceVFE prior kernel y q = evidenceSurprisal prior kernel y ↔
      q = kernel.posterior prior y hy := by
  rw [jointSliceVFE_eq_kl_add_surprisal prior kernel y hy hjoint q,
    ← finiteKL_eq_zero_iff]
  constructor <;> intro h <;> linarith

/-- A strictly positive joint slice forces positive evidence. -/
theorem predictive_pos_of_jointSlice_pos [Nonempty α] (prior : FiniteLaw α)
    (kernel : FiniteKernel α β) (y : β)
    (hjoint : ∀ x, 0 < prior x * kernel x y) :
    0 < kernel.predictive prior y := by
  rw [FiniteKernel.predictive_mass]
  exact Finset.sum_pos (fun x _ => hjoint x) Finset.univ_nonempty

/-- Boolean witness kernel: emits the matching Boolean with probability `3/4`. -/
noncomputable def vfeWitnessKernel : FiniteKernel Bool Bool where
  mass x y := if x = y then 3 / 4 else 1 / 4
  nonneg x y := by split_ifs <;> norm_num
  sum_one x := by
    cases x <;> rw [Fintype.sum_bool] <;> norm_num

/-- Witness evidence at `true` under a fair prior is `1/2`. -/
theorem vfeWitness_predictive_true :
    vfeWitnessKernel.predictive (FiniteLaw.uniform : FiniteLaw Bool) true =
      1 / 2 := by
  rw [FiniteKernel.predictive_mass, Fintype.sum_bool]
  simp [FiniteLaw.uniform, vfeWitnessKernel]
  norm_num

/-- Witness derived surprisal is `log 2`. -/
theorem vfeWitness_surprisal :
    evidenceSurprisal (FiniteLaw.uniform : FiniteLaw Bool) vfeWitnessKernel
      true = Real.log 2 := by
  rw [evidenceSurprisal, vfeWitness_predictive_true, one_div, Real.log_inv,
    neg_neg]

/-- Nonzero-gap witness: the fair prior against the Bayes posterior at `true`
is strictly above derived surprisal. -/
theorem vfeWitness_gap_pos :
    evidenceSurprisal (FiniteLaw.uniform : FiniteLaw Bool) vfeWitnessKernel
        true <
      jointSliceVFE (FiniteLaw.uniform : FiniteLaw Bool) vfeWitnessKernel true
        (FiniteLaw.uniform : FiniteLaw Bool) := by
  have hy : 0 < vfeWitnessKernel.predictive
      (FiniteLaw.uniform : FiniteLaw Bool) true := by
    rw [vfeWitness_predictive_true]; norm_num
  have hjoint : ∀ x : Bool,
      0 < (FiniteLaw.uniform : FiniteLaw Bool) x * vfeWitnessKernel x true := by
    intro x
    cases x <;> simp [FiniteLaw.uniform, vfeWitnessKernel]
  rw [jointSliceVFE_eq_kl_add_surprisal _ _ true hy hjoint]
  have hne : (FiniteLaw.uniform : FiniteLaw Bool) ≠
      vfeWitnessKernel.posterior (FiniteLaw.uniform : FiniteLaw Bool) true
        hy := by
    intro h
    have h0 := congrArg (fun p : FiniteLaw Bool => p.mass true) h
    simp only [FiniteKernel.posterior, FiniteLaw.uniform] at h0
    simp [vfeWitnessKernel] at h0
    norm_num at h0
  have hpos : 0 < finiteKL (FiniteLaw.uniform : FiniteLaw Bool)
      (vfeWitnessKernel.posterior (FiniteLaw.uniform : FiniteLaw Bool) true
        hy) :=
    lt_of_le_of_ne (finiteKL_nonneg _ _)
      (fun h => hne ((finiteKL_eq_zero_iff _ _).mp h.symm))
  linarith

/-- Degenerate boundary kernel: always emits `false`. -/
def vfeZeroEvidenceKernel : FiniteKernel Bool Bool :=
  FiniteKernel.deterministic fun _ => false

/-- Zero-evidence boundary: observing `true` has zero predictive mass, every
joint-slice atom vanishes, and so neither the Bayes posterior nor the positive
slice hypothesis of the identity is available. -/
theorem vfeZeroEvidence_boundary :
    vfeZeroEvidenceKernel.predictive (FiniteLaw.uniform : FiniteLaw Bool)
        true = 0 ∧
      (∀ x : Bool, (FiniteLaw.uniform : FiniteLaw Bool) x *
        vfeZeroEvidenceKernel x true = 0) ∧
      ¬ (0 < vfeZeroEvidenceKernel.predictive
        (FiniteLaw.uniform : FiniteLaw Bool) true) := by
  have hslice : ∀ x : Bool, (FiniteLaw.uniform : FiniteLaw Bool) x *
      vfeZeroEvidenceKernel x true = 0 := by
    intro x
    simp [vfeZeroEvidenceKernel, FiniteKernel.deterministic]
  have hzero : vfeZeroEvidenceKernel.predictive
      (FiniteLaw.uniform : FiniteLaw Bool) true = 0 := by
    rw [FiniteKernel.predictive_mass]
    exact Finset.sum_eq_zero fun x _ => hslice x
  exact ⟨hzero, hslice, by rw [hzero]; exact lt_irrefl _⟩

/- L06_MATHLIB_ONLY_BEGIN -/
section NativeEntropy

open MeasureTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Finite native KL has an exact real gap against the normalized exponential
tilt. Absolute continuity and likelihood-ratio integrability are explicit;
this identity never converts infinite KL into a real entropy bound. -/
theorem nativeKL_tilted_gap
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω → ℝ} (hμν : μ ≪ ν) (hf : Integrable f μ)
    (hexp : Integrable (fun x => Real.exp (f x)) ν)
    (hllr : Integrable (llr μ ν) μ) :
    (InformationTheory.klDiv μ (ν.tilted f)).toReal =
      (InformationTheory.klDiv μ ν).toReal - (∫ x, f x ∂μ) +
        Real.log (∫ x, Real.exp (f x) ∂ν) := by
  let : IsProbabilityMeasure (ν.tilted f) := isProbabilityMeasure_tilted hexp
  have hμtilt : μ ≪ ν.tilted f := hμν.trans (absolutelyContinuous_tilted hexp)
  have hllrtilt : Integrable (llr μ (ν.tilted f)) μ :=
    integrable_llr_tilted_right hμν hf hllr hexp
  rw [InformationTheory.toReal_klDiv hμtilt hllrtilt,
    InformationTheory.toReal_klDiv hμν hllr]
  simp only [probReal_univ, add_sub_cancel_right]
  exact integral_llr_tilted_right hμν hf hexp hllr

/-- Measure-level entropy inequality with native extended KL. Singular laws
and nonintegrable likelihood ratios keep the infinite right-hand side.
Exponential integrability is essential because the Bochner normalizer is
otherwise totalized to zero. The clipped left-hand side has no optimizer iff. -/
theorem nativeEntropy_le_klDiv
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω → ℝ} (hf : Integrable f μ)
    (hexp : Integrable (fun x => Real.exp (f x)) ν) :
    ENNReal.ofReal ((∫ x, f x ∂μ) - Real.log (∫ x, Real.exp (f x) ∂ν)) ≤
      InformationTheory.klDiv μ ν := by
  by_cases htop : InformationTheory.klDiv μ ν = ∞
  · simp [htop]
  obtain ⟨hμν, hllr⟩ := InformationTheory.klDiv_ne_top_iff.mp htop
  have hgap := nativeKL_tilted_gap μ ν hμν hf hexp hllr
  have hnonneg : 0 ≤ (InformationTheory.klDiv μ (ν.tilted f)).toReal :=
    ENNReal.toReal_nonneg
  have hle : (∫ x, f x ∂μ) - Real.log (∫ x, Real.exp (f x) ∂ν) ≤
      (InformationTheory.klDiv μ ν).toReal := by
    linarith
  calc
    ENNReal.ofReal ((∫ x, f x ∂μ) - Real.log (∫ x, Real.exp (f x) ∂ν)) ≤
        ENNReal.ofReal (InformationTheory.klDiv μ ν).toReal :=
      ENNReal.ofReal_le_ofReal hle
    _ = InformationTheory.klDiv μ ν := ENNReal.ofReal_toReal htop

/-- The entropy inequality for a cumulant-generating function. The parameter
may have either sign; the exponential moment must be integrable at that exact
parameter, and no finite-real interpretation of singular KL is asserted. -/
theorem nativeCgf_le_klDiv
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → ℝ} (t : ℝ) (hX : Integrable X μ)
    (hexp : Integrable (fun x => Real.exp (t * X x)) ν) :
    ENNReal.ofReal (t * (∫ x, X x ∂μ) - ProbabilityTheory.cgf X ν t) ≤
      InformationTheory.klDiv μ ν := by
  simpa only [ProbabilityTheory.cgf, ProbabilityTheory.mgf, integral_const_mul] using
    nativeEntropy_le_klDiv μ ν (hX.const_mul t) hexp

end NativeEntropy
/- L06_MATHLIB_ONLY_END -/

/-! ## Exact fair-Boolean Hamming rate-distortion curve

Natural-log units and the fair Boolean source are fixed. The reverse-reference
proof permits zero reproduction atoms. Finite dual optimizers are asserted only
for strictly interior budgets; zero distortion has an unbounded limiting
multiplier despite the totalized logarithm's finite value at zero. This selected
source does not establish general finite- or continuous-alphabet strong duality.
-/
namespace FairBoolean

noncomputable def symmetricJoint (D : ℝ) (h0 : 0 ≤ D) (h1 : D ≤ 1) :
    FiniteLaw (Bool × Bool) where
  mass xy := if xy.1 = xy.2 then (1-D)/2 else D/2
  nonneg xy := by split <;> positivity
  sum_one := by simp [Fintype.sum_prod_type]; ring

theorem symmetricJoint_fst (D : ℝ) (h0 : 0 ≤ D) (h1 : D ≤ 1) :
    (symmetricJoint D h0 h1).fstMarginal = FiniteLaw.uniform := by
  apply FiniteLaw.ext_mass
  funext x
  cases x <;> simp [FiniteLaw.fstMarginal, symmetricJoint, FiniteLaw.uniform] <;> ring

theorem symmetricJoint_snd (D : ℝ) (h0 : 0 ≤ D) (h1 : D ≤ 1) :
    (symmetricJoint D h0 h1).sndMarginal = FiniteLaw.uniform := by
  apply FiniteLaw.ext_mass
  funext x
  cases x <;> simp [FiniteLaw.sndMarginal, symmetricJoint, FiniteLaw.uniform] <;> ring

theorem symmetricJoint_distortion (D : ℝ) (h0 : 0 ≤ D) (h1 : D ≤ 1) :
    expectedDistortion (symmetricJoint D h0 h1) boolHammingDistortion = D := by
  simp [expectedDistortion, symmetricJoint, boolHammingDistortion,
    Fintype.sum_prod_type]

theorem symmetricJoint_feasible (D : ℝ) (h0 : 0 ≤ D) (h1 : D ≤ 1) :
    RateDistortionFeasible FiniteLaw.uniform boolHammingDistortion D
      (symmetricJoint D h0 h1) :=
  ⟨symmetricJoint_fst D h0 h1, (symmetricJoint_distortion D h0 h1).le⟩

lemma entropy_fair_bool : entropy (FiniteLaw.uniform : FiniteLaw Bool) = Real.log 2 := by
  simp [entropy, FiniteLaw.uniform, Real.negMulLog_eq_neg]

lemma negMulLog_half (x : ℝ) :
    2 * Real.negMulLog (x/2) = Real.negMulLog x + x * Real.log 2 := by
  have hhalf : Real.negMulLog ((2 : ℝ)⁻¹) = (2 : ℝ)⁻¹ * Real.log 2 := by
    simp only [Real.negMulLog_eq_neg, Real.log_inv]
    ring
  have h := Real.negMulLog_mul x ((2 : ℝ)⁻¹)
  rw [hhalf] at h
  rw [div_eq_mul_inv]
  linear_combination 2 * h

theorem symmetricJoint_entropy (D : ℝ) (h0 : 0 ≤ D) (h1 : D ≤ 1) :
    entropy (symmetricJoint D h0 h1) = Real.log 2 + Real.binEntropy D := by
  have hD := negMulLog_half D
  have hC := negMulLog_half (1-D)
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp [entropy, symmetricJoint, Fintype.sum_prod_type]
  linarith

theorem symmetricJoint_information (D : ℝ) (h0 : 0 ≤ D) (h1 : D ≤ 1) :
    mutualInformation (symmetricJoint D h0 h1) = Real.log 2 - Real.binEntropy D := by
  rw [mutualInformation_eq_entropy_marginals_without_support,
    symmetricJoint_fst, symmetricJoint_snd, entropy_fair_bool,
    symmetricJoint_entropy]
  ring

/-- Reverse-channel comparison law, using the actual reproduction marginal.
It is normalized even if the reproduction law has zero atoms. -/
noncomputable def reverseReference (code : FiniteLaw Bool)
    (D : ℝ) (h0 : 0 ≤ D) (h1 : D ≤ 1) : FiniteLaw (Bool × Bool) where
  mass xy := code xy.2 * (if xy.1 = xy.2 then 1-D else D)
  nonneg xy := mul_nonneg (code.nonneg _) (by split <;> positivity)
  sum_one := by
    have h := code.sum_one
    rw [Fintype.sum_bool] at h
    simp [Fintype.sum_prod_type]
    nlinarith

theorem reverseReference_support (J : FiniteLaw (Bool × Bool))
    (D : ℝ) (h0 : 0 < D) (h1 : D < 1) :
    ∀ xy, J xy ≠ 0 → 0 < reverseReference J.sndMarginal D h0.le h1.le xy := by
  rintro ⟨x,y⟩ hmass
  have hpos : 0 < J (x,y) := lt_of_le_of_ne (J.nonneg _) (Ne.symm hmass)
  have hmarg : 0 < J.sndMarginal y := by
    change 0 < ∑ z : Bool, J (z,y)
    rw [Fintype.sum_bool]
    cases x <;> linarith [J.nonneg (true,y), J.nonneg (false,y)]
  change 0 < J.sndMarginal y * (if x=y then 1-D else D)
  split <;> exact mul_pos hmarg (by linarith)

/-- This consumes the real existing relative-support theorem, not assumed KL
identification or full support of the reproduction marginal. -/
theorem reverseReference_KL_entropy (J : FiniteLaw (Bool × Bool))
    (D : ℝ) (h0 : 0 < D) (h1 : D < 1) :
    finiteKL J (reverseReference J.sndMarginal D h0.le h1.le) =
      crossEntropy J (reverseReference J.sndMarginal D h0.le h1.le) - entropy J := by
  exact finiteKL_eq_crossEntropy_sub_entropy_of_relativeSupport _ _
    (reverseReference_support J D h0 h1)

/-- Endpoint/large-budget value0: an actual independent minimizer. -/
theorem half_or_larger_exact (D : ℝ) (hD : (1:ℝ)/2 ≤ D) :
    ∃ J : FiniteLaw (Bool × Bool),
      RateDistortionFeasible FiniteLaw.uniform boolHammingDistortion D J ∧
      mutualInformation J = 0 ∧
      ∀ K, RateDistortionFeasible FiniteLaw.uniform boolHammingDistortion D K →
        mutualInformation J ≤ mutualInformation K := by
  let J := (FiniteLaw.uniform : FiniteLaw Bool).product (FiniteLaw.pointMass false)
  have h := boolIndependent_minimizer D hD (FiniteLaw.pointMass false)
  exact ⟨J,h.1,mutualInformation_product_eq_zero _ _,h.2⟩

noncomputable def interiorMultiplier (D : ℝ) := Real.log (1-D) - Real.log D

theorem interiorMultiplier_pos (D : ℝ) (h0 : 0 < D) (hhalf : D < (1:ℝ)/2) :
    0 < interiorMultiplier D := by
  unfold interiorMultiplier
  exact sub_pos.mpr (Real.log_lt_log h0 (show D < 1-D by linarith))

/-- The derivative is claimed only in the strict interior. -/
theorem interior_curve_derivative (D : ℝ) (h0 : 0 < D) (hhalf : D < (1:ℝ)/2) :
    HasDerivAt (fun d : ℝ => Real.log 2 - Real.binEntropy d)
      (-interiorMultiplier D) D := by
  simpa [interiorMultiplier] using
    (Real.hasDerivAt_binEntropy (ne_of_gt h0) (ne_of_lt (show D < 1 by linarith))).const_sub (Real.log 2)

lemma reverseReference_crossEntropy (J : FiniteLaw (Bool × Bool))
    (hfair : J.fstMarginal = FiniteLaw.uniform)
    (D : ℝ) (h0 : 0 < D) (h1 : D < 1) :
    crossEntropy J (reverseReference J.sndMarginal D h0.le h1.le) =
      crossEntropy J (J.fstMarginal.product J.sndMarginal) - Real.log 2 -
      ((1-expectedDistortion J boolHammingDistortion)*Real.log (1-D) +
        expectedDistortion J boolHammingDistortion*Real.log D) := by
  let c : Bool × Bool → ℝ := fun xy => if xy.1=xy.2 then 1-D else D
  have hc : ∀ xy, 0 < c xy := by intro xy; dsimp [c]; split <;> linarith
  have hp : ∀ xy, -J xy * Real.log
      (reverseReference J.sndMarginal D h0.le h1.le xy) =
      -J xy * Real.log ((J.fstMarginal.product J.sndMarginal) xy) -
        J xy * Real.log 2 - J xy * Real.log (c xy) := by
    intro xy
    by_cases hz : J xy=0
    · simp [hz]
    · have hprod := joint_supported_by_productMarginals J xy hz
      have heq : reverseReference J.sndMarginal D h0.le h1.le xy =
          (J.fstMarginal.product J.sndMarginal) xy * 2 * c xy := by
        simp [reverseReference, FiniteLaw.product, hfair, FiniteLaw.uniform, c]
        ring
      rw [heq, Real.log_mul (mul_ne_zero (ne_of_gt hprod) (by norm_num))
        (ne_of_gt (hc xy)), Real.log_mul (ne_of_gt hprod) (by norm_num)]
      ring
  have hchannel : (∑ xy, J xy * Real.log (c xy)) =
      (1-expectedDistortion J boolHammingDistortion)*Real.log (1-D) +
        expectedDistortion J boolHammingDistortion*Real.log D := by
    have hsum := J.sum_one
    simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hsum
    have hslog := congrArg (fun z : ℝ => z * Real.log (1-D)) hsum
    simp [c, expectedDistortion, boolHammingDistortion, Fintype.sum_prod_type]
    nlinarith
  unfold crossEntropy
  simp_rw [hp]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    J.sum_one, one_mul, hchannel]

lemma reverseReference_KL_exact (J : FiniteLaw (Bool × Bool))
    (hfair : J.fstMarginal = FiniteLaw.uniform)
    (D : ℝ) (h0 : 0 < D) (h1 : D < 1) :
    finiteKL J (reverseReference J.sndMarginal D h0.le h1.le) =
      mutualInformation J - Real.log 2 -
      ((1-expectedDistortion J boolHammingDistortion)*Real.log (1-D) +
        expectedDistortion J boolHammingDistortion*Real.log D) := by
  have hprod := finiteKL_eq_crossEntropy_sub_entropy_of_relativeSupport
    J (J.fstMarginal.product J.sndMarginal) (joint_supported_by_productMarginals J)
  have href := reverseReference_KL_entropy J D h0 h1
  have hcross := reverseReference_crossEntropy J hfair D h0 h1
  change mutualInformation J = _ at hprod
  linarith

/-- All source-fixed laws, not only distortion-feasible laws, obey this bound. -/
theorem boolean_lagrangian_lower (J : FiniteLaw (Bool × Bool))
    (hfair : J.fstMarginal = FiniteLaw.uniform)
    (D : ℝ) (h0 : 0 < D) (hhalf : D < (1:ℝ)/2) :
    Real.log 2 + Real.log (1-D) ≤
      mutualInformation J + interiorMultiplier D *
        expectedDistortion J boolHammingDistortion := by
  have h1 : D < 1 := by linarith
  have hn := finiteKL_nonneg J (reverseReference J.sndMarginal D h0.le h1.le)
  rw [reverseReference_KL_exact J hfair D h0 h1] at hn
  unfold interiorMultiplier
  nlinarith

lemma boolean_rate_algebra (D : ℝ) :
    Real.log 2 - Real.binEntropy D =
      Real.log 2 + Real.log (1-D) - interiorMultiplier D * D := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog_eq_neg, interiorMultiplier]
  ring

theorem boolean_converse (D : ℝ) (h0 : 0 < D) (hhalf : D < (1:ℝ)/2)
    (J : FiniteLaw (Bool × Bool))
    (hJ : RateDistortionFeasible FiniteLaw.uniform boolHammingDistortion D J) :
    Real.log 2 - Real.binEntropy D ≤ mutualInformation J := by
  have hbound := boolean_lagrangian_lower J hJ.1 D h0 hhalf
  have hmult := interiorMultiplier_pos D h0 hhalf
  have hdist := mul_le_mul_of_nonneg_left hJ.2 hmult.le
  rw [boolean_rate_algebra]
  linarith

/-- Actual attained interior minimum, with no field assuming a converse. -/
theorem boolean_interior_exact_minimum
    (D : ℝ) (h0 : 0 < D) (hhalf : D < (1:ℝ)/2) :
    ∃ J : FiniteLaw (Bool × Bool),
      RateDistortionFeasible FiniteLaw.uniform boolHammingDistortion D J ∧
      mutualInformation J = Real.log 2 - Real.binEntropy D ∧
      ∀ K, RateDistortionFeasible FiniteLaw.uniform boolHammingDistortion D K →
        mutualInformation J ≤ mutualInformation K := by
  have h1 : D ≤ 1 := by linarith
  refine ⟨symmetricJoint D h0.le h1, symmetricJoint_feasible D h0.le h1,
    symmetricJoint_information D h0.le h1, ?_⟩
  intro K hK
  rw [symmetricJoint_information]
  exact boolean_converse D h0 hhalf K hK

theorem symmetric_zero_is_owned :
    symmetricJoint 0 (by norm_num) (by norm_num) = boolZeroDistortionJoint := by
  apply FiniteLaw.ext_mass
  funext xy
  simp [symmetricJoint, boolZeroDistortionJoint]

theorem boolean_zero_exact (J : FiniteLaw (Bool × Bool))
    (hJ : RateDistortionFeasible FiniteLaw.uniform boolHammingDistortion 0 J) :
    J = boolZeroDistortionJoint ∧ mutualInformation J = Real.log 2 := by
  have heq := boolZeroBudget_unique_feasible J hJ
  refine ⟨heq, ?_⟩
  rw [heq, ← symmetric_zero_is_owned, symmetricJoint_information]
  simp only [Real.binEntropy_zero, sub_zero]

/-- Closed interval value, assembled without endpoint multiplier/continuity. -/
theorem boolean_closed_exact_minimum
    (D : ℝ) (h0 : 0 ≤ D) (hhalf : D ≤ (1:ℝ)/2) :
    ∃ J : FiniteLaw (Bool × Bool),
      RateDistortionFeasible FiniteLaw.uniform boolHammingDistortion D J ∧
      mutualInformation J = Real.log 2 - Real.binEntropy D ∧
      ∀ K, RateDistortionFeasible FiniteLaw.uniform boolHammingDistortion D K →
        mutualInformation J ≤ mutualInformation K := by
  by_cases hz : D = 0
  · subst D
    refine ⟨boolZeroDistortionJoint, boolZeroDistortionJoint_feasible, ?_, ?_⟩
    · have h := (boolean_zero_exact _ boolZeroDistortionJoint_feasible).2
      simpa only [Real.binEntropy_zero, sub_zero] using h
    · intro K hK
      rw [(boolean_zero_exact _ hK).1]
  · by_cases hh : D = (1:ℝ)/2
    · subst D
      obtain ⟨J,hJ,hI,hmin⟩ := half_or_larger_exact ((1:ℝ)/2) le_rfl
      refine ⟨J,hJ,?_,hmin⟩
      have hEntropy : Real.binEntropy ((1:ℝ)/2) = Real.log 2 :=
        Real.binEntropy_eq_log_two.mpr (by norm_num)
      rw [hI,hEntropy,sub_self]
    · exact boolean_interior_exact_minimum D (lt_of_le_of_ne h0 (Ne.symm hz))
        (lt_of_le_of_ne hhalf hh)

/-- Exact dual value at the strict-interior finite multiplier. -/
theorem boolean_interior_dual_exact
    (D : ℝ) (h0 : 0 < D) (hhalf : D < (1:ℝ)/2) :
    rateDistortionDualValue (FiniteLaw.uniform : FiniteLaw Bool)
      boolHammingDistortion D (interiorMultiplier D) =
        Real.log 2 - Real.binEntropy D := by
  have h1 : D ≤ 1 := by linarith
  let J := symmetricJoint D h0.le h1
  have hJ := symmetricJoint_feasible D h0.le h1
  apply le_antisymm
  · have h := rateDistortionDual_le_feasible_information
      (FiniteLaw.uniform : FiniteLaw Bool) boolHammingDistortion D
      (interiorMultiplier D) boolHammingDistortion_nonneg
      (interiorMultiplier_pos D h0 hhalf).le J hJ
    simpa [J, symmetricJoint_information] using h
  · unfold rateDistortionDualValue
    refine le_csInf ?_ ?_
    · exact ⟨rateDistortionLagrangian J boolHammingDistortion
        (interiorMultiplier D) - interiorMultiplier D * D, J, hJ.1, rfl⟩
    · rintro value ⟨K,hfair,rfl⟩
      have h := boolean_lagrangian_lower K hfair D h0 hhalf
      rw [boolean_rate_algebra]
      unfold rateDistortionLagrangian
      linarith

/-- Quantitative one-sided divergence. No finite endpoint multiplier is inferred
from Lean's totalized real log at zero. -/
theorem interiorMultiplier_unbounded_near_zero :
    ∀ M : ℝ, ∃ δ : ℝ, 0 < δ ∧
      ∀ D : ℝ, 0 < D → D < δ → M < interiorMultiplier D := by
  intro M
  let δ : ℝ := min (1/4) (Real.exp (-M-Real.log 2))
  refine ⟨δ, lt_min (by norm_num) (Real.exp_pos _), ?_⟩
  intro D h0 hδ
  have hquarter : D < (1:ℝ)/4 := lt_of_lt_of_le hδ (min_le_left _ _)
  have hexp : D < Real.exp (-M-Real.log 2) :=
    lt_of_lt_of_le hδ (min_le_right _ _)
  have hlogD : Real.log D < -M-Real.log 2 := by
    simpa only [Real.log_exp] using Real.log_lt_log h0 hexp
  have hlogC : -Real.log 2 ≤ Real.log (1-D) := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 1/2)
      (show (1:ℝ)/2 ≤ 1-D by linarith)
    simpa [Real.log_div] using h
  unfold interiorMultiplier
  linarith

/-- The totalized value differs from the right-hand limiting behavior. -/
theorem interiorMultiplier_zero_totalized : interiorMultiplier 0 = 0 := by
  simp [interiorMultiplier]

end FairBoolean

end FEP.VariationalDuality

/-! ### Finite rate-distortion strong duality under strict feasibility
The actual finite-law upper image supplies convexity and boundary geometry.
Nonnegative distortion and a strictly feasible law yield attained primal/dual
extrema and complementary slackness. No full-support or uniqueness claim.
-/
set_option autoImplicit false
open FEP FEP.VariationalDuality
open scoped BigOperators
namespace FEP.VariationalDuality
namespace RateDistortionGeometry
variable {ι : Type*} [Fintype ι]

/-- Homogeneous conditional-entropy contribution of one nonnegative column.
The algebraic definition is total on real vectors. -/
noncomputable def columnEntropy (x : ι → ℝ) : ℝ :=
  (∑ i, Real.negMulLog (x i)) - Real.negMulLog (∑ i, x i)

/-- This identity includes zero scaling and zero coordinates. -/
theorem columnEntropy_smul (c : ℝ) (x : ι → ℝ) :
    columnEntropy (c • x) = c * columnEntropy x := by
  unfold columnEntropy
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  simp_rw [Real.negMulLog_mul]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- Concavity on normalized nonnegative columns uses scalar entropy concavity;
no positivity or logarithm-of-zero premise is needed. -/
theorem normalized_columnEntropy_concave (x y : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hsx : ∑ i, x i = 1) (hsy : ∑ i, y i = 1)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * columnEntropy x + b * columnEntropy y ≤ columnEntropy (a • x + b • y) := by
  have hsum : ∑ i, (a • x + b • y) i = 1 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsx, hsy, mul_one, hab]
  have hpoint : ∀ i, a * Real.negMulLog (x i) + b * Real.negMulLog (y i) ≤
      Real.negMulLog ((a • x + b • y) i) := by
    intro i
    exact Real.concaveOn_negMulLog.2 (hx i) (hy i) ha hb hab
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpoint i)
  simpa only [columnEntropy, hsx, hsy, hsum, Real.negMulLog_one, sub_zero,
    Finset.sum_add_distrib, ← Finset.mul_sum] using h
/-- A nonnegative zero-mass column is exactly the zero vector. -/
theorem column_eq_zero_of_sum_zero (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hs : ∑ i, x i = 0) : x = 0 := by
  classical
  funext i
  have hi : x i ≤ ∑ j, x j := Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)
  exact le_antisymm (hi.trans (le_of_eq hs)) (hx i)

/-- Conditional column entropy is superadditive, including zero-mass columns. -/
theorem columnEntropy_superadd (x y : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    columnEntropy x + columnEntropy y ≤ columnEntropy (x + y) := by
  by_cases hx0 : (∑ i, x i) = 0
  · have hxeq := column_eq_zero_of_sum_zero x hx hx0
    simp [hxeq, columnEntropy]
  by_cases hy0 : (∑ i, y i) = 0
  · have hyeq := column_eq_zero_of_sum_zero y hy hy0
    simp [hyeq, columnEntropy]
  let sx : ℝ := ∑ i, x i
  let sy : ℝ := ∑ i, y i
  let t : ℝ := sx + sy
  have hsx : 0 < sx := lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => hx i)) (Ne.symm hx0)
  have hsy : 0 < sy := lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => hy i)) (Ne.symm hy0)
  have ht : 0 < t := add_pos hsx hsy
  have hnx : ∀ i, 0 ≤ (sx⁻¹ • x) i := fun i =>
    mul_nonneg (inv_nonneg.mpr (le_of_lt hsx)) (hx i)
  have hny : ∀ i, 0 ≤ (sy⁻¹ • y) i := fun i =>
    mul_nonneg (inv_nonneg.mpr (le_of_lt hsy)) (hy i)
  have hsumx : ∑ i, (sx⁻¹ • x) i = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ (ne_of_gt hsx)
  have hsumy : ∑ i, (sy⁻¹ • y) i = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ (ne_of_gt hsy)
  have hab : sx / t + sy / t = 1 := by
    rw [← add_div]
    exact div_self (ne_of_gt ht)
  have hn := normalized_columnEntropy_concave (sx⁻¹ • x) (sy⁻¹ • y)
    hnx hny hsumx hsumy (sx / t) (sy / t)
    (div_nonneg (le_of_lt hsx) (le_of_lt ht))
    (div_nonneg (le_of_lt hsy) (le_of_lt ht)) hab
  have hm : (sx / t) • (sx⁻¹ • x) + (sy / t) • (sy⁻¹ • y) = t⁻¹ • (x + y) := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [ne_of_gt hsx, ne_of_gt hsy, ne_of_gt ht]
  rw [hm] at hn
  simp only [columnEntropy_smul] at hn
  have hcx : (sx / t) * sx⁻¹ = t⁻¹ := by
    field_simp [ne_of_gt hsx, ne_of_gt ht]
  have hcy : (sy / t) * sy⁻¹ = t⁻¹ := by
    field_simp [ne_of_gt hsy, ne_of_gt ht]
  rw [← mul_assoc, hcx, ← mul_assoc, hcy, ← mul_add] at hn
  exact (mul_le_mul_iff_right₀ (inv_pos.mpr ht)).mp hn

/-- Homogeneity and superadditivity give concavity on the entire nonnegative cone. -/
theorem columnEntropy_concave_nonnegative :
    ConcaveOn ℝ {x : ι → ℝ | ∀ i, 0 ≤ x i} columnEntropy := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy a b ha hb _hab i
    exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  · intro x hx y hy a b ha hb _hab
    have h := columnEntropy_superadd (a • x) (b • y)
      (fun i => mul_nonneg ha (hx i)) (fun i => mul_nonneg hb (hy i))
    simpa only [columnEntropy_smul, smul_eq_mul] using h

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Exact finite entropy identity; it includes zero rows and columns. -/
theorem information_eq_rowEntropy_sub_columns (x : α × β → ℝ) :
    mutualInformationOfMasses x =
      (∑ u : α, Real.negMulLog (∑ v : β, x (u, v))) -
        ∑ v : β, columnEntropy (fun u : α => x (u, v)) := by
  have hswap : (∑ xy : α × β, Real.negMulLog (x xy)) =
      ∑ v : β, ∑ u : α, Real.negMulLog (x (u, v)) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  unfold mutualInformationOfMasses columnEntropy
  rw [Finset.sum_sub_distrib, ← hswap]
  ring

/-- Actual entropy-form mutual information is convex at fixed first marginal.
The domain is the maintained finite-law mass carrier, with zero distortion;
no full-support condition or supplied convexity certificate is assumed. -/
theorem convexOn_information_fixed_source (p : FiniteLaw α) :
    ConvexOn ℝ (rateDistortionFeasibleMasses (β := β) p (fun _ _ => 0) 0)
      (mutualInformationOfMasses : (α × β → ℝ) → ℝ) := by
  have hconv : Convex ℝ
      (rateDistortionFeasibleMasses (β := β) p (fun _ _ => 0) 0) := by
    intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · intro xy
      exact add_nonneg (mul_nonneg ha (hx.1 xy)) (mul_nonneg hb (hy.1 xy))
    · intro u
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      rw [hx.2.1 u, hy.2.1 u, ← add_mul, hab, one_mul]
    · simp
  refine ⟨hconv, ?_⟩
  intro x hx y hy a b ha hb hab
  have hm := hconv hx hy ha hb hab
  have hc (v : β) :
      a * columnEntropy (fun u : α => x (u, v)) +
        b * columnEntropy (fun u : α => y (u, v)) ≤
      columnEntropy (fun u : α => (a • x + b • y) (u, v)) :=
    columnEntropy_concave_nonnegative.2 (fun u => hx.1 (u, v))
      (fun u => hy.1 (u, v)) ha hb hab
  have hsum := Finset.sum_le_sum (fun v (_ : v ∈ Finset.univ) => hc v)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hMx := information_eq_rowEntropy_sub_columns x
  have hMy := information_eq_rowEntropy_sub_columns y
  have hMm := information_eq_rowEntropy_sub_columns (a • x + b • y)
  simp_rw [hx.2.1] at hMx
  simp_rw [hy.2.1] at hMy
  simp_rw [hm.2.1] at hMm
  rw [hMm, hMx, hMy]
  have hconst : (a + b) * (∑ u : α, Real.negMulLog (p u)) =
      ∑ u : α, Real.negMulLog (p u) := by rw [hab, one_mul]
  simp only [smul_eq_mul]
  nlinarith only [hsum, hconst]

end RateDistortionGeometry
end FEP.VariationalDuality



namespace FEP.VariationalDuality
namespace RateDistortionGeometry
variable {α β : Type*} [Fintype α] [Fintype β]

/-- Coordinate distortion is affine on the existing joint-mass carrier. -/
theorem distortion_affine (d : α → β → ℝ) (x y : α × β → ℝ) (a b : ℝ) :
    (∑ xy, (a • x + b • y) xy * d xy.1 xy.2) =
      a * (∑ xy, x xy * d xy.1 xy.2) +
      b * (∑ xy, y xy * d xy.1 xy.2) := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]

/-- Feasibility is convex without assuming an optimizer, information convexity,
or a duality equation. Zero source rows and output columns remain allowed. -/
theorem convex_feasible (p : FiniteLaw α) (d : α → β → ℝ) (D : ℝ) :
    Convex ℝ (rateDistortionFeasibleMasses p d D) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · intro xy
    exact add_nonneg (mul_nonneg ha (hx.1 xy)) (mul_nonneg hb (hy.1 xy))
  · intro u
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hx.2.1 u, hy.2.1 u, ← add_mul, hab, one_mul]
  · rw [distortion_affine]
    calc
      a * (∑ xy, x xy * d xy.1 xy.2) + b * (∑ xy, y xy * d xy.1 xy.2) ≤
          a * D + b * D := add_le_add
            (mul_le_mul_of_nonneg_left hx.2.2 ha)
            (mul_le_mul_of_nonneg_left hy.2.2 hb)
      _ = D := by rw [← add_mul, hab, one_mul]

/-- Fixed first marginal with no distortion restriction. -/
abbrev FixedSourceMasses (p : FiniteLaw α) : Set (α × β → ℝ) :=
  rateDistortionFeasibleMasses p (fun _ _ => 0) 0

/-- Actual finite information/distortion upper image; zero atoms remain allowed. -/
noncomputable def rateDistortionUpperImage (p : FiniteLaw α)
    (d : α → β → ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ x ∈ FixedSourceMasses (β := β) p,
    (∑ xy, x xy * d xy.1 xy.2) ≤ z.1 ∧ mutualInformationOfMasses x ≤ z.2}

/-- This explicitly conditional theorem does not establish information convexity. -/
theorem convex_upperImage_of_information_convex
    (p : FiniteLaw α) (d : α → β → ℝ)
    (hMI : ConvexOn ℝ (FixedSourceMasses (β := β) p)
      (mutualInformationOfMasses : (α × β → ℝ) → ℝ)) :
    Convex ℝ (rateDistortionUpperImage p d) := by
  intro z hz v hv a b ha hb hab
  obtain ⟨x, hx, hxd, hxi⟩ := hz
  obtain ⟨y, hy, hyd, hyi⟩ := hv
  refine ⟨a • x + b • y, convex_feasible p (fun _ _ => 0) 0 hx hy ha hb hab, ?_, ?_⟩
  · rw [distortion_affine]
    exact add_le_add (mul_le_mul_of_nonneg_left hxd ha)
      (mul_le_mul_of_nonneg_left hyd hb)
  · exact (hMI.2 hx hy ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left hxi ha)
        (mul_le_mul_of_nonneg_left hyi hb))

theorem upperImage_upward_distortion (p : FiniteLaw α) (d : α → β → ℝ)
    (z : ℝ × ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hz : z ∈ rateDistortionUpperImage p d) :
    (z.1 + t, z.2) ∈ rateDistortionUpperImage p d := by
  obtain ⟨x, hx, hxd, hxi⟩ := hz
  exact ⟨x, hx, hxd.trans (le_add_of_nonneg_right ht), hxi⟩

theorem upperImage_upward_information (p : FiniteLaw α) (d : α → β → ℝ)
    (z : ℝ × ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hz : z ∈ rateDistortionUpperImage p d) :
    (z.1, z.2 + t) ∈ rateDistortionUpperImage p d := by
  obtain ⟨x, hx, hxd, hxi⟩ := hz
  exact ⟨x, hx, hxd, hxi.trans (le_add_of_nonneg_right ht)⟩
/-- The coordinate upper image is exactly the existing finite-law image.
No information-convexity or optimizer assumption is needed for this equality. -/
theorem upperImage_iff_joint (p : FiniteLaw α) (d : α → β → ℝ) (z : ℝ × ℝ) :
    z ∈ rateDistortionUpperImage p d ↔
      ∃ J : FiniteLaw (α × β), J.fstMarginal = p ∧
        expectedDistortion J d ≤ z.1 ∧ FEP.FiniteInformation.mutualInformation J ≤ z.2 := by
  constructor
  · rintro ⟨x, hx, hxd, hxi⟩
    let J := rateDistortionLawOfMasses p (fun _ _ => 0) 0 x hx
    refine ⟨J, (rateDistortionLawOfMasses_feasible p (fun _ _ => 0) 0 x hx).1,
      hxd, ?_⟩
    rw [← mutualInformationOfMasses_eq J]
    exact hxi
  · rintro ⟨J, hJ, hD, hI⟩
    have hz : RateDistortionFeasible p (fun _ _ => 0) 0 J :=
      ⟨hJ, by simp [expectedDistortion]⟩
    refine ⟨J.mass, rateDistortionFeasible_mass_mem p (fun _ _ => 0) 0 J hz,
      hD, ?_⟩
    simpa only [mutualInformationOfMasses_eq] using hI

/-- Unconditional convexity of the actual finite-law upper image, including zero atoms. -/
theorem convex_actual_upperImage (p : FiniteLaw α) (d : α → β → ℝ) :
    Convex ℝ (rateDistortionUpperImage p d) :=
  convex_upperImage_of_information_convex p d
    (FEP.VariationalDuality.RateDistortionGeometry.convexOn_information_fixed_source p)

end RateDistortionGeometry
end FEP.VariationalDuality

namespace FEP.VariationalDuality
namespace RateDistortionGeometry
variable {α β : Type*} [Fintype α] [Fintype β]

/-- Any actual fixed-source joint supplies an open quadrant in the upper image. -/
theorem upperImage_nonempty_interior (p : FiniteLaw α) (d : α → β → ℝ)
    (J : FiniteLaw (α × β)) (hJ : J.fstMarginal = p) :
    (interior (rateDistortionUpperImage p d)).Nonempty := by
  let U : Set (ℝ × ℝ) := {z | expectedDistortion J d < z.1 ∧
    FEP.FiniteInformation.mutualInformation J < z.2}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const continuous_snd)
  have hsub : U ⊆ rateDistortionUpperImage p d := by
    intro z hz
    exact (upperImage_iff_joint p d z).2 ⟨J, hJ, le_of_lt hz.1, le_of_lt hz.2⟩
  have hz : (expectedDistortion J d + 1,
      FEP.FiniteInformation.mutualInformation J + 1) ∈ U := by
    constructor <;> dsimp <;> linarith
  refine ⟨(expectedDistortion J d + 1, FEP.FiniteInformation.mutualInformation J + 1), ?_⟩
  exact interior_mono hsub (by rwa [hU.interior_eq])
end RateDistortionGeometry
end FEP.VariationalDuality

namespace FEP.VariationalDuality
namespace RateDistortionGeometry
variable {α β : Type*} [Fintype α] [Fintype β]

/-- An actual feasible information minimizer lies outside the upper-image interior. -/
theorem optimizer_not_interior (p : FiniteLaw α) (d : α → β → ℝ) (D : ℝ)
    (J : FiniteLaw (α × β))
    (hmin : ∀ K, RateDistortionFeasible p d D K →
      FEP.FiniteInformation.mutualInformation J ≤ FEP.FiniteInformation.mutualInformation K) :
    (D, FEP.FiniteInformation.mutualInformation J) ∉
      interior (rateDistortionUpperImage p d) := by
  intro hint
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  have hnear : (D, FEP.FiniteInformation.mutualInformation J - ε / 2) ∈
      Metric.ball (D, FEP.FiniteInformation.mutualInformation J) ε := by
    rw [Metric.mem_ball, Prod.dist_eq]
    simp only [dist_self, Real.dist_eq]
    rw [max_lt_iff]
    constructor
    · exact hε
    · rw [show FEP.FiniteInformation.mutualInformation J - ε / 2 -
          FEP.FiniteInformation.mutualInformation J = -(ε / 2) by ring,
        abs_neg, abs_of_pos (by linarith : 0 < ε / 2)]
      linarith
  obtain ⟨K, hK, hD, hI⟩ := (upperImage_iff_joint p d _).mp (hball hnear)
  have h := hmin K ⟨hK, hD⟩
  linarith

/-- Compactness supplies the actual optimizer and its upper-image boundary point. -/
theorem exists_optimizer_boundary (p : FiniteLaw α) (d : α → β → ℝ) (D : ℝ)
    (hfeasible : ∃ J, RateDistortionFeasible p d D J) :
    ∃ J : FiniteLaw (α × β), RateDistortionFeasible p d D J ∧
      (D, FEP.FiniteInformation.mutualInformation J) ∈ rateDistortionUpperImage p d ∧
      (D, FEP.FiniteInformation.mutualInformation J) ∉
        interior (rateDistortionUpperImage p d) := by
  obtain ⟨J, hJ, hmin⟩ := rateDistortion_exists_minimizer p d D hfeasible
  exact ⟨J, hJ, (upperImage_iff_joint p d _).2 ⟨J, hJ.1, hJ.2, le_rfl⟩,
    optimizer_not_interior p d D J hmin⟩
end RateDistortionGeometry
end FEP.VariationalDuality

namespace FEP.VariationalDuality
namespace RateDistortionGeometry

/-- A lower-bounded full nonnegative ray cannot have negative slope. -/
theorem nonneg_of_bounded_below_ray (a c L : ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → L ≤ c + t * a) : 0 ≤ a := by
  by_contra hn
  have ha : a < 0 := lt_of_not_ge hn
  have hc : L ≤ c := by simpa using h 0 (le_refl 0)
  have hden : 0 < -a := neg_pos.mpr ha
  have ht : 0 ≤ (c - L + 1) / (-a) := div_nonneg (by linarith) hden.le
  have heq := div_mul_cancel₀ (c - L + 1) (ne_of_gt hden)
  have hb := h ((c - L + 1) / (-a)) ht
  nlinarith

/-- Normalize an upward-closed lower support using strict feasibility only.
The support point need not belong to the set; no optimizer is assumed. -/
theorem normalize_lower_support_coefficients
    (C : Set (ℝ × ℝ)) (P : ℝ × ℝ) (a b : ℝ)
    (hupD : ∀ z ∈ C, ∀ t : ℝ, 0 ≤ t → (z.1 + t, z.2) ∈ C)
    (hupR : ∀ z ∈ C, ∀ t : ℝ, 0 ≤ t → (z.1, z.2 + t) ∈ C)
    (hsupport : ∀ z ∈ C, a * P.1 + b * P.2 ≤ a * z.1 + b * z.2)
    (hnonzero : a ≠ 0 ∨ b ≠ 0)
    (hslater : ∃ z ∈ C, z.1 < P.1) :
    0 ≤ a ∧ 0 < b ∧ 0 ≤ a / b ∧
      ∀ z ∈ C, P.2 ≤ z.2 + (a / b) * (z.1 - P.1) := by
  obtain ⟨z₀, hz₀, hstrict⟩ := hslater
  have ha : 0 ≤ a := nonneg_of_bounded_below_ray a
      (a * z₀.1 + b * z₀.2) (a * P.1 + b * P.2) (by
    intro t ht
    have hs := hsupport (z₀.1 + t, z₀.2) (hupD z₀ hz₀ t ht)
    dsimp at hs
    nlinarith)
  have hb : 0 ≤ b := nonneg_of_bounded_below_ray b
      (a * z₀.1 + b * z₀.2) (a * P.1 + b * P.2) (by
    intro t ht
    have hs := hsupport (z₀.1, z₀.2 + t) (hupR z₀ hz₀ t ht)
    dsimp at hs
    nlinarith)
  have hbpos : 0 < b := by
    by_contra hn
    have hbzero : b = 0 := le_antisymm (le_of_not_gt hn) hb
    have hane : a ≠ 0 := hnonzero.resolve_right (by simp [hbzero])
    have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm hane)
    have hs := hsupport z₀ hz₀
    have hm := mul_lt_mul_of_pos_left hstrict hapos
    simp only [hbzero, zero_mul, add_zero] at hs
    linarith
  refine ⟨ha, hbpos, div_nonneg ha hbpos.le, ?_⟩
  intro z hz
  have hs := hsupport z hz
  apply (mul_le_mul_iff_of_pos_right hbpos).mp
  have heq : (a / b) * b = a := div_mul_cancel₀ a (ne_of_gt hbpos)
  calc
    P.2 * b ≤ z.2 * b + a * (z.1 - P.1) := by nlinarith
    _ = (z.2 + (a / b) * (z.1 - P.1)) * b := by
      rw [add_mul]
      congr 1
      calc
        a * (z.1 - P.1) = ((a / b) * b) * (z.1 - P.1) := by rw [heq]
        _ = (a / b) * (z.1 - P.1) * b := by ring

def UpD (C : Set (ℝ × ℝ)) : Prop := ∀ z ∈ C, ∀ t : ℝ, 0 ≤ t → (z.1 + t, z.2) ∈ C
def UpR (C : Set (ℝ × ℝ)) : Prop := ∀ z ∈ C, ∀ t : ℝ, 0 ≤ t → (z.1, z.2 + t) ∈ C
def Lower (C : Set (ℝ × ℝ)) (P : ℝ × ℝ) (a b : ℝ) : Prop :=
  ∀ z ∈ C, a * P.1 + b * P.2 ≤ a * z.1 + b * z.2
def Slater (C : Set (ℝ × ℝ)) (P : ℝ × ℝ) : Prop := ∃ z ∈ C, z.1 < P.1
/-- The actual pinned separation API supplies a nonzero lower supporting normal.
The caller supplies its own convexity/interior proof. -/
theorem nonzero_lower_support (C : Set (ℝ × ℝ)) (P : ℝ × ℝ)
    (hC : Convex ℝ C) (hint : (interior C).Nonempty)
    (hboundary : P ∉ interior C) :
    ∃ f : StrongDual ℝ (ℝ × ℝ), f ≠ 0 ∧ ∀ z ∈ C, f P ≤ f z := by
  have hdis : Disjoint (interior C) ({P} : Set (ℝ × ℝ)) := by
    simpa only [Set.disjoint_singleton_right] using hboundary
  obtain ⟨f, u, hf, hCs, hp⟩ := geometric_hahn_banach_of_nonempty_interior
    hC (convex_singleton P) hdis hint (Set.singleton_nonempty P)
  refine ⟨-f, neg_ne_zero.mpr hf, ?_⟩
  intro z hz
  have hleft := hCs z hz
  have hright := hp P (by simp)
  change -f P ≤ -f z
  linarith

/-- Coordinate coefficients are derived from the real continuous linear map. -/
theorem coefficient_decomposition (f : StrongDual ℝ (ℝ × ℝ)) (d r : ℝ) :
    f (d, r) = d * f (1, 0) + r * f (0, 1) := by
  have h : (d, r) = d • ((1, 0) : ℝ × ℝ) + r • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  rw [h, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]

/-- Nonzero functional support normalizes without attainment or P-membership. -/
theorem normalize_lower_support_functional
    (C : Set (ℝ × ℝ)) (P : ℝ × ℝ) (f : StrongDual ℝ (ℝ × ℝ))
    (hupD : UpD C) (hupR : UpR C)
    (hsupport : ∀ z ∈ C, f P ≤ f z) (hf : f ≠ 0) (hslater : Slater C P) :
    0 ≤ f (1,0) ∧ 0 < f (0,1) ∧ 0 ≤ f (1,0) / f (0,1) ∧
      ∀ z ∈ C, P.2 ≤ z.2 + (f (1,0) / f (0,1)) * (z.1 - P.1) := by
  have expand (z : ℝ × ℝ) : f z = f (1,0) * z.1 + f (0,1) * z.2 := by
    simpa only [mul_comm] using coefficient_decomposition f z.1 z.2
  have hnonzero : f (1,0) ≠ 0 ∨ f (0,1) ≠ 0 := by
    by_contra hn
    have ha : f (1,0) = 0 := by tauto
    have hb : f (0,1) = 0 := by tauto
    apply hf
    apply ContinuousLinearMap.ext
    intro z
    change f z = 0
    rw [expand, ha, hb]
    ring
  apply normalize_lower_support_coefficients C P (f (1,0)) (f (0,1)) hupD hupR
  · intro z hz
    have hs := hsupport z hz
    rw [expand P, expand z] at hs
    exact hs
  · exact hnonzero
  · exact hslater

/-- Separation plus strict feasibility yields a nonnegative scalar support.
Actual rate-distortion geometry is deliberately a caller obligation. -/
theorem scalar_support_from_geometry
    (C : Set (ℝ × ℝ)) (P : ℝ × ℝ)
    (hC : Convex ℝ C) (hint : (interior C).Nonempty)
    (hboundary : P ∉ interior C) (hupD : UpD C) (hupR : UpR C)
    (hslater : Slater C P) :
    ∃ lam : ℝ, 0 ≤ lam ∧ ∀ z ∈ C, P.2 ≤ z.2 + lam * (z.1 - P.1) := by
  obtain ⟨f, hf, hs⟩ := nonzero_lower_support C P hC hint hboundary
  obtain ⟨_, _, hlam, hbound⟩ := normalize_lower_support_functional C P f hupD hupR hs hf hslater
  exact ⟨f (1,0) / f (0,1), hlam, hbound⟩
end RateDistortionGeometry
end FEP.VariationalDuality





namespace FEP.VariationalDuality
namespace RateDistortionGeometry
variable {α β : Type*} [Fintype α] [Fintype β]

/-- Strict actual feasibility produces a nonnegative Lagrange support multiplier. -/
theorem actual_slater_support (p : FiniteLaw α) (d : α → β → ℝ) (D : ℝ)
    (J : FiniteLaw (α × β))
    (hmin : ∀ K, RateDistortionFeasible p d D K →
      FEP.FiniteInformation.mutualInformation J ≤ FEP.FiniteInformation.mutualInformation K)
    (hslater : ∃ K : FiniteLaw (α × β), K.fstMarginal = p ∧ expectedDistortion K d < D) :
    ∃ lam : ℝ, 0 ≤ lam ∧ ∀ K : FiniteLaw (α × β), K.fstMarginal = p →
      FEP.FiniteInformation.mutualInformation J ≤
        FEP.FiniteInformation.mutualInformation K + lam * (expectedDistortion K d - D) := by
  obtain ⟨K₀, hK₀, hstrict⟩ := hslater
  obtain ⟨lam, hlam, hbound⟩ := FEP.VariationalDuality.RateDistortionGeometry.scalar_support_from_geometry
    (rateDistortionUpperImage p d) (D, FEP.FiniteInformation.mutualInformation J)
    (convex_actual_upperImage p d) (upperImage_nonempty_interior p d K₀ hK₀)
    (optimizer_not_interior p d D J hmin)
    (fun z hz t ht => upperImage_upward_distortion p d z t ht hz)
    (fun z hz t ht => upperImage_upward_information p d z t ht hz)
    ⟨(expectedDistortion K₀ d, FEP.FiniteInformation.mutualInformation K₀),
      (upperImage_iff_joint p d _).2 ⟨K₀, hK₀, le_rfl, le_rfl⟩, hstrict⟩
  refine ⟨lam, hlam, ?_⟩
  intro K hK
  exact hbound (expectedDistortion K d, FEP.FiniteInformation.mutualInformation K)
    ((upperImage_iff_joint p d _).2 ⟨K, hK, le_rfl, le_rfl⟩)

/-- Actual finite-law strong duality under strict feasibility; both extrema are
constructed from compactness and separation, with zero atoms allowed. -/
theorem exists_actual_strong_duality (p : FiniteLaw α) (d : α → β → ℝ) (D : ℝ)
    (hd : ∀ x y, 0 ≤ d x y)
    (hslater : ∃ K : FiniteLaw (α × β), K.fstMarginal = p ∧ expectedDistortion K d < D) :
    ∃ J : FiniteLaw (α × β), RateDistortionFeasible p d D J ∧
      (∀ K, RateDistortionFeasible p d D K →
        FEP.FiniteInformation.mutualInformation J ≤ FEP.FiniteInformation.mutualInformation K) ∧
      ∃ lam : ℝ, 0 ≤ lam ∧
        rateDistortionDualValue p d D lam = FEP.FiniteInformation.mutualInformation J := by
  have hfeasible : ∃ K, RateDistortionFeasible p d D K := by
    obtain ⟨K,hK,hD⟩ := hslater
    exact ⟨K,hK,le_of_lt hD⟩
  obtain ⟨J,hJ,hmin⟩ := rateDistortion_exists_minimizer p d D hfeasible
  obtain ⟨lam,hlam,hbound⟩ := actual_slater_support p d D J hmin hslater
  refine ⟨J,hJ,hmin,lam,hlam,le_antisymm
    (rateDistortionDual_le_feasible_information p d D lam hd hlam J hJ) ?_⟩
  unfold rateDistortionDualValue
  apply le_csInf
  · exact ⟨rateDistortionLagrangian J d lam - lam * D,J,hJ.1,rfl⟩
  · rintro value ⟨K,hK,rfl⟩
    have h := hbound K hK
    unfold rateDistortionLagrangian
    nlinarith only [h]
end RateDistortionGeometry
end FEP.VariationalDuality

namespace FEP.VariationalDuality
namespace RateDistortionGeometry
variable {α β : Type*} [Fintype α] [Fintype β]

/-- Strong duality also gives the primal infimum, dual supremum and slackness. -/
theorem actual_primal_dual_extrema (p : FiniteLaw α) (d : α → β → ℝ) (D : ℝ)
    (hd : ∀ x y, 0 ≤ d x y)
    (hslater : ∃ K : FiniteLaw (α × β), K.fstMarginal = p ∧ expectedDistortion K d < D) :
    ∃ J : FiniteLaw (α × β), RateDistortionFeasible p d D J ∧
      ∃ lam : ℝ, 0 ≤ lam ∧
        rateDistortionDualValue p d D lam = FEP.FiniteInformation.mutualInformation J ∧
        lam * (expectedDistortion J d - D) = 0 ∧
        sInf {v : ℝ | ∃ K, RateDistortionFeasible p d D K ∧
          v = FEP.FiniteInformation.mutualInformation K} =
            FEP.FiniteInformation.mutualInformation J ∧
        sSup {v : ℝ | ∃ t : ℝ, 0 ≤ t ∧ v = rateDistortionDualValue p d D t} =
          FEP.FiniteInformation.mutualInformation J := by
  obtain ⟨J,hJ,hmin,lam,hlam,heq⟩ := exists_actual_strong_duality p d D hd hslater
  have hbounded := rateDistortionDual_bddBelow p d D lam hd hlam
  have hdualJ : rateDistortionDualValue p d D lam ≤
      rateDistortionLagrangian J d lam - lam * D :=
    csInf_le hbounded ⟨J,hJ.1,rfl⟩
  have hslack : lam * (expectedDistortion J d - D) = 0 := by
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos hlam (sub_nonpos.mpr hJ.2)
    unfold rateDistortionLagrangian at hdualJ
    rw [heq] at hdualJ
    nlinarith only [hdualJ,hnonpos]
  refine ⟨J,hJ,lam,hlam,heq,hslack,?_,?_⟩
  · apply le_antisymm
    · apply csInf_le
      · exact ⟨0,by rintro v ⟨K,_,rfl⟩; exact FEP.FiniteInformation.mutualInformation_nonneg K⟩
      · exact ⟨J,hJ,rfl⟩
    · apply le_csInf
      · exact ⟨FEP.FiniteInformation.mutualInformation J,J,hJ,rfl⟩
      · rintro v ⟨K,hK,rfl⟩
        exact hmin K hK
  · apply le_antisymm
    · apply csSup_le
      · exact ⟨rateDistortionDualValue p d D lam,lam,hlam,rfl⟩
      · rintro v ⟨t,ht,rfl⟩
        exact rateDistortionDual_le_feasible_information p d D t hd ht J hJ
    · rw [← heq]
      apply le_csSup
      · refine ⟨FEP.FiniteInformation.mutualInformation J,?_⟩
        rintro v ⟨t,ht,rfl⟩
        exact rateDistortionDual_le_feasible_information p d D t hd ht J hJ
      · exact ⟨lam,hlam,rfl⟩
end RateDistortionGeometry
end FEP.VariationalDuality

namespace FEP.VariationalDuality
namespace RateDistortionGeometry
/-- The existing informative fair Boolean quarter-budget problem satisfies
actual Slater and has a positive primal optimum attained by the dual. -/
theorem boolQuarterBudget_actual_dual_optimizer :
    ∃ J : FiniteLaw (Bool × Bool),
      RateDistortionFeasible FiniteLaw.uniform boolHammingDistortion (1 / 4) J ∧
      0 < FEP.FiniteInformation.mutualInformation J ∧
      ∃ lam : ℝ, 0 ≤ lam ∧
        rateDistortionDualValue FiniteLaw.uniform boolHammingDistortion (1 / 4) lam =
          FEP.FiniteInformation.mutualInformation J ∧
        lam * (expectedDistortion J boolHammingDistortion - 1 / 4) = 0 := by
  have hd : ∀ x y : Bool, 0 ≤ boolHammingDistortion x y := by
    intro x y
    simp only [boolHammingDistortion]
    split <;> norm_num
  have hs : ∃ K : FiniteLaw (Bool × Bool), K.fstMarginal = FiniteLaw.uniform ∧
      expectedDistortion K boolHammingDistortion < 1 / 4 := by
    refine ⟨boolZeroDistortionJoint,boolZeroDistortionJoint_feasible.1,?_⟩
    have h := boolZeroDistortionJoint_feasible.2
    linarith
  obtain ⟨J,hJ,lam,hlam,heq,hslack,_,_⟩ := actual_primal_dual_extrema
    (FiniteLaw.uniform : FiniteLaw Bool) boolHammingDistortion (1 / 4) hd hs
  exact ⟨J,hJ,boolFeasible_information_pos (1 / 4) (by norm_num) J hJ,
    lam,hlam,heq,hslack⟩
end RateDistortionGeometry
end FEP.VariationalDuality

namespace FEP.VariationalDuality
namespace RateDistortionGeometry
/-- Zero-distortion zero-budget is a real no-Slater boundary where the
independent law and zero multiplier still attain equal zero values. -/
theorem zeroBudget_zeroDistortion_control :
    let p : FiniteLaw Bool := FiniteLaw.uniform
    let J := p.product (FiniteLaw.pointMass false)
    RateDistortionFeasible p (fun _ _ : Bool => (0 : ℝ)) 0 J ∧
      FEP.FiniteInformation.mutualInformation J = 0 ∧
      rateDistortionDualValue p (fun _ _ : Bool => (0 : ℝ)) 0 0 =
        FEP.FiniteInformation.mutualInformation J ∧
      ¬ (∃ K : FiniteLaw (Bool × Bool), K.fstMarginal = p ∧
        expectedDistortion K (fun _ _ => 0) < 0) := by
  dsimp only
  refine ⟨⟨FiniteLaw.product_fstMarginal _ _,by simp [expectedDistortion]⟩,
    FEP.FiniteInformation.mutualInformation_product_eq_zero _ _,?_,?_⟩
  · rw [rateDistortionDual_zeroMultiplier,
      FEP.FiniteInformation.mutualInformation_product_eq_zero]
  · simp [expectedDistortion]

theorem negativeBudget_infeasible_control :
    ¬ ∃ J : FiniteLaw (Bool × Bool),
      RateDistortionFeasible FiniteLaw.uniform boolHammingDistortion (-1) J :=
  rateDistortion_infeasible_of_negativeBudget _ _ _
    boolHammingDistortion_nonneg (by norm_num)

theorem nonunique_minimizer_control :
    ∃ left right : FiniteLaw (Bool × Bool), left ≠ right ∧
      (RateDistortionFeasible FiniteLaw.uniform boolHammingDistortion (1 / 2) left ∧
        ∀ K, RateDistortionFeasible FiniteLaw.uniform boolHammingDistortion (1 / 2) K →
          FEP.FiniteInformation.mutualInformation left ≤ FEP.FiniteInformation.mutualInformation K) ∧
      (RateDistortionFeasible FiniteLaw.uniform boolHammingDistortion (1 / 2) right ∧
        ∀ K, RateDistortionFeasible FiniteLaw.uniform boolHammingDistortion (1 / 2) K →
          FEP.FiniteInformation.mutualInformation right ≤ FEP.FiniteInformation.mutualInformation K) :=
  boolHalfBudget_distinct_minimizers
end RateDistortionGeometry
end FEP.VariationalDuality

namespace FEP.VariationalDuality
variable {α β : Type*} [Fintype α] [Fintype β]
/-- Mutual information is convex over the actual fixed-source finite-law mass carrier. -/
theorem mutualInformationOfMasses_convexOn_fixedSource (p : FiniteLaw α) :
    ConvexOn ℝ (rateDistortionFeasibleMasses (β := β) p (fun _ _ => 0) 0)
      (mutualInformationOfMasses : (α × β → ℝ) → ℝ) :=
  RateDistortionGeometry.convexOn_information_fixed_source p
end FEP.VariationalDuality


namespace FEP.VariationalDuality
variable {α β : Type*} [Fintype α] [Fintype β]
theorem rateDistortion_exists_slater_dual_optimizer (p : FiniteLaw α) (d : α → β → ℝ) (D : ℝ)
    (hd : ∀ x y, 0 ≤ d x y)
    (hslater : ∃ K : FiniteLaw (α × β), K.fstMarginal = p ∧ expectedDistortion K d < D) :
    ∃ J : FiniteLaw (α × β), RateDistortionFeasible p d D J ∧
      (∀ K, RateDistortionFeasible p d D K →
        FEP.FiniteInformation.mutualInformation J ≤ FEP.FiniteInformation.mutualInformation K) ∧
      ∃ lam : ℝ, 0 ≤ lam ∧
        rateDistortionDualValue p d D lam = FEP.FiniteInformation.mutualInformation J :=
  RateDistortionGeometry.exists_actual_strong_duality p d D hd hslater

theorem rateDistortion_primal_dual_extrema (p : FiniteLaw α) (d : α → β → ℝ) (D : ℝ)
    (hd : ∀ x y, 0 ≤ d x y)
    (hslater : ∃ K : FiniteLaw (α × β), K.fstMarginal = p ∧ expectedDistortion K d < D) :
    ∃ J : FiniteLaw (α × β), RateDistortionFeasible p d D J ∧
      ∃ lam : ℝ, 0 ≤ lam ∧
        rateDistortionDualValue p d D lam = FEP.FiniteInformation.mutualInformation J ∧
        lam * (expectedDistortion J d - D) = 0 ∧
        sInf {v : ℝ | ∃ K, RateDistortionFeasible p d D K ∧
          v = FEP.FiniteInformation.mutualInformation K} =
            FEP.FiniteInformation.mutualInformation J ∧
        sSup {v : ℝ | ∃ t : ℝ, 0 ≤ t ∧ v = rateDistortionDualValue p d D t} =
          FEP.FiniteInformation.mutualInformation J :=
  RateDistortionGeometry.actual_primal_dual_extrema p d D hd hslater
end FEP.VariationalDuality

open scoped Pointwise
namespace FEP.VariationalDuality
namespace RateDistortionGeometry
variable {α β : Type*} [Fintype α] [Fintype β]
/-- Compact actual information/distortion image plus the closed nonnegative
quadrant makes the actual upper image closed, including feasible endpoints. -/
theorem upperImage_closed (p : FiniteLaw α) (d : α → β → ℝ) :
    IsClosed (rateDistortionUpperImage p d) := by
  let F : (α × β → ℝ) → ℝ × ℝ := fun x =>
    (∑ xy, x xy * d xy.1 xy.2, mutualInformationOfMasses x)
  let Q : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ 0 ≤ z.2}
  have hF : Continuous F := by
    apply Continuous.prodMk
    · apply continuous_finsetSum
      intro xy _
      exact (continuous_apply xy).mul continuous_const
    · exact continuous_mutualInformationOfMasses
  have hK := (isCompact_rateDistortionFeasibleMasses (β := β) p (fun _ _ => 0) 0).image hF
  have hQ : IsClosed Q :=
    (isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_const continuous_snd)
  have heq : rateDistortionUpperImage p d = F '' FixedSourceMasses (β := β) p + Q := by
    ext z
    constructor
    · rintro ⟨x,hx,hD,hI⟩
      refine ⟨F x,⟨x,hx,rfl⟩,z-F x,?_,?_⟩
      · exact ⟨sub_nonneg.mpr hD,sub_nonneg.mpr hI⟩
      · exact add_sub_cancel _ _
    · rintro ⟨u,⟨x,hx,rfl⟩,q,hq,rfl⟩
      refine ⟨x,hx,?_,?_⟩
      · exact le_add_of_nonneg_right hq.1
      · exact le_add_of_nonneg_right hq.2
  rw [heq]
  exact hQ.add_left_of_isCompact hK
end RateDistortionGeometry
end FEP.VariationalDuality

namespace FEP.VariationalDuality
namespace RateDistortionGeometry
variable {α β : Type*} [Fintype α] [Fintype β]
/-- Strict separation below the primal optimum normalizes without Slater:
a same-budget feasible point forces the objective coefficient positive. -/
theorem epsilon_dual_lower_bound (p : FiniteLaw α) (d : α → β → ℝ) (D : ℝ)
    (J : FiniteLaw (α × β)) (hJ : RateDistortionFeasible p d D J)
    (hmin : ∀ K, RateDistortionFeasible p d D K →
      FEP.FiniteInformation.mutualInformation J ≤ FEP.FiniteInformation.mutualInformation K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ lam : ℝ, 0 ≤ lam ∧
      FEP.FiniteInformation.mutualInformation J - ε ≤ rateDistortionDualValue p d D lam := by
  let R := FEP.FiniteInformation.mutualInformation J
  let P : ℝ × ℝ := (D,R-ε)
  have hnot : P ∉ rateDistortionUpperImage p d := by
    intro hP
    obtain ⟨K,hK,hD,hI⟩ := (upperImage_iff_joint p d P).mp hP
    have hm := hmin K ⟨hK,hD⟩
    dsimp [P,R] at hI
    linarith
  obtain ⟨f,u,hP,hC⟩ := geometric_hahn_banach_point_closed
    (convex_actual_upperImage p d) (upperImage_closed p d) hnot
  let a := f (1,0)
  let b := f (0,1)
  have expand (z : ℝ × ℝ) : f z = a*z.1+b*z.2 := by
    simpa only [a,b,mul_comm] using
      FEP.VariationalDuality.RateDistortionGeometry.coefficient_decomposition f z.1 z.2
  have hZ : (D,R) ∈ rateDistortionUpperImage p d :=
    (upperImage_iff_joint p d _).2 ⟨J,hJ.1,hJ.2,le_rfl⟩
  have hgap := hP.trans (hC (D,R) hZ)
  rw [expand P,expand (D,R)] at hgap
  have hbε : 0 < b*ε := by dsimp [P] at hgap; nlinarith only [hgap]
  have hb : 0 < b := (mul_pos_iff_of_pos_right hε).mp hbε
  have ha : 0 ≤ a := FEP.VariationalDuality.RateDistortionGeometry.nonneg_of_bounded_below_ray a
    (f (D,R)) (f P) (by
      intro t ht
      have hh := (hP.trans (hC (D+t,R)
        (upperImage_upward_distortion p d (D,R) t ht hZ))).le
      rw [expand P,expand (D+t,R)] at hh
      rw [expand (D,R),expand P]
      dsimp [P] at *
      nlinarith only [hh])
  let lam := a/b
  have hbound (K : FiniteLaw (α × β)) (hK : K.fstMarginal = p) :
      R-ε ≤ FEP.FiniteInformation.mutualInformation K + lam*(expectedDistortion K d-D) := by
    have hs := (hP.trans (hC (expectedDistortion K d,FEP.FiniteInformation.mutualInformation K)
      ((upperImage_iff_joint p d _).2 ⟨K,hK,le_rfl,le_rfl⟩))).le
    rw [expand P,expand _] at hs
    dsimp [P] at hs
    apply (mul_le_mul_iff_of_pos_right hb).mp
    rw [add_mul]
    have heq : lam*(expectedDistortion K d-D)*b = a*(expectedDistortion K d-D) := by
      calc
        lam*(expectedDistortion K d-D)*b = (a/b*b)*(expectedDistortion K d-D) := by dsimp [lam]; ring
        _ = a*(expectedDistortion K d-D) := by rw [div_mul_cancel₀ a (ne_of_gt hb)]
    rw [heq]
    nlinarith only [hs]
  refine ⟨lam,div_nonneg ha hb.le,?_⟩
  unfold rateDistortionDualValue
  apply le_csInf
  · exact ⟨rateDistortionLagrangian J d lam-lam*D,J,hJ.1,rfl⟩
  · rintro value ⟨K,hK,rfl⟩
    have hs := hbound K hK
    unfold rateDistortionLagrangian
    nlinarith only [hs]
end RateDistortionGeometry
end FEP.VariationalDuality

namespace FEP.VariationalDuality
namespace RateDistortionGeometry
variable {α β : Type*} [Fintype α] [Fintype β]
/-- Every nonempty finite nonnegative-distortion problem has equal attained
primal minimum and dual supremum. A finite maximizing multiplier is not asserted. -/
theorem exists_all_feasible_dual_supremum (p : FiniteLaw α) (d : α → β → ℝ) (D : ℝ)
    (hd : ∀ x y, 0 ≤ d x y)
    (hfeasible : ∃ K, RateDistortionFeasible p d D K) :
    ∃ J : FiniteLaw (α × β), RateDistortionFeasible p d D J ∧
      (∀ K, RateDistortionFeasible p d D K →
        FEP.FiniteInformation.mutualInformation J ≤ FEP.FiniteInformation.mutualInformation K) ∧
      sInf {v : ℝ | ∃ K, RateDistortionFeasible p d D K ∧
        v = FEP.FiniteInformation.mutualInformation K} =
          FEP.FiniteInformation.mutualInformation J ∧
      sSup {v : ℝ | ∃ t : ℝ, 0 ≤ t ∧ v = rateDistortionDualValue p d D t} =
        FEP.FiniteInformation.mutualInformation J := by
  obtain ⟨J,hJ,hmin⟩ := rateDistortion_exists_minimizer p d D hfeasible
  let V : Set ℝ := {v | ∃ t : ℝ, 0 ≤ t ∧ v = rateDistortionDualValue p d D t}
  have hV : V.Nonempty := ⟨rateDistortionDualValue p d D 0,0,le_rfl,rfl⟩
  have hb : BddAbove V := by
    refine ⟨FEP.FiniteInformation.mutualInformation J,?_⟩
    rintro v ⟨t,ht,rfl⟩
    exact rateDistortionDual_le_feasible_information p d D t hd ht J hJ
  refine ⟨J,hJ,hmin,?_,?_⟩
  · apply le_antisymm
    · apply csInf_le
      · exact ⟨0,by rintro v ⟨K,_,rfl⟩; exact FEP.FiniteInformation.mutualInformation_nonneg K⟩
      · exact ⟨J,hJ,rfl⟩
    · apply le_csInf
      · exact ⟨FEP.FiniteInformation.mutualInformation J,J,hJ,rfl⟩
      · rintro v ⟨K,hK,rfl⟩
        exact hmin K hK
  · change sSup V = FEP.FiniteInformation.mutualInformation J
    apply le_antisymm
    · apply csSup_le hV
      rintro v ⟨t,ht,rfl⟩
      exact rateDistortionDual_le_feasible_information p d D t hd ht J hJ
    · by_contra h
      have hlt : sSup V < FEP.FiniteInformation.mutualInformation J := lt_of_not_ge h
      let ε := (FEP.FiniteInformation.mutualInformation J-sSup V)/2
      have hε : 0 < ε := by dsimp [ε]; linarith
      obtain ⟨lam,hlam,hlo⟩ := epsilon_dual_lower_bound p d D J hJ hmin ε hε
      have hhi : rateDistortionDualValue p d D lam ≤ sSup V :=
        le_csSup hb ⟨lam,hlam,rfl⟩
      dsimp [ε] at hlo
      linarith

/-- The actual fair-Boolean zero-budget boundary has dual supremum log2;
no Slater condition or finite dual optimizer is introduced. -/
theorem boolZeroBudget_dual_supremum :
    sSup {v : ℝ | ∃ t : ℝ, 0 ≤ t ∧
      v = rateDistortionDualValue (FiniteLaw.uniform : FiniteLaw Bool)
        boolHammingDistortion 0 t} = Real.log 2 := by
  obtain ⟨J,hJ,_,_,hSup⟩ := exists_all_feasible_dual_supremum
    (FiniteLaw.uniform : FiniteLaw Bool) boolHammingDistortion 0
    boolHammingDistortion_nonneg ⟨boolZeroDistortionJoint,boolZeroDistortionJoint_feasible⟩
  exact hSup.trans (FairBoolean.boolean_zero_exact J hJ).2
end RateDistortionGeometry
end FEP.VariationalDuality

namespace FEP.VariationalDuality
namespace RateDistortionGeometry
/-- General finite dual-supremum equality recovers the complete maintained
fair-Boolean natural-log rate curve, including both closed endpoints. -/
theorem boolClosedBudget_dual_supremum (D : ℝ) (h0 : 0 ≤ D) (hhalf : D ≤ (1:ℝ)/2) :
    sSup {v : ℝ | ∃ t : ℝ, 0 ≤ t ∧
      v = rateDistortionDualValue (FiniteLaw.uniform : FiniteLaw Bool)
        boolHammingDistortion D t} = Real.log 2 - Real.binEntropy D := by
  obtain ⟨K,hK,hvalue,hKmin⟩ := FairBoolean.boolean_closed_exact_minimum D h0 hhalf
  obtain ⟨J,hJ,hJmin,_,hSup⟩ := exists_all_feasible_dual_supremum
    (FiniteLaw.uniform : FiniteLaw Bool) boolHammingDistortion D
    boolHammingDistortion_nonneg ⟨K,hK⟩
  have heq : FEP.FiniteInformation.mutualInformation J =
      FEP.FiniteInformation.mutualInformation K :=
    le_antisymm (hJmin K hK) (hKmin J hJ)
  exact hSup.trans (heq.trans hvalue)
end RateDistortionGeometry
end FEP.VariationalDuality

namespace FEP.VariationalDuality
variable {α β : Type*} [Fintype α] [Fintype β]
theorem rateDistortion_exists_minimizer_and_dual_supremum (p : FiniteLaw α) (d : α → β → ℝ) (D : ℝ)
    (hd : ∀ x y, 0 ≤ d x y)
    (hfeasible : ∃ K, RateDistortionFeasible p d D K) :
    ∃ J : FiniteLaw (α × β), RateDistortionFeasible p d D J ∧
      (∀ K, RateDistortionFeasible p d D K →
        FEP.FiniteInformation.mutualInformation J ≤ FEP.FiniteInformation.mutualInformation K) ∧
      sInf {v : ℝ | ∃ K, RateDistortionFeasible p d D K ∧
        v = FEP.FiniteInformation.mutualInformation K} =
          FEP.FiniteInformation.mutualInformation J ∧
      sSup {v : ℝ | ∃ t : ℝ, 0 ≤ t ∧ v = rateDistortionDualValue p d D t} =
        FEP.FiniteInformation.mutualInformation J :=
  RateDistortionGeometry.exists_all_feasible_dual_supremum p d D hd hfeasible
/-! ## Finite information projection on an affine face -/

section MomentProjection

open FEP FEP.FiniteInformation Finset InformationTheory
open scoped BigOperators

variable {X J : Type*} [Fintype X] [Fintype J]

/-- Work in the image of the multiplier map. Redundant statistics do not
give a compact sublevel in multiplier coordinates. -/
private noncomputable def momentRows (w : J → X → ℝ) :
    (J → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun c x := ∑ j, c j * w j x
  map_add' c d := by
    funext x
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    funext x
    simp [Finset.mul_sum, mul_assoc]

private noncomputable def momentPartition (r : FiniteLaw X) (v : X → ℝ) : ℝ :=
  ∑ x, r x * Real.exp (v x)

/-- The upper bound follows atom by atom. The zero q-mean converts the
expected slack in these inequalities into a lower bound on each occupied atom.
Masked coordinates are identically zero. -/
private theorem momentPartition_attains (r : FiniteLaw X) (hr : ∀ x, 0 < r x)
    (q : FiniteLaw X) (w : J → X → ℝ) (hw : ∀ j, expectation q (w j) = 0)
    (hz : ∀ j x, q x = 0 → w j x = 0) :
    ∃ v ∈ LinearMap.range (momentRows w), IsMinOn (momentPartition r)
      (LinearMap.range (momentRows w) : Set (X → ℝ)) v := by
  let V := LinearMap.range (momentRows w)
  let S : Set (X → ℝ) := (V : Set (X → ℝ)) ∩ {v | momentPartition r v ≤ 1}
  have hcont : Continuous (momentPartition r) := by
    unfold momentPartition
    fun_prop
  have hclosed : IsClosed S :=
    V.isClosed_of_finiteDimensional.inter (isClosed_le hcont continuous_const)
  have hs : (0 : X → ℝ) ∈ S := by
    refine ⟨V.zero_mem, ?_⟩
    change momentPartition r 0 ≤ 1
    simp [momentPartition, r.sum_one]
  let U := fun x ↦ Real.log (1 / r x)
  let B := expectation q U
  let L := fun x ↦ if q x = 0 then 0 else U x - B / q x
  have hbox : S ⊆ Set.Icc L U := by
    intro v hv
    have hpart : momentPartition r v ≤ 1 := hv.2
    have hu (x) : v x ≤ U x := by
      apply (Real.le_log_iff_exp_le (one_div_pos.mpr (hr x))).mpr
      rw [le_div_iff₀ (hr x), mul_comm]
      exact (Finset.single_le_sum
        (fun a _ ↦ mul_nonneg (r.nonneg a) (Real.exp_pos (v a)).le)
        (mem_univ x)).trans hpart
    refine ⟨?_, hu⟩
    obtain ⟨c, hc⟩ := hv.1
    have hmean : ∑ x, q x * v x = 0 := by
      rw [← hc]
      simp only [momentRows, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j _
      calc
        _ = c j * expectation q (w j) := by
          rw [expectation, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          ring
        _ = 0 := by rw [hw, mul_zero]
    intro x
    by_cases hx : q x = 0
    · have hvx : v x = 0 := by
        rw [← hc]
        simp [momentRows, fun j ↦ hz j x hx]
      simp [L, hx, hvx]
    · have hslack := Finset.single_le_sum
        (fun a _ ↦ mul_nonneg (q.nonneg a) (sub_nonneg.mpr (hu a))) (mem_univ x)
      have hval : ∑ y, q y * (U y - v y) = B := by
        simp only [mul_sub, Finset.sum_sub_distrib, hmean, sub_zero]
        rfl
      rw [hval] at hslack
      have hpos := lt_of_le_of_ne (q.nonneg x) (Ne.symm hx)
      simp only [L, hx, ↓reduceIte]
      rw [sub_le_comm, le_div_iff₀ hpos, mul_comm]
      exact hslack
  obtain ⟨v, hv, hmin⟩ :=
    (isCompact_Icc.of_isClosed_subset hclosed hbox).exists_isMinOn ⟨0, hs⟩ hcont.continuousOn
  refine ⟨v, hv.1, ?_⟩
  intro u hu
  by_cases h : momentPartition r u ≤ 1
  · exact hmin ⟨hu, h⟩
  · exact le_trans hv.2 (le_of_not_ge h)

private theorem momentPartition_stationary (r : FiniteLaw X) (w : J → X → ℝ)
    (v : X → ℝ) (hv : v ∈ LinearMap.range (momentRows w))
    (hmin : IsMinOn (momentPartition r) (LinearMap.range (momentRows w) : Set (X → ℝ)) v)
    (j : J) :
    ∑ x, r x * Real.exp (v x) * w j x = 0 := by
  classical
  have hw : w j ∈ LinearMap.range (momentRows w) := by
    refine ⟨fun i ↦ if i = j then 1 else 0, ?_⟩
    funext x
    simp [momentRows, ite_mul]
  let f : ℝ → ℝ := fun t ↦ momentPartition r (v + t • w j)
  have hloc : IsLocalMin f 0 := by
    apply Filter.Eventually.of_forall
    intro t
    have h : momentPartition r v ≤ momentPartition r (v + t • w j) := hmin ((LinearMap.range (momentRows w)).add_mem hv
      ((LinearMap.range (momentRows w)).smul_mem t hw))
    simpa only [f, zero_smul, add_zero] using h
  apply hloc.hasDerivAt_eq_zero
  unfold f momentPartition
  apply HasDerivAt.fun_sum
  intro x _
  simpa [Function.id_def, mul_assoc] using
    ((((hasDerivAt_id (0 : ℝ)).mul_const (w j x)).const_add (v x)).exp.const_mul (r x))

/-- Derive a normalized tilt on the support of any feasible law q.
Taking q with maximal support gives the projection onto the whole feasible set. -/
theorem supported_moment_tilt (r : FiniteLaw X) (hr : ∀ x, 0 < r x)
    (T : J → X → ℝ) (b : J → ℝ)
    (q : FiniteLaw X) (hqb : ∀ j, expectation q (T j) = b j) :
    ∃ p : FiniteLaw X, (∀ x, 0 < p x ↔ 0 < q x) ∧ (∀ j, expectation p (T j) = b j) ∧
      ∃ (a : ℝ) (c : J → ℝ), ∀ x, 0 < p x →
        Real.log (p x / r x) = a + ∑ j, c j * (T j x - b j) := by
  let w := fun j x ↦ if q x = 0 then 0 else T j x - b j
  have hw (j) : expectation q (w j) = 0 := by
    calc
      _ = ∑ x, (q x * T j x - q x * b j) := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : q x = 0 <;> simp [w, hx, mul_sub]
      _ = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, q.sum_one, one_mul]
        exact sub_eq_zero.mpr (hqb j)
  have hz (j x) (hx : q x = 0) : w j x = 0 := by simp [w, hx]
  obtain ⟨v, hv, hmin⟩ := momentPartition_attains r hr q w hw hz
  let u := fun x ↦ if q x = 0 then 0 else r x * Real.exp (v x)
  have hu (x) : 0 ≤ u x := by
    unfold u
    split
    · exact le_rfl
    · exact mul_nonneg (r.nonneg x) (Real.exp_pos _).le
  let Z := ∑ x, u x
  have hZ : 0 < Z := by
    obtain ⟨x, hx, hpx⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ x, q x ≠ 0 by rw [q.sum_one]; exact one_ne_zero)
    apply Finset.sum_pos' (fun i _ ↦ hu i)
    exact ⟨x, hx, by simpa [u, hpx] using mul_pos (hr x) (Real.exp_pos (v x))⟩
  let p : FiniteLaw X := {
    mass := fun x ↦ u x / Z
    nonneg := fun x ↦ div_nonneg (hu x) hZ.le
    sum_one := by rw [← Finset.sum_div]; exact div_self hZ.ne'
  }
  have hp (x : X) : 0 < p x ↔ 0 < q x := by
    by_cases hx : q x = 0
    · simp [p, u, hx]
    have hx' := lt_of_le_of_ne (q.nonneg x) (Ne.symm hx)
    apply iff_of_true _ hx'
    simpa only [p, u, hx, ↓reduceIte] using div_pos (mul_pos (hr x) (Real.exp_pos (v x))) hZ
  refine ⟨p, hp, ?_, ?_⟩
  · intro j
    have hsum : ∑ x, p x * (T j x - b j) = 0 := by
      calc
        _ = (∑ x, r x * Real.exp (v x) * w j x) / Z := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro x _
          by_cases hx : q x = 0
          · simp [p, u, w, hx]
          · simp only [p, u, w, hx, ↓reduceIte]
            ring
        _ = 0 := by rw [momentPartition_stationary r w v hv hmin j, zero_div]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_one, one_mul]
      at hsum
    exact sub_eq_zero.mp hsum
  · obtain ⟨c, hc⟩ := hv
    refine ⟨-Real.log Z, c, ?_⟩
    intro x hx
    have hqx := ((hp x).mp hx).ne'
    have hlog : p x / r x = Real.exp (v x) / Z := by
      simp only [p, u, hqx, ↓reduceIte]
      field_simp [ne_of_gt (hr x)]
    have hvx : v x = ∑ j, c j * (T j x - b j) := by
      rw [← hc]
      simp [momentRows, w, hqx]
    rw [hlog, Real.log_div (Real.exp_ne_zero _) hZ.ne', Real.log_exp, hvx]
    ring

theorem interior_moment_projection (r : FiniteLaw X) (hr : ∀ x, 0 < r x)
    (T : J → X → ℝ) (b : J → ℝ) (q : FiniteLaw X) (hq : ∀ x, 0 < q x)
    (hqb : ∀ j, expectation q (T j) = b j) :
    ∃ p : FiniteLaw X, (∀ x, 0 < p x) ∧ (∀ j, expectation p (T j) = b j) ∧
      ∃ (a : ℝ) (c : J → ℝ), ∀ x,
        Real.log (p x / r x) = a + ∑ j, c j * (T j x - b j) := by
  obtain ⟨p, hs, hpb, a, c, h⟩ := supported_moment_tilt r hr T b q hqb
  have hp x := (hs x).mpr (hq x)
  exact ⟨p, hp, hpb, a, c, fun x ↦ h x (hp x)⟩

omit [Fintype J] in
/-- Every feasible support contributes to one feasible law. -/
theorem maximal_moment_support [Nonempty X] (T : J → X → ℝ) (b : J → ℝ)
    (hex : ∃ q : FiniteLaw X, ∀ j, expectation q (T j) = b j) :
    ∃ q : FiniteLaw X, (∀ j, expectation q (T j) = b j) ∧ ∀ x, 0 < q x ↔
      ∃ z : FiniteLaw X, (∀ j, expectation z (T j) = b j) ∧ 0 < z x := by
  classical
  obtain ⟨q₀, h₀⟩ := hex
  let feasible := fun q : FiniteLaw X ↦ ∀ j, expectation q (T j) = b j
  have hs (x : X) : ∃ z : FiniteLaw X, feasible z ∧
      ((∃ q : FiniteLaw X, feasible q ∧ 0 < q x) → 0 < z x) := by
    by_cases h : ∃ q : FiniteLaw X, feasible q ∧ 0 < q x
    · obtain ⟨z, hz, hzx⟩ := h
      exact ⟨z, hz, fun _ ↦ hzx⟩
    · exact ⟨q₀, h₀, fun hx ↦ (h hx).elim⟩
  choose z hz hpos using hs
  let K : FiniteKernel X X := {
    mass := fun x ↦ (z x).mass
    nonneg := fun x ↦ (z x).nonneg
    sum_one := fun x ↦ (z x).sum_one
  }
  let q := K.predictive FiniteLaw.uniform
  have hq (j : J) : expectation q (T j) = b j := by
    simp only [q, expectation, FiniteKernel.predictive_mass, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ x, (FiniteLaw.uniform : FiniteLaw X) x * b j := by
        apply Finset.sum_congr rfl
        intro x _
        rw [← hz x j, expectation, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        exact mul_assoc _ _ _
      _ = _ := by rw [← Finset.sum_mul, FiniteLaw.sum_one, one_mul]
  refine ⟨q, hq, fun x ↦ ⟨fun hx ↦ ⟨q, hq, hx⟩, ?_⟩⟩
  intro hx
  have hux : 0 < (FiniteLaw.uniform : FiniteLaw X) x :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  exact lt_of_lt_of_le (mul_pos hux (hpos x hx))
    (Finset.single_le_sum (fun i _ ↦ mul_nonneg
      ((FiniteLaw.uniform : FiniteLaw X).nonneg i) (K.nonneg i x)) (mem_univ x))

private theorem moment_cross_difference (r p : FiniteLaw X) (hr : ∀ x, 0 < r x)
    (T : J → X → ℝ) (b : J → ℝ) (a : ℝ) (c : J → ℝ)
    (hlog : ∀ x, 0 < p x → Real.log (p x / r x) = a + ∑ j, c j * (T j x - b j))
    (z : FiniteLaw X) (hz : ∀ j, expectation z (T j) = b j)
    (hs : ∀ x, z x ≠ 0 → 0 < p x) :
    finiteKL z r = finiteKL z p + a := by
  rw [finiteKL_eq_crossEntropy_sub_entropy_of_relativeSupport z r (fun x _ ↦ hr x),
    finiteKL_eq_crossEntropy_sub_entropy_of_relativeSupport z p hs]
  have hd : crossEntropy z r - crossEntropy z p = a := by
    unfold crossEntropy
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ x, (z x * a + ∑ j, c j * (z x * T j x - z x * b j)) := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : z x = 0
        · simp [hx]
        have hl := hlog x (hs x hx)
        rw [Real.log_div (hs x hx).ne' (hr x).ne'] at hl
        calc
          _ = z x * (Real.log (p x) - Real.log (r x)) := by ring
          _ = _ := by
            rw [hl, mul_add, Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro j _
            ring
      _ = a := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, z.sum_one, one_mul,
          Finset.sum_comm, add_eq_left]
        apply Finset.sum_eq_zero
        intro j _
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, z.sum_one,
          one_mul, show ∑ x, z x * T j x = b j from hz j, sub_self, mul_zero]
  linarith

/-- Pythagoras on the active face yields an exact uniqueness test. -/
theorem moment_pythagorean (r p : FiniteLaw X) (hr : ∀ x, 0 < r x)
    (T : J → X → ℝ) (b : J → ℝ) (hp : ∀ j, expectation p (T j) = b j)
    (a : ℝ) (c : J → ℝ)
    (hlog : ∀ x, 0 < p x → Real.log (p x / r x) = a + ∑ j, c j * (T j x - b j))
    (z : FiniteLaw X) (hz : ∀ j, expectation z (T j) = b j)
    (hs : ∀ x, z x ≠ 0 → 0 < p x) :
    finiteKL z r = finiteKL z p + finiteKL p r ∧
      finiteKL p r ≤ finiteKL z r ∧ (finiteKL z r = finiteKL p r ↔ z = p) := by
  have hself := moment_cross_difference r p hr T b a c hlog p hp
    (fun x hx ↦ lt_of_le_of_ne (p.nonneg x) (Ne.symm hx))
  rw [finiteKL_self, zero_add] at hself
  have he := moment_cross_difference r p hr T b a c hlog z hz hs
  rw [← hself] at he
  exact ⟨he, by linarith [finiteKL_nonneg z p], by
    rw [he, add_eq_right, finiteKL_eq_zero_iff]⟩

/-- No strict feasibility or independence of the constraint rows is needed. -/
theorem affine_moment_projection [Nonempty X] (r : FiniteLaw X) (hr : ∀ x, 0 < r x)
    (T : J → X → ℝ) (b : J → ℝ)
    (hex : ∃ q : FiniteLaw X, ∀ j, expectation q (T j) = b j) :
    ∃ p : FiniteLaw X, (∀ j, expectation p (T j) = b j) ∧
      (∀ x, 0 < p x ↔ ∃ q : FiniteLaw X, (∀ j, expectation q (T j) = b j) ∧ 0 < q x) ∧
      (∃ (a : ℝ) (c : J → ℝ), ∀ x, 0 < p x →
        Real.log (p x / r x) = a + ∑ j, c j * (T j x - b j)) ∧
      ∀ z : FiniteLaw X, (∀ j, expectation z (T j) = b j) →
        finiteKL z r = finiteKL z p + finiteKL p r ∧
        finiteKL p r ≤ finiteKL z r ∧ (finiteKL z r = finiteKL p r ↔ z = p) := by
  obtain ⟨q, hq, hqs⟩ := maximal_moment_support T b hex
  obtain ⟨p, hs, hp, a, c, hlog⟩ := supported_moment_tilt r hr T b q hq
  refine ⟨p, hp, fun x ↦ (hs x).trans (hqs x), ⟨a, c, hlog⟩, ?_⟩
  intro z hz
  apply moment_pythagorean r p hr T b hp a c hlog z hz
  intro x hx
  exact (hs x).mpr ((hqs x).mpr ⟨z, hz, lt_of_le_of_ne (z.nonneg x) (Ne.symm hx)⟩)

theorem entropyCertificate_of_interior [Nonempty X]
    (C : List (AffineMomentConstraint X)) (q : FiniteLaw X)
    (hq : ∀ x, 0 < q x) (hc : SatisfiesMomentConstraints q C) :
    ∃ cert : ConstrainedEntropyCertificate X, cert.constraints = C ∧ cert.temperature = 1 := by
  let T := fun j : Fin C.length ↦ (C.get j).statistic
  let b := fun j : Fin C.length ↦ (C.get j).target
  have hu : ∀ x, 0 < (FiniteLaw.uniform : FiniteLaw X) x :=
    fun _ ↦ inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  obtain ⟨p, hp, hpb, a, c, hlog⟩ := interior_moment_projection FiniteLaw.uniform hu T b q
    hq (fun j ↦ hc _ (C.get_mem j))
  have hfeas : SatisfiesMomentConstraints p C := by
    intro constraint h
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp h
    exact hpb j
  let gibbs : GibbsCertificate X := {
    reference := FiniteLaw.uniform
    optimizer := p
    potential := constraintPotential C c
    logPartition := -a
    reference_pos := hu
    optimizer_pos := hp
    log_optimizer := by
      intro x
      have h := hlog x
      rw [Real.log_div (hp x).ne' (hu x).ne'] at h
      change Real.log (p x) = Real.log ((FiniteLaw.uniform : FiniteLaw X) x) +
        (∑ j, c j * (T j x - b j)) - -a
      linarith
  }
  exact ⟨⟨C, c, 1, one_pos, gibbs, rfl, fun _ ↦ (div_one _).symm, hfeas⟩, rfl, rfl⟩

theorem constrainedEntropy_existsUnique_of_interior [Nonempty X]
    (C : List (AffineMomentConstraint X)) (q : FiniteLaw X)
    (hq : ∀ x, 0 < q x) (hc : SatisfiesMomentConstraints q C) :
    ∃ p : FiniteLaw X, SatisfiesMomentConstraints p C ∧
      ∀ z, SatisfiesMomentConstraints z C →
        entropy z ≤ entropy p ∧ (entropy z = entropy p ↔ z = p) := by
  obtain ⟨cert, rfl, _⟩ := entropyCertificate_of_interior C q hq hc
  exact ⟨_, constrainedEntropy_existsUnique_of_certificate cert⟩

/-! ### A duplicated constraint on two bits, in order 00, 01, 10, 11 -/

def bitMoments : Fin 3 → Fin 4 → ℝ :=
  ![![0, 0, 1, 1], ![0, 1, 0, 1], ![0, 0, 1, 1]]

noncomputable def bitMeans : Fin 3 → ℝ := ![1 / 3, 1 / 4, 1 / 3]

noncomputable def bitProjection : FiniteLaw (Fin 4) where
  mass := ![1 / 2, 1 / 6, 1 / 4, 1 / 12]
  nonneg i := by fin_cases i <;> norm_num
  sum_one := by norm_num [Fin.sum_univ_four]

theorem bitProjection_feasible (j : Fin 3) :
    expectation bitProjection (bitMoments j) = bitMeans j := by
  fin_cases j <;> norm_num [expectation, bitProjection, bitMoments, bitMeans, Fin.sum_univ_four]

noncomputable def bitIntercept : ℝ :=
  Real.log 2 - Real.log 2 / 3 - Real.log 3 / 4

def IsBitMultiplier (c : Fin 3 → ℝ) : Prop :=
  ∀ x, Real.log (bitProjection x / (FiniteLaw.uniform : FiniteLaw (Fin 4)) x) =
    bitIntercept + ∑ j, c j * (bitMoments j x - bitMeans j)

theorem bitProjection_two_multipliers :
    let c : Fin 3 → ℝ := ![-Real.log 2, -Real.log 3, 0]
    let d : Fin 3 → ℝ := ![0, -Real.log 3, -Real.log 2]
    c ≠ d ∧ IsBitMultiplier c ∧ IsBitMultiplier d := by
  have h23 : Real.log ((2 : ℝ) / 3) = Real.log 2 - Real.log 3 :=
    Real.log_div (by norm_num) (by norm_num)
  have h13 : Real.log ((1 : ℝ) / 3) = -Real.log 3 := by
    rw [one_div, Real.log_inv]
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have hh := congrFun heq 0
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact (neg_ne_zero.mpr hlog.ne') hh
  all_goals
    intro x
    fin_cases x <;>
      norm_num [bitProjection, FiniteLaw.uniform, bitIntercept, Fin.sum_univ_three,
        bitMoments, bitMeans, h23, h13] <;> ring

theorem bitProjection_minimizes (q : FiniteLaw (Fin 4))
    (hq : ∀ j, expectation q (bitMoments j) = bitMeans j) :
    finiteKL bitProjection FiniteLaw.uniform ≤ finiteKL q FiniteLaw.uniform ∧
      (finiteKL q FiniteLaw.uniform = finiteKL bitProjection FiniteLaw.uniform ↔
        q = bitProjection) := by
  have hu : ∀ i, 0 < (FiniteLaw.uniform : FiniteLaw (Fin 4)) i := by
    intro i
    norm_num [FiniteLaw.uniform]
  have hp : ∀ i, 0 < bitProjection i := by intro i; fin_cases i <;> norm_num [bitProjection]
  exact (moment_pythagorean _ _ hu bitMoments bitMeans bitProjection_feasible
    bitIntercept ![-Real.log 2, -Real.log 3, 0]
    (fun x _ ↦ bitProjection_two_multipliers.2.1 x) q hq (fun x _ ↦ hp x)).2

noncomputable def bitFaceLaw : FiniteLaw (Fin 4) where
  mass := ![3 / 4, 1 / 4, 0, 0]
  nonneg i := by fin_cases i <;> norm_num
  sum_one := by norm_num [Fin.sum_univ_four]

theorem bitFace_forced (q : FiniteLaw (Fin 4)) :
    (∀ j, expectation q (bitMoments j) = ![(0 : ℝ), 1 / 4, 0] j) ↔ q = bitFaceLaw := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have hq := q.sum_one
    norm_num [expectation, bitMoments, Fin.sum_univ_four] at h0 h1 hq
    apply FiniteLaw.ext_mass
    funext i
    fin_cases i <;> norm_num [bitFaceLaw] <;> linarith [q.nonneg 2, q.nonneg 3]
  · rintro rfl j
    fin_cases j <;> norm_num [expectation, bitMoments, bitFaceLaw, Fin.sum_univ_four]

theorem bitFace_no_full_gibbs (g : GibbsCertificate (Fin 4)) :
    ¬ ∀ j, expectation g.optimizer (bitMoments j) = ![(0 : ℝ), 1 / 4, 0] j := by
  intro h
  have hp := g.optimizer_pos 2
  rw [(bitFace_forced _).mp h] at hp
  norm_num [bitFaceLaw] at hp

theorem bitMoments_inconsistent (q : FiniteLaw (Fin 4)) (b : Fin 3 → ℝ)
    (hb : b 0 ≠ b 2) : ¬ ∀ j, expectation q (bitMoments j) = b j := by
  intro h
  apply hb
  rw [← h 0, ← h 2]
  rfl

theorem constrainedKL_projection [Nonempty X]
    (r : FiniteLaw X) (hr : ∀ x, 0 < r x) (C : List (AffineMomentConstraint X))
    (hex : ∃ z, SatisfiesMomentConstraints z C) :
    ∃ p : FiniteLaw X, SatisfiesMomentConstraints p C ∧
      (∀ x, 0 < p x ↔ ∃ q, SatisfiesMomentConstraints q C ∧ 0 < q x) ∧
      (∃ (a : ℝ) (c : Fin C.length → ℝ), ∀ x, 0 < p x →
        Real.log (p x / r x) = a + constraintPotential C c x) ∧
      ∀ z, SatisfiesMomentConstraints z C →
        finiteKL z r = finiteKL z p + finiteKL p r ∧
        finiteKL p r ≤ finiteKL z r ∧ (finiteKL z r = finiteKL p r ↔ z = p) := by
  let T := fun j : Fin C.length ↦ (C.get j).statistic
  let b := fun j : Fin C.length ↦ (C.get j).target
  have heq (q : FiniteLaw X) : SatisfiesMomentConstraints q C ↔
      ∀ j, expectation q (T j) = b j := by
    constructor
    · exact fun h j ↦ h _ (C.get_mem j)
    · intro h constraint hmem
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hmem
      exact h j
  simp_rw [heq] at hex ⊢
  exact affine_moment_projection r hr T b hex

end MomentProjection

/-! ## Donsker–Varadhan duality for arbitrary probability measures -/

section NativeVariational

open MeasureTheory InformationTheory Filter Topology
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A measurable real test with a bound allowed to depend on that test. -/
def BoundedTest (f : Ω → ℝ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ x, |f x| ≤ C

namespace BoundedTest

theorem integrable {f : Ω → ℝ} (hf : BoundedTest f)
    (μ : Measure Ω) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨hm, C, hb⟩ := hf
  apply Integrable.of_bound hm.aestronglyMeasurable C
  exact Filter.Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hb x

theorem exp_integrable {f : Ω → ℝ} (hf : BoundedTest f)
    (μ : Measure Ω) [IsFiniteMeasure μ] : Integrable (fun x ↦ Real.exp (f x)) μ := by
  obtain ⟨hm, C, hb⟩ := hf
  apply Integrable.of_bound hm.exp.aestronglyMeasurable (Real.exp C)
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hb x))

end BoundedTest

/-- Clip the log density, assigning the lower endpoint to zero density. -/
private noncomputable def logTest (n : ℕ) (r : ℝ) : ℝ :=
  if r = 0 then -(n : ℝ) else max (-(n : ℝ)) (min n (Real.log r))

private theorem logTest_bounds (n : ℕ) (r : ℝ) : |logTest n r| ≤ n := by
  rw [abs_le, logTest]
  have hn : -(n : ℝ) ≤ n := by linarith [(Nat.cast_nonneg (α := ℝ) n)]
  split
  · exact ⟨le_rfl, hn⟩
  · exact ⟨le_max_left _ _, max_le hn (min_le_left _ _)⟩

private theorem logTest_bounded (μ ν : Measure Ω) (n : ℕ) :
    BoundedTest (fun x ↦ logTest n (μ.rnDeriv ν x).toReal) := by
  refine ⟨?_, n, fun x ↦ logTest_bounds n _⟩
  have hm := (μ.measurable_rnDeriv ν).ennreal_toReal
  exact Measurable.ite (measurableSet_eq_fun hm measurable_const)
    measurable_const (measurable_const.max (measurable_const.min hm.log))

/-- The Fenchel integrand has its maximum over [-n,n] at the clipped log.
Using the unnormalized exponential avoids subtracting infinite integrals. -/
private theorem logTest_max {r : ℝ} (hr : 0 ≤ r) (n : ℕ) (t : ℝ) (ht : |t| ≤ n) :
    r * t + 1 - Real.exp t ≤ r * logTest n r + 1 - Real.exp (logTest n r) := by
  let u := logTest n r
  obtain ⟨htl, htu⟩ := abs_le.mp ht
  have hsign : (t - u) * (r - Real.exp u) ≤ 0 := by
    by_cases hz : r = 0
    · have hu : u = -(n : ℝ) := by simp [u, logTest, hz]
      rw [hu, hz]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr htl)
        (sub_nonpos.mpr (Real.exp_pos _).le)
    have hr' := lt_of_le_of_ne hr (Ne.symm hz)
    have hn : -(n : ℝ) ≤ n := by linarith [(Nat.cast_nonneg (α := ℝ) n)]
    unfold u logTest
    simp only [hz, ↓reduceIte]
    rcases le_total (Real.log r) (-(n : ℝ)) with h | h
    · rw [min_eq_right (h.trans hn), max_eq_left h]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr htl)
        (sub_nonpos.mpr ((Real.log_le_iff_le_exp hr').mp h))
    · rw [max_eq_right (le_min hn h)]
      rcases le_total (Real.log r) (n : ℝ) with hh | hh
      · rw [min_eq_right hh, Real.exp_log hr', sub_self, mul_zero]
      · rw [min_eq_left hh]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr htu)
          (sub_nonneg.mpr ((Real.le_log_iff_exp_le hr').mp hh))
  have hex := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t - u)) (Real.exp_pos u).le
  rw [← Real.exp_add, add_sub_cancel] at hex
  change _ ≤ r * u + 1 - Real.exp u
  linarith

private noncomputable def klApprox (n : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (r * logTest n r + 1 - Real.exp (logTest n r))

private theorem klApprox_mono {r : ℝ} (hr : 0 ≤ r) : Monotone fun n ↦ klApprox n r := by
  intro m n h
  exact ENNReal.ofReal_le_ofReal (logTest_max hr n _
    ((logTest_bounds m r).trans (Nat.cast_le.mpr h)))

private theorem klFun_le_approx {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal (klFun r) ≤ ⨆ n, klApprox n r := by
  by_cases hz : r = 0
  · subst r
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have hlim : Tendsto (fun n ↦ klApprox n 0) atTop (𝓝 (ENNReal.ofReal (klFun 0))) := by
      simpa [klApprox, logTest, klFun, Function.comp_def] using
        ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (1 : ℝ))).sub h)
    exact le_of_tendsto' hlim fun n ↦ le_iSup (fun k ↦ klApprox k 0) n
  · obtain ⟨n, hn⟩ := exists_nat_gt |Real.log r|
    have hl := abs_le.mp hn.le
    have he : logTest n r = Real.log r := by
      simp [logTest, hz, min_eq_right hl.2, max_eq_right hl.1]
    refine le_trans ?_ (le_iSup (fun k ↦ klApprox k r) n)
    simp [klApprox, he, Real.exp_log (lt_of_le_of_ne hr (Ne.symm hz)), klFun]

noncomputable def boundedTestValue (μ ν : Measure Ω) (f : Ω → ℝ) : ℝ :=
  (∫ x, f x ∂μ) - Real.log (∫ x, Real.exp (f x) ∂ν)

variable (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private theorem approx_integral_le (hac : μ ≪ ν) (n : ℕ) :
    (∫⁻ x, klApprox n (μ.rnDeriv ν x).toReal ∂ν) ≤
      ENNReal.ofReal (boundedTestValue μ ν (fun x ↦ logTest n (μ.rnDeriv ν x).toReal)) := by
  let f := fun x ↦ logTest n (μ.rnDeriv ν x).toReal
  have hf := logTest_bounded μ ν n
  have hr : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * f x) ν :=
    (integrable_toReal_rnDeriv_mul_iff hac).mpr (hf.integrable μ)
  have he : Integrable (fun x ↦ Real.exp (f x)) ν := hf.exp_integrable ν
  have hnonneg : ∀ᵐ x ∂ν, 0 ≤ (μ.rnDeriv ν x).toReal * f x + 1 - Real.exp (f x) := by
    apply Filter.Eventually.of_forall
    intro x
    simpa only [mul_zero, zero_add, Real.exp_zero, sub_self] using
      logTest_max (ENNReal.toReal_nonneg (a := μ.rnDeriv ν x)) n 0 (by simp)
  have hInt : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * f x + 1 - Real.exp (f x)) ν :=
    (hr.add (integrable_const 1)).sub he
  unfold klApprox
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hnonneg]
  apply ENNReal.ofReal_le_ofReal
  change _ ≤ boundedTestValue μ ν f
  have hplus : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * f x + 1) ν := hr.add (integrable_const 1)
  rw [integral_sub hplus he,
    integral_add hr (integrable_const 1), integral_toReal_rnDeriv_mul hac,
    integral_const, probReal_univ, one_smul]
  unfold boundedTestValue
  linarith [Real.log_le_sub_one_of_pos (integral_exp_pos he)]

private theorem test_at_null_set (s : Set Ω) (hs : MeasurableSet s)
    (hν : ν s = 0) (hμ : μ s ≠ 0) (A : ℝ) :
    ∃ f : Ω → ℝ, BoundedTest f ∧ boundedTestValue μ ν f = A := by
  let t := A / μ.real s
  let f := s.indicator (fun _ ↦ t)
  have hsμ : μ.real s ≠ 0 :=
    (ENNReal.toReal_pos hμ (measure_ne_top μ s)).ne'
  refine ⟨f, ⟨measurable_const.indicator hs, |t|, ?_⟩, ?_⟩
  · intro x
    by_cases h : x ∈ s <;> simp [f, h]
  · have hexp : (∫ x, Real.exp (f x) ∂ν) = 1 := by
      have he : (fun x ↦ Real.exp (f x)) =ᵐ[ν] fun _ ↦ (1 : ℝ) := by
        filter_upwards [ae_iff.mpr (show ν {x | ¬ x ∉ s} = 0 by simpa using hν)] with x hx
        simp [f, hx]
      rw [integral_congr_ae he, integral_const, probReal_univ, one_smul]
    rw [boundedTestValue, hexp, Real.log_one, sub_zero]
    unfold f
    rw [integral_indicator hs, setIntegral_const, smul_eq_mul]
    exact mul_div_cancel₀ _ hsμ

/-- Extended KL is the supremum over all individually bounded measurable
tests. Infinite divergence under absolute continuity is included by
monotone convergence of nonnegative integrands. -/
theorem klDiv_eq_iSup_boundedTest :
    klDiv μ ν = ⨆ f : {f : Ω → ℝ // BoundedTest f}, ENNReal.ofReal (boundedTestValue μ ν f) := by
  let V := fun f : {f : Ω → ℝ // BoundedTest f} ↦ ENNReal.ofReal (boundedTestValue μ ν f)
  apply le_antisymm
  · by_cases hac : μ ≪ ν
    · let g := fun (n : ℕ) x ↦ klApprox n (μ.rnDeriv ν x).toReal
      have hgm (n) : Measurable (g n) := by
        have hm := (μ.measurable_rnDeriv ν).ennreal_toReal
        have hf := (logTest_bounded μ ν n).1
        exact (((hm.mul hf).add measurable_const).sub hf.exp).ennreal_ofReal
      have hmono : Monotone g := fun _ _ h x ↦ klApprox_mono ENNReal.toReal_nonneg h
      rw [klDiv_eq_lintegral_klFun_of_ac hac]
      calc
        _ ≤ ∫⁻ x, ⨆ n, g n x ∂ν := lintegral_mono fun _ ↦ klFun_le_approx ENNReal.toReal_nonneg
        _ = ⨆ n, ∫⁻ x, g n x ∂ν := lintegral_iSup hgm hmono
        _ ≤ _ := iSup_le fun n ↦ (approx_integral_le μ ν hac n).trans
          (le_iSup V ⟨_, logTest_bounded μ ν n⟩)
    · have hnull : ∃ s : Set Ω, MeasurableSet s ∧ ν s = 0 ∧ μ s ≠ 0 := by
        by_contra! h
        exact hac (Measure.AbsolutelyContinuous.mk (fun _ hs hn ↦ h _ hs hn))
      obtain ⟨s, hs, hν, hμ⟩ := hnull
      change klDiv μ ν ≤ ⨆ f, V f
      by_cases ht : (⨆ f, V f) = ∞
      · rw [ht]; exact le_top
      obtain ⟨f, hf, he⟩ := test_at_null_set μ ν s hs hν hμ ((⨆ f, V f).toReal + 1)
      have hle : ENNReal.ofReal (boundedTestValue μ ν f) ≤ ⨆ z, V z := le_iSup V ⟨f, hf⟩
      rw [he, ENNReal.ofReal_le_iff_le_toReal ht] at hle
      linarith
  · exact iSup_le fun f ↦ nativeEntropy_le_klDiv μ ν (f.property.integrable μ)
      (f.property.exp_integrable ν)

/-- The real objective, before clipping, detects equality of measures. -/
theorem boundedTest_attains_iff (hfin : klDiv μ ν ≠ ∞) {f : Ω → ℝ} (hf : BoundedTest f) :
    boundedTestValue μ ν f = (klDiv μ ν).toReal ↔ μ = ν.tilted f := by
  obtain ⟨hac, hllr⟩ := klDiv_ne_top_iff.mp hfin
  have hexp := hf.exp_integrable ν
  let : IsProbabilityMeasure (ν.tilted f) := isProbabilityMeasure_tilted hexp
  have ht := klDiv_ne_top (hac.trans (absolutelyContinuous_tilted hexp))
    (integrable_llr_tilted_right hac (hf.integrable μ) hllr hexp)
  have hgap := nativeKL_tilted_gap μ ν hac (hf.integrable μ) hexp hllr
  have hzero : (klDiv μ (ν.tilted f)).toReal = 0 ↔ μ = ν.tilted f := by
    rw [ENNReal.toReal_eq_zero_iff, or_iff_left ht, klDiv_eq_zero_iff]
  rw [← hzero, boundedTestValue]
  constructor <;> intro h <;> linarith

/-- A bounded log-density tilt exists exactly under a two-sided essential
bound on the likelihood ratio. The derivative is finite almost everywhere. -/
theorem bounded_tilt_iff :
    (∃ f, BoundedTest f ∧ μ = ν.tilted f) ↔
      μ ≪ ν ∧ ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
        ∀ᵐ x ∂ν, a ≤ (μ.rnDeriv ν x).toReal ∧ (μ.rnDeriv ν x).toReal ≤ b := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    let Z := ∫ x, Real.exp (f x) ∂ν
    have hZ : 0 < Z := integral_exp_pos (hf.exp_integrable ν)
    obtain ⟨hm, C, hb⟩ := hf
    let D := |C|
    refine ⟨tilted_absolutelyContinuous _ _, Real.exp (-D) / Z, Real.exp D / Z,
      div_pos (Real.exp_pos _) hZ, div_le_div_of_nonneg_right
        (Real.exp_le_exp.mpr (neg_le_self (abs_nonneg _))) hZ.le, ?_⟩
    filter_upwards [rnDeriv_tilted_left_self (μ := ν) hm.aemeasurable] with x hx
    rw [hx, ENNReal.toReal_ofReal (div_pos (Real.exp_pos _) hZ).le]
    have h := abs_le.mp ((hb x).trans (le_abs_self C))
    exact ⟨div_le_div_of_nonneg_right (Real.exp_le_exp.mpr h.1) hZ.le,
      div_le_div_of_nonneg_right (Real.exp_le_exp.mpr h.2) hZ.le⟩
  · rintro ⟨hac, a, b, ha, hab, hb⟩
    let r := fun x ↦ (μ.rnDeriv ν x).toReal
    let g := fun x ↦ max a (min b (r x))
    let f := fun x ↦ Real.log (g x)
    have hm : Measurable f :=
      (measurable_const.max (measurable_const.min
        (μ.measurable_rnDeriv ν).ennreal_toReal)).log
    have hlo (x) : a ≤ g x := le_max_left _ _
    have hhi (x) : g x ≤ b := max_le hab (min_le_left _ _)
    have hf : BoundedTest f := by
      refine ⟨hm, max (-Real.log a) (Real.log b), fun x ↦ abs_le.mpr ⟨?_, ?_⟩⟩
      · exact le_trans (neg_le.mp (le_max_left (-Real.log a) (Real.log b)))
          (Real.log_le_log ha (hlo x))
      · exact (Real.log_le_log (ha.trans_le (hlo x)) (hhi x)).trans (le_max_right _ _)
    have he : (fun x ↦ Real.exp (f x)) =ᵐ[ν] r := by
      filter_upwards [hb] with x hx
      change Real.exp (Real.log (max a (min b (r x)))) = r x
      rw [min_eq_right hx.2, max_eq_right hx.1, Real.exp_log (ha.trans_le hx.1)]
    have hn : (∫ x, Real.exp (f x) ∂ν) = 1 := by
      rw [integral_congr_ae he]
      exact (Measure.integral_toReal_rnDeriv hac).trans probReal_univ
    refine ⟨f, hf, ?_⟩
    calc
      μ = ν.withDensity (μ.rnDeriv ν) := (Measure.withDensity_rnDeriv_eq μ ν hac).symm
      _ = ν.tilted f := by
        apply withDensity_congr_ae
        filter_upwards [he, μ.rnDeriv_lt_top ν] with x hx htop
        change μ.rnDeriv ν x = ENNReal.ofReal (Real.exp (f x) / ∫ y, Real.exp (f y) ∂ν)
        rw [hn, div_one, hx, ENNReal.ofReal_toReal htop.ne]

theorem boundedTest_maximizer_iff (hfin : klDiv μ ν ≠ ∞) :
    (∃ f, BoundedTest f ∧ boundedTestValue μ ν f = (klDiv μ ν).toReal) ↔
      μ ≪ ν ∧ ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
        ∀ᵐ x ∂ν, a ≤ (μ.rnDeriv ν x).toReal ∧ (μ.rnDeriv ν x).toReal ≤ b := by
  rw [← bounded_tilt_iff]
  constructor
  · rintro ⟨f, hf, he⟩
    exact ⟨f, hf, (boundedTest_attains_iff μ ν hfin hf).mp he⟩
  · rintro ⟨f, hf, he⟩
    exact ⟨f, hf, (boundedTest_attains_iff μ ν hfin hf).mpr he⟩

open FEP FEP.FiniteInformation

/-- A proper support inclusion has finite value but no bounded maximizer.
The one-sided density vanishes at the missing atom. -/
theorem boundedTest_point_against_fair :
    let p : FiniteLaw Bool := FiniteLaw.pointMass true
    let q : FiniteLaw Bool := FiniteLaw.uniform
    let actual := finiteWeightMeasure p.mass
    let fair := finiteWeightMeasure q.mass
    klDiv actual fair = ENNReal.ofReal (Real.log 2) ∧
      ¬ ∃ f, BoundedTest f ∧ boundedTestValue actual fair f = Real.log 2 := by
  let p : FiniteLaw Bool := FiniteLaw.pointMass true
  let q : FiniteLaw Bool := FiniteLaw.uniform
  let actual := finiteWeightMeasure p.mass
  let fair := finiteWeightMeasure q.mass
  let : IsProbabilityMeasure actual := finiteWeightMeasure_probability _ p.nonneg p.sum_one
  let : IsProbabilityMeasure fair := finiteWeightMeasure_probability _ q.nonneg q.sum_one
  have hkl : klDiv actual fair = ENNReal.ofReal (Real.log 2) := by
    rw [klDiv_finiteWeightMeasure _ _ p.nonneg q.nonneg
      (by intro x _; norm_num [q, FiniteLaw.uniform])]
    congr 1
    norm_num [Fintype.sum_bool, p, q, FiniteLaw.pointMass, FiniteLaw.uniform, klFun]
    ring
  refine ⟨hkl, ?_⟩
  rintro ⟨f, hf, he⟩
  have hfin : klDiv actual fair ≠ ∞ := hkl ▸ ENNReal.ofReal_ne_top
  have htilt := (boundedTest_attains_iff actual fair hfin hf).mp (by
    rw [hkl, ENNReal.toReal_ofReal (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le]
    exact he)
  have himpossible : actual {false} = 0 := by
    simp [actual, finiteWeightMeasure_singleton, p, FiniteLaw.pointMass]
  rw [htilt] at himpossible
  have hzero := absolutelyContinuous_tilted (hf.exp_integrable fair) himpossible
  norm_num [fair, finiteWeightMeasure_singleton, q, FiniteLaw.uniform] at hzero

/-- The unnormalized density of the biased bit is three at true and
one at false. The same test gives a spurious clipped tie for equal laws. -/
theorem boundedTest_biased_and_clipped :
    let fair := ((1 / 2 : NNReal) • Measure.dirac true +
      (1 / 2 : NNReal) • Measure.dirac false : Measure Bool)
    let f := fun b : Bool ↦ if b then Real.log 3 else 0
    BoundedTest f ∧
      boundedTestValue (fair.tilted f) fair f = (klDiv (fair.tilted f) fair).toReal ∧
      boundedTestValue fair fair f < 0 ∧
      ENNReal.ofReal (boundedTestValue fair fair f) = klDiv fair fair := by
  let fair := ((1 / 2 : NNReal) • Measure.dirac true +
    (1 / 2 : NNReal) • Measure.dirac false : Measure Bool)
  let f := fun b : Bool ↦ if b then Real.log 3 else 0
  let : IsProbabilityMeasure fair := ⟨by
    norm_num [fair]
    exact ENNReal.inv_two_add_inv_two⟩
  have hf : BoundedTest f := by
    refine ⟨by fun_prop, |Real.log 3|, ?_⟩
    intro b
    cases b <;> simp [f]
  let : IsProbabilityMeasure (fair.tilted f) := isProbabilityMeasure_tilted (hf.exp_integrable fair)
  have hfin := klDiv_ne_top (tilted_absolutelyContinuous fair f) (Integrable.of_finite)
  have hi (g : Bool → ℝ) : (∫ b, g b ∂fair) = (g true + g false) / 2 := by
    unfold fair
    rw [integral_add_measure (Integrable.of_finite) (Integrable.of_finite)]
    norm_num [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
    ring
  have hneg : boundedTestValue fair fair f < 0 := by
    have hl : Real.log 3 < Real.log (2 * 2) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_mul (by norm_num) (by norm_num)] at hl
    rw [boundedTestValue, hi, hi]
    norm_num [f, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    linarith
  exact ⟨hf, (boundedTest_attains_iff _ _ hfin hf).mpr rfl, hneg,
    (ENNReal.ofReal_eq_zero.mpr hneg.le).trans (klDiv_self fair).symm⟩

theorem singular_boundedTest_sup :
    (⨆ f : {f : Bool → ℝ // BoundedTest f},
      ENNReal.ofReal (boundedTestValue (Measure.dirac true) (Measure.dirac false) f)) = ∞ := by
  rw [← klDiv_eq_iSup_boundedTest]
  apply klDiv_of_not_ac
  intro h
  have hh := h (show (Measure.dirac false : Measure Bool) {true} = 0 by simp)
  simp at hh

end NativeVariational

/-! ## Alternating marginal rescaling on a positive rectangle -/

namespace Sinkhorn

open FEP FEP.FiniteInformation Finset Filter Topology

variable {X Y : Type*} [Fintype X] [Fintype Y]

noncomputable def rowStep (a : FiniteLaw X) (g : X × Y → ℝ) (z : X × Y) : ℝ :=
  g z * (a z.1 / ∑ j, g (z.1, j))

noncomputable def colStep (b : FiniteLaw Y) (g : X × Y → ℝ) (z : X × Y) : ℝ :=
  g z * (b z.2 / ∑ i, g (i, z.2))

/-- Start from the reference. Odd indices follow a row update. -/
noncomputable def iterate (r : FiniteLaw (X × Y)) (a : FiniteLaw X) (b : FiniteLaw Y) :
    ℕ → X × Y → ℝ
  | 0 => r.mass
  | n + 1 => if n % 2 = 0 then rowStep a (iterate r a b n) else colStep b (iterate r a b n)

theorem iterate_row (r : FiniteLaw (X × Y)) (a : FiniteLaw X) (b : FiniteLaw Y) (k : ℕ) :
    iterate r a b (2 * k + 1) = rowStep a (iterate r a b (2 * k)) := by
  rw [iterate]
  simp

theorem iterate_col (r : FiniteLaw (X × Y)) (a : FiniteLaw X) (b : FiniteLaw Y) (k : ℕ) :
    iterate r a b (2 * k + 2) = colStep b (iterate r a b (2 * k + 1)) := by
  rw [iterate]
  simp [Nat.add_mod]

theorem rowStep_sum (a : FiniteLaw X) (g : X × Y → ℝ)
    (hg : ∀ i, 0 < ∑ j, g (i, j)) (i : X) :
    ∑ j, rowStep a g (i, j) = a i := by
  simp only [rowStep, ← Finset.sum_mul]
  exact mul_div_cancel₀ _ (hg i).ne'

theorem colStep_sum (b : FiniteLaw Y) (g : X × Y → ℝ)
    (hg : ∀ j, 0 < ∑ i, g (i, j)) (j : Y) :
    ∑ i, colStep b g (i, j) = b j := by
  simp only [colStep, ← Finset.sum_mul]
  exact mul_div_cancel₀ _ (hg j).ne'

noncomputable def tv {Z : Type*} [Fintype Z] (p q : FiniteLaw Z) : ℝ :=
  (∑ z, |p z - q z|) / 2

variable [Nonempty X] [Nonempty Y]
variable (r : FiniteLaw (X × Y)) (a : FiniteLaw X) (b : FiniteLaw Y)
variable (hr : ∀ z, 0 < r z) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)

include hr ha hb in
theorem iterate_pos (n : ℕ) (z : X × Y) : 0 < iterate r a b n z := by
  induction n generalizing z with
  | zero => exact hr z
  | succ n ih =>
    rw [iterate]
    split
    · exact mul_pos (ih z) (div_pos (ha z.1)
        (Finset.sum_pos (fun j _ ↦ ih (z.1, j)) Finset.univ_nonempty))
    · exact mul_pos (ih z) (div_pos (hb z.2)
        (Finset.sum_pos (fun i _ ↦ ih (i, z.2)) Finset.univ_nonempty))

include hr ha hb in
theorem iterate_sum (n : ℕ) : ∑ z, iterate r a b n z = 1 := by
  cases n with
  | zero => exact r.sum_one
  | succ n =>
    have h := iterate_pos r a b hr ha hb n
    rw [iterate, Fintype.sum_prod_type]
    split
    · simp_rw [rowStep_sum a _ (fun i ↦ Finset.sum_pos
        (fun j _ ↦ h (i, j)) Finset.univ_nonempty)]
      exact a.sum_one
    · rw [Finset.sum_comm]
      simp_rw [colStep_sum b _ (fun j ↦ Finset.sum_pos
        (fun i _ ↦ h (i, j)) Finset.univ_nonempty)]
      exact b.sum_one

/-- Positive inputs make each actual iterate a normalized finite law. -/
noncomputable def law (hr : ∀ z, 0 < r z) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (n : ℕ) : FiniteLaw (X × Y) where
  mass := iterate r a b n
  nonneg z := (iterate_pos r a b hr ha hb n z).le
  sum_one := iterate_sum r a b hr ha hb n

theorem odd_marginal (k : ℕ) : (law r a b hr ha hb (2 * k + 1)).fstMarginal = a := by
  apply FiniteLaw.ext_mass
  funext i
  change ∑ j, iterate r a b (2 * k + 1) (i, j) = a i
  rw [iterate_row]
  exact rowStep_sum a _ (fun x ↦ Finset.sum_pos (fun y _ ↦ iterate_pos r a b hr ha hb
    (2 * k) (x, y)) Finset.univ_nonempty) i

theorem even_marginal (k : ℕ) : (law r a b hr ha hb (2 * k + 2)).sndMarginal = b := by
  apply FiniteLaw.ext_mass
  funext j
  change ∑ i, iterate r a b (2 * k + 2) (i, j) = b j
  rw [iterate_col]
  exact colStep_sum b _ (fun y ↦ Finset.sum_pos (fun x _ ↦ iterate_pos r a b hr ha hb
    (2 * k + 1) (x, y)) Finset.univ_nonempty) j

section Convergence

variable (p : FiniteLaw (X × Y))

private noncomputable def rowMean (a : FiniteLaw X) (p : FiniteLaw (X × Y))
    (v : Y → ℝ) (i : X) : ℝ :=
  (∑ j, p (i,j) * v j) / a i

private noncomputable def colMean (b : FiniteLaw Y) (p : FiniteLaw (X × Y))
    (d : X → ℝ) (j : Y) : ℝ :=
  b j / ∑ i, p (i,j) / d i

omit [Nonempty X] [Nonempty Y] in
/-- Each row has at least δ weight at the same column j₀. Its conditional
mean thus lies in an interval shorter by the factor 1 − δ. -/
private theorem rowMean_bounds (ha : ∀ i, 0 < a i) (hrow : p.fstMarginal = a)
    (δ : ℝ) (j₀ : Y) (hδ : ∀ i, δ ≤ p (i,j₀) / a i)
    (v : Y → ℝ) (L H : ℝ) (hv : ∀ j, L ≤ v j ∧ v j ≤ H) (i : X) :
    L + δ * (v j₀ - L) ≤ rowMean a p v i ∧
      rowMean a p v i ≤ H - δ * (H - v j₀) := by
  let w := fun j ↦ p (i,j) / a i
  have hw (j) : 0 ≤ w j := div_nonneg (p.nonneg _) (ha i).le
  have hsum : ∑ j, w j = 1 := by
    unfold w
    rw [← Finset.sum_div]
    change p.fstMarginal i / a i = 1
    rw [hrow, div_self (ha i).ne']
  have he : rowMean a p v i = ∑ j, w j * v j := by
    rw [rowMean, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    unfold w
    ring
  have lo : δ * (v j₀ - L) ≤ ∑ j, w j * (v j - L) :=
    (mul_le_mul_of_nonneg_right (hδ i) (sub_nonneg.mpr (hv j₀).1)).trans
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hw j)
        (sub_nonneg.mpr (hv j).1)) (mem_univ j₀))
  have hi : δ * (H - v j₀) ≤ ∑ j, w j * (H - v j) :=
    (mul_le_mul_of_nonneg_right (hδ i) (sub_nonneg.mpr (hv j₀).2)).trans
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hw j)
        (sub_nonneg.mpr (hv j).2)) (mem_univ j₀))
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul] at lo hi
  rw [he]
  constructor <;> linarith

omit [Nonempty X] [Nonempty Y] in
/-- The column correction is a weighted harmonic mean. -/
private theorem colMean_bounds (hb : ∀ j, 0 < b j) (hcol : p.sndMarginal = b)
    (d : X → ℝ) (L H : ℝ) (hL : 0 < L)
    (hd : ∀ i, L ≤ d i ∧ d i ≤ H) (j : Y) :
    L ≤ colMean b p d j ∧ colMean b p d j ≤ H := by
  have hdpos (i) := hL.trans_le (hd i).1
  have hsum : ∑ i, p (i,j) = b j := congrArg (fun q : FiniteLaw Y ↦ q j) hcol
  have hz : 0 < ∑ i, p (i,j) / d i := by
    obtain ⟨i, hi, hpi⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun i _ ↦ p.nonneg (i,j))).mp (hsum.symm ▸ hb j)
    exact Finset.sum_pos' (fun i _ ↦ div_nonneg (p.nonneg _) (hdpos i).le)
      ⟨i, hi, div_pos hpi (hdpos i)⟩
  unfold colMean
  rw [le_div_iff₀ hz, div_le_iff₀ hz, ← hsum, Finset.mul_sum, Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro i _
    exact (mul_le_mul_of_nonneg_right (hd i).1 (div_nonneg (p.nonneg _) (hdpos i).le)).trans
      (mul_div_cancel₀ _ (hdpos i).ne').le
  · apply Finset.sum_le_sum
    intro i _
    exact (mul_div_cancel₀ (p (i,j)) (hdpos i).ne').symm.le.trans
      (mul_le_mul_of_nonneg_right (hd i).2 (div_nonneg (p.nonneg _) (hdpos i).le))

omit [Nonempty X] [Nonempty Y] in
private theorem step_form (g : X × Y → ℝ)
    (u : X → ℝ) (v : Y → ℝ) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (hg : ∀ i j, g (i,j) = p (i,j) * v j / u i) :
    (∀ i j, rowStep a g (i,j) = p (i,j) * v j / rowMean a p v i) ∧
    (∀ i j, colStep b (rowStep a g) (i,j) =
      p (i,j) * colMean b p (rowMean a p v) j / rowMean a p v i) := by
  have he (i : X) (j : Y) :
      rowStep a g (i,j) = p (i,j) * v j / rowMean a p v i := by
    simp only [rowStep, hg, ← Finset.sum_div, rowMean]
    rw [div_div_eq_mul_div, div_div_eq_mul_div]
    simp only [div_eq_mul_inv]
    rw [show p (i,j) * v j * (u i)⁻¹ *
        (a i * u i * (∑ j, p (i,j) * v j)⁻¹) =
        p (i,j) * v j * a i * (∑ j, p (i,j) * v j)⁻¹ * ((u i)⁻¹ * u i) by ring,
      inv_mul_cancel₀ (hu i).ne', mul_one]
  refine ⟨he, ?_⟩
  intro i j
  have hs : (∑ x, rowStep a g (x,j)) = (∑ x, p (x,j) / rowMean a p v x) * v j := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [he]
    ring
  change rowStep a g (i,j) * (b j / ∑ x, rowStep a g (x,j)) = _
  rw [hs, he, colMean, ← div_div]
  simp only [div_eq_mul_inv]
  calc
    _ = p (i,j) * (b j * (∑ x, p (x,j) * (rowMean a p v x)⁻¹)⁻¹) *
        (rowMean a p v i)⁻¹ * (v j * (v j)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (hv j).ne', mul_one]

omit [Nonempty X] [Nonempty Y] in
private theorem ratio_bound (m L H : ℝ) (hm : 0 < m) (hl : m ≤ L)
    (i : X) (j : Y) (s t : ℝ) (hs : L ≤ s ∧ s ≤ H) (ht : L ≤ t ∧ t ≤ H) :
    |p (i,j) * s / t - p (i,j)| ≤ (H - L) / m := by
  have ht' := (hm.trans_le hl).trans_le ht.1
  have hdiff : |s - t| ≤ H - L :=
    abs_sub_le_iff.mpr ⟨sub_le_sub hs.2 ht.1, sub_le_sub ht.2 hs.1⟩
  have hrewrite : p (i,j) * s / t - p (i,j) = p (i,j) * (s - t) / t := by
    field_simp
  rw [hrewrite, abs_div, abs_of_pos ht', abs_mul, abs_of_nonneg (p.nonneg _)]
  exact div_le_div₀ (sub_nonneg.mpr (hs.1.trans hs.2))
    ((mul_le_of_le_one_left (abs_nonneg _) (p.mass_le_one (i,j))).trans hdiff) hm (hl.trans ht.1)

omit [Nonempty X] [Nonempty Y] in
include ha hb in
/-- Shrinking intervals for the column factors control both half-steps.
The absolute scale of the factors is never identified. -/
private theorem sweep_bounds (hrow : p.fstMarginal = a) (hcol : p.sndMarginal = b)
    (j₀ : Y) (δ m D : ℝ) (hδ : 0 < δ) (hm : 0 < m)
    (hc : ∀ i, δ ≤ p (i,j₀) / a i)
    (u₀ : X → ℝ) (v₀ : Y → ℝ) (hu₀ : ∀ i, 0 < u₀ i)
    (hv₀ : ∀ j, m ≤ v₀ j ∧ v₀ j ≤ D)
    (hinit : ∀ i j, r (i,j) = p (i,j) * v₀ j / u₀ i) (k : ℕ) :
    ∀ z, |iterate r a b (2 * k + 1) z - p z| ≤ (1 - δ) ^ k * (D - m) / m ∧
      |iterate r a b (2 * k + 2) z - p z| ≤ (1 - δ) ^ k * (D - m) / m := by
  have hstep (v : Y → ℝ) (L H : ℝ) (hl : m ≤ L) (hv : ∀ j, L ≤ v j ∧ v j ≤ H) :
      ∃ l h, L ≤ l ∧ h ≤ H ∧ h - l = (1 - δ) * (H - L) ∧
        (∀ i, l ≤ rowMean a p v i ∧ rowMean a p v i ≤ h) ∧
        (∀ j, l ≤ colMean b p (rowMean a p v) j ∧ colMean b p (rowMean a p v) j ≤ h) := by
    have lo := le_add_of_nonneg_right (a := L) (mul_nonneg hδ.le (sub_nonneg.mpr (hv j₀).1))
    have hi := sub_le_self H (mul_nonneg hδ.le (sub_nonneg.mpr (hv j₀).2))
    have hrow' := rowMean_bounds a p ha hrow δ j₀ hc v L H hv
    exact ⟨_, _, lo, hi, by ring, hrow',
      colMean_bounds b p hb hcol _ _ _ ((hm.trans_le hl).trans_le lo) hrow'⟩
  have hform (n : ℕ) :
      ∃ (u : X → ℝ) (v : Y → ℝ) (L H : ℝ),
        m ≤ L ∧ H - L = (1 - δ) ^ n * (D - m) ∧
        (∀ i, 0 < u i) ∧ (∀ j, L ≤ v j ∧ v j ≤ H) ∧
        ∀ i j, iterate r a b (2 * n) (i,j) = p (i,j) * v j / u i := by
    induction n with
    | zero => exact ⟨u₀, v₀, m, D, le_rfl, by simp, hu₀, hv₀, hinit⟩
    | succ n ih =>
      obtain ⟨u, v, L, H, hl, hgap, hu, hv, hg⟩ := ih
      obtain ⟨l, h, hlo, _, hdiff, hd, hw⟩ := hstep v L H hl hv
      have hs := step_form a b p _ u v hu (fun j ↦ (hm.trans_le hl).trans_le (hv j).1) hg
      refine ⟨rowMean a p v, colMean b p (rowMean a p v), l, h, hl.trans hlo, ?_,
        fun i ↦ ((hm.trans_le hl).trans_le hlo).trans_le (hd i).1, hw, ?_⟩
      · rw [hdiff, hgap, pow_succ]
        ring
      · rw [show 2 * (n + 1) = 2 * n + 2 by omega, iterate_col, iterate_row]
        exact hs.2
  obtain ⟨u, v, L, H, hl, hgap, hu, hv, hg⟩ := hform k
  obtain ⟨l, h, hlo, hhi, _, hd, hw⟩ := hstep v L H hl hv
  have hs := step_form a b p _ u v hu (fun j ↦ (hm.trans_le hl).trans_le (hv j).1) hg
  rintro ⟨i,j⟩
  have hdi := And.intro (hlo.trans (hd i).1) ((hd i).2.trans hhi)
  rw [iterate_col, iterate_row, hs.1 i j, hs.2 i j, ← hgap]
  exact ⟨ratio_bound p m L H hm hl i j _ _ (hv j) hdi,
    ratio_bound p m L H hm hl i j _ _
      ⟨hlo.trans (hw j).1, (hw j).2.trans hhi⟩ hdi⟩

/-- Every entry converges at both parities to the prescribed positive
scaling. Existence of that scaling is a separate projection theorem. -/
theorem tendsto_entry (hr : ∀ z, 0 < r z) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (hrow : p.fstMarginal = a) (hcol : p.sndMarginal = b)
    (u : X → ℝ) (v : Y → ℝ) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (hscale : ∀ i j, p (i,j) = u i * r (i,j) * v j) (z : X × Y) :
    Tendsto (fun n ↦ law r a b hr ha hb n z) atTop (𝓝 (p z)) := by
  let j₀ := Classical.arbitrary Y
  let d := fun i ↦ p (i,j₀) / a i
  obtain ⟨i₀, _, hmin⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
  have hδ : 0 < d i₀ := by
    unfold d
    rw [hscale]
    exact div_pos (mul_pos (mul_pos (hu _) (hr _)) (hv _)) (ha _)
  have hd : d i₀ ≤ 1 := by
    rw [show d i₀ = p (i₀,j₀) / a i₀ from rfl, div_le_iff₀ (ha _), one_mul, ← hrow]
    exact Finset.single_le_sum (fun j _ ↦ p.nonneg (i₀,j)) (mem_univ j₀)
  let w := fun j ↦ (v j)⁻¹
  obtain ⟨j₁, _, hlo⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
  obtain ⟨j₂, _, hhi⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  have hm : 0 < w j₁ := inv_pos.mpr (hv j₁)
  have hinit (i j) : r (i,j) = p (i,j) * w j / u i := by
    rw [hscale]
    unfold w
    field_simp [(hu i).ne', (hv j).ne']
  have hbound := sweep_bounds r a b ha hb p hrow hcol j₀ (d i₀) (w j₁) (w j₂) hδ hm
    (fun i ↦ hmin i (mem_univ _)) u w hu
    (fun j ↦ ⟨hlo j (mem_univ _), hhi j (mem_univ _)⟩) hinit
  have hzero : Tendsto (fun k : ℕ ↦ (1 - d i₀) ^ k * (w j₂ - w j₁) / w j₁)
      atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hd)
      (sub_lt_self 1 hδ)).mul_const (w j₂ - w j₁)).div_const (w j₁)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hzero.eventually (gt_mem_nhds hε))
  refine ⟨2 * N + 1, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  change |iterate r a b n z - p z| < ε
  let k := (n - 1) / 2
  have hk : N ≤ k := by unfold k; omega
  have hcases : n = 2 * k + 1 ∨ n = 2 * k + 2 := by unfold k; omega
  rcases hcases with h | h
  · rw [h]
    exact lt_of_le_of_lt (hbound k z).1 (hN k hk)
  · rw [h]
    exact lt_of_le_of_lt (hbound k z).2 (hN k hk)

theorem tendsto_tv (hr : ∀ z, 0 < r z) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (hrow : p.fstMarginal = a) (hcol : p.sndMarginal = b)
    (u : X → ℝ) (v : Y → ℝ) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (hscale : ∀ i j, p (i,j) = u i * r (i,j) * v j) :
    Tendsto (fun n ↦ tv (law r a b hr ha hb n) p) atTop (𝓝 0) := by
  have h (z : X × Y) :
      Tendsto (fun n ↦ |law r a b hr ha hb n z - p z|) atTop (𝓝 0) := by
    simpa using ((tendsto_entry r a b p hr ha hb hrow hcol u v hu hv hscale z).sub_const (p z)).abs
  simpa [tv] using (tendsto_finsetSum Finset.univ (fun z _ ↦ h z)).div_const 2

end Convergence

private theorem balance_gap {Z : Type*} [Fintype Z] (q p z : FiniteLaw Z)
    (hq : ∀ x, 0 < q x) (hp : ∀ x, 0 < p x) (L : Z → ℝ)
    (hlog : ∀ x, Real.log (p x / q x) = L x) (he : expectation z L = expectation p L) :
    finiteKL z q = finiteKL z p + finiteKL p q := by
  have hd (w : FiniteLaw Z) : finiteKL w q - finiteKL w p = expectation w L := by
    rw [finiteKL_eq_crossEntropy_sub_entropy w q hq,
      finiteKL_eq_crossEntropy_sub_entropy w p hp, sub_sub_sub_cancel_right]
    unfold crossEntropy expectation
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [← hlog x, Real.log_div (hp x).ne' (hq x).ne']
    ring
  have hs := hd p
  rw [finiteKL_self, sub_zero] at hs
  exact sub_eq_iff_eq_add'.mp ((hd z).trans (he.trans hs.symm))

omit [Nonempty X] [Nonempty Y] in
private theorem row_expectation (q : FiniteLaw (X × Y)) (f : X → ℝ) :
    expectation q (fun z ↦ f z.1) = expectation q.fstMarginal f := by
  simp only [expectation, Fintype.sum_prod_type, FiniteLaw.fstMarginal, Finset.sum_mul]

omit [Nonempty X] [Nonempty Y] in
private theorem col_expectation (q : FiniteLaw (X × Y)) (f : Y → ℝ) :
    expectation q (fun z ↦ f z.2) = expectation q.sndMarginal f := by
  simp only [expectation, Fintype.sum_prod_type, FiniteLaw.sndMarginal, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- The row and column corrections are actual KL projections. The competitor
may have zeros and only needs the marginal chosen at that step. -/
theorem row_pythagoras (z : FiniteLaw (X × Y)) (hz : z.fstMarginal = a) (k : ℕ) :
    finiteKL z (law r a b hr ha hb (2 * k)) =
      finiteKL z (law r a b hr ha hb (2 * k + 1)) +
      finiteKL (law r a b hr ha hb (2 * k + 1)) (law r a b hr ha hb (2 * k)) := by
  let f := fun i ↦ Real.log (a i / ∑ j, iterate r a b (2*k) (i,j))
  apply balance_gap _ _ _ (iterate_pos r a b hr ha hb _) (iterate_pos r a b hr ha hb _)
    (fun t ↦ f t.1)
  · intro t
    change Real.log (iterate r a b (2*k+1) t / iterate r a b (2*k) t) = _
    rw [iterate_row, rowStep, mul_div_cancel_left₀ _ (iterate_pos r a b hr ha hb _ t).ne']
  · rw [row_expectation, row_expectation, hz, odd_marginal]

theorem col_pythagoras (z : FiniteLaw (X × Y)) (hz : z.sndMarginal = b) (k : ℕ) :
    finiteKL z (law r a b hr ha hb (2 * k + 1)) =
      finiteKL z (law r a b hr ha hb (2 * k + 2)) +
      finiteKL (law r a b hr ha hb (2 * k + 2)) (law r a b hr ha hb (2 * k + 1)) := by
  let f := fun j ↦ Real.log (b j / ∑ i, iterate r a b (2*k+1) (i,j))
  apply balance_gap _ _ _ (iterate_pos r a b hr ha hb _) (iterate_pos r a b hr ha hb _)
    (fun t ↦ f t.2)
  · intro t
    change Real.log (iterate r a b (2*k+2) t / iterate r a b (2*k+1) t) = _
    rw [iterate_col, colStep, mul_div_cancel_left₀ _ (iterate_pos r a b hr ha hb _ t).ne']
  · rw [col_expectation, col_expectation, hz, even_marginal]

theorem telescope (z : FiniteLaw (X × Y)) (hrow : z.fstMarginal = a)
    (hcol : z.sndMarginal = b) (n : ℕ) :
    finiteKL z r = finiteKL z (law r a b hr ha hb n) +
      ∑ k ∈ Finset.range n, finiteKL (law r a b hr ha hb (k+1)) (law r a b hr ha hb k) := by
  induction n with
  | zero => rw [Finset.range_zero, Finset.sum_empty, add_zero]; rfl
  | succ n ih =>
    have hstep : finiteKL z (law r a b hr ha hb n) =
        finiteKL z (law r a b hr ha hb (n+1)) +
          finiteKL (law r a b hr ha hb (n+1)) (law r a b hr ha hb n) := by
      obtain ⟨k, hk⟩ : ∃ k, n = 2*k ∨ n = 2*k+1 := ⟨n/2, by omega⟩
      rcases hk with rfl | rfl
      · exact row_pythagoras r a b hr ha hb z hrow k
      · exact col_pythagoras r a b hr ha hb z hcol k
    rw [ih, hstep, Finset.sum_range_succ]
    ring

omit [Nonempty X] [Nonempty Y] in
include hr in
/-- Positive row and column potentials with the required marginals
identify the unique KL projection targeted by the iteration. -/
theorem scaling_minimizes (p : FiniteLaw (X × Y))
    (hrow : p.fstMarginal = a) (hcol : p.sndMarginal = b)
    (u : X → ℝ) (v : Y → ℝ) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (hscale : ∀ i j, p (i,j) = u i * r (i,j) * v j)
    (z : FiniteLaw (X × Y)) (hzr : z.fstMarginal = a) (hzc : z.sndMarginal = b) :
    finiteKL z r = finiteKL z p + finiteKL p r ∧
      finiteKL p r ≤ finiteKL z r ∧ (finiteKL z r = finiteKL p r ↔ z = p) := by
  have hp : ∀ x, 0 < p x := by
    rintro ⟨i,j⟩
    rw [hscale]
    exact mul_pos (mul_pos (hu i) (hr _)) (hv j)
  let L := fun x : X × Y ↦ Real.log (u x.1) + Real.log (v x.2)
  have hl (x) : Real.log (p x / r x) = L x := by
    obtain ⟨i,j⟩ := x
    rw [hscale, show u i * r (i,j) * v j / r (i,j) = u i * v j by field_simp [(hr _).ne'],
      Real.log_mul (hu i).ne' (hv j).ne']
  have he (q : FiniteLaw (X × Y)) :
      expectation q L = expectation q.fstMarginal (fun i ↦ Real.log (u i)) +
        expectation q.sndMarginal (fun j ↦ Real.log (v j)) := by
    rw [← row_expectation, ← col_expectation]
    simp only [expectation, L, mul_add, Finset.sum_add_distrib]
  have h := balance_gap r p z hr hp L hl (by rw [he, he, hrow, hcol, hzr, hzc])
  exact ⟨h, by linarith [finiteKL_nonneg z p], by rw [h, add_eq_right, finiteKL_eq_zero_iff]⟩

section Diagonal

variable {S : Type*} [Fintype S] [DecidableEq S]

def diagonal (q : FiniteLaw S) : FiniteLaw (S × S) where
  mass z := if z.2 = z.1 then q z.1 else 0
  nonneg z := by split; exact q.nonneg _; exact le_rfl
  sum_one := by simp [Fintype.sum_prod_type, q.sum_one]

theorem diagonal_rows (q : FiniteLaw S) (i : S) : ∑ j, diagonal q (i,j) = q i := by
  simp [diagonal]

theorem diagonal_cols (q : FiniteLaw S) (j : S) : ∑ i, diagonal q (i,j) = q j := by
  simp [diagonal]

theorem diagonal_rowStep (q a : FiniteLaw S) (hq : ∀ i, 0 < q i) :
    rowStep a (diagonal q).mass = (diagonal a).mass := by
  funext z
  obtain ⟨i,j⟩ := z
  simp only [rowStep, diagonal_rows]
  by_cases h : j = i
  · simpa only [diagonal, h, ↓reduceIte] using mul_div_cancel₀ (a i) (hq i).ne'
  · simp [diagonal, h]

theorem diagonal_colStep (q b : FiniteLaw S) (hq : ∀ i, 0 < q i) :
    colStep b (diagonal q).mass = (diagonal b).mass := by
  funext z
  obtain ⟨i,j⟩ := z
  simp only [colStep, diagonal_cols]
  by_cases h : j = i
  · simpa only [diagonal, h, ↓reduceIte] using mul_div_cancel₀ (b i) (hq i).ne'
  · simp [diagonal, h]

/-- All denominators remain positive. The two marginal constraints cannot
both hold on this support when a and b differ. -/
theorem diagonal_cycle (q a b : FiniteLaw S)
    (hq : ∀ i, 0 < q i) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hne : a ≠ b) :
    (diagonal a).mass ≠ (diagonal b).mass ∧
      ∀ k, iterate (diagonal q) a b (2*k+1) = (diagonal a).mass ∧
        iterate (diagonal q) a b (2*k+2) = (diagonal b).mass := by
  constructor
  · intro he
    apply hne
    apply FiniteLaw.ext_mass
    funext i
    simpa [diagonal] using congrFun he (i,i)
  · intro k
    induction k with
    | zero =>
      rw [iterate_col, iterate_row]
      change rowStep a (diagonal q).mass = _ ∧ colStep b (rowStep a (diagonal q).mass) = _
      rw [diagonal_rowStep _ _ hq, diagonal_colStep _ _ ha]
      exact ⟨rfl, rfl⟩
    | succ k ih =>
      rw [iterate_col, iterate_row, show 2 * (k+1) = 2*k+2 by omega, ih.2,
        diagonal_rowStep _ _ hb, diagonal_colStep _ _ ha]
      exact ⟨rfl, rfl⟩

theorem diagonal_infeasible (q a b : FiniteLaw S) (hne : a ≠ b)
    (z : FiniteLaw (S × S)) (hs : ∀ x, z x ≠ 0 → 0 < diagonal q x) :
    ¬ (z.fstMarginal = a ∧ z.sndMarginal = b) := by
  rintro ⟨rfl, rfl⟩
  apply hne
  apply FiniteLaw.ext_mass
  funext i
  change (∑ j, z (i,j)) = ∑ j, z (j,i)
  apply Finset.sum_congr rfl
  intro j _
  have off (s t : S) (h : t ≠ s) : z (s,t) = 0 := by
    by_contra hh
    have hc := hs (s,t) hh
    simp [diagonal, h] at hc
  by_cases he : i = j
  · rw [he]
  · rw [off _ _ (Ne.symm he), off _ _ he]

end Diagonal

end Sinkhorn

end FEP.VariationalDuality
