module
public import FepSketches.information_geometry
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# Information geometry and geometric optimization

The constructions below extend `FEP.InformationGeometry.ScoreModel` and its
Fisher carrier.  A categorical certificate records the exact bridge from a
simplex tangent to the inherited Fisher metric and lowering map; it does not
introduce a second, unrelated metric.  Rank, support, unbiasedness, score
regularity, chart invertibility, and affine-projection assumptions remain
visible at every boundary where they are needed.
-/

namespace FEP.GeometricOptimization

open FEP FEP.InformationGeometry Finset
open scoped BigOperators Matrix

variable {Outcome : Type*} [Fintype Outcome]
variable {d k : ℕ}

/-! ## Categorical simplex tangents on the existing Fisher carrier -/

/-- Tangent space of the affine probability simplex. -/
def IsSimplexTangent (tangent : Fin d → ℝ) : Prop :=
  ∑ coordinate, tangent coordinate = 0

/-- A certificate that the inherited `ScoreModel` Fisher geometry has the
categorical simplex representation.  The two representation fields are the
explicit bridge to `fisherMetric` and `lowerTangent`. -/
structure CategoricalFisherCarrier (d : ℕ) where
  law : FiniteLaw (Fin d)
  law_pos : ∀ outcome, 0 < law outcome
  model : ScoreModel (Fin d) d
  model_law : model.law = law
  metric_on_tangent : ∀ tangent,
    IsSimplexTangent tangent →
      fisherMetric model tangent tangent =
        ∑ coordinate, tangent coordinate ^ 2 / law coordinate
  lower_on_tangent : ∀ tangent,
    IsSimplexTangent tangent →
      lowerTangent model tangent =
        fun coordinate ↦ tangent coordinate / law coordinate

/-- The categorical Fisher quadratic form is strictly positive on every
nonzero simplex tangent under full support. -/
theorem categoricalFisher_pos
    (carrier : CategoricalFisherCarrier d)
    (tangent : Fin d → ℝ) (hTangent : IsSimplexTangent tangent)
    (hNonzero : tangent ≠ 0) :
    0 < fisherMetric carrier.model tangent tangent := by
  classical
  rw [carrier.metric_on_tangent tangent hTangent]
  have hExists : ∃ coordinate, tangent coordinate ≠ 0 := by
    by_contra hNoCoordinate
    push Not at hNoCoordinate
    apply hNonzero
    funext coordinate
    exact hNoCoordinate coordinate
  obtain ⟨coordinate, hCoordinate⟩ := hExists
  exact Finset.sum_pos'
    (fun index _ ↦
      div_nonneg (sq_nonneg (tangent index)) (carrier.law.nonneg index))
    ⟨coordinate, Finset.mem_univ coordinate,
      div_pos (sq_pos_of_ne_zero hCoordinate) (carrier.law_pos coordinate)⟩

/-! ### A genuine two-outcome categorical carrier -/

/-- Uniform interior law on the two-outcome categorical simplex. -/
noncomputable def twoCategoricalLaw : FiniteLaw (Fin 2) where
  mass _ := 1 / 2
  nonneg _ := by norm_num
  sum_one := by norm_num [Fin.sum_univ_two]

/-- Centered two-coordinate categorical score: `+1` on the matching outcome
and `-1` on the other outcome. -/
def twoCategoricalScore (outcome coordinate : Fin 2) : ℝ :=
  if outcome = coordinate then 1 else -1

/-- The two-outcome score model has two ambient coordinates and a
one-dimensional simplex tangent subspace. -/
noncomputable def twoCategoricalScoreModel : ScoreModel (Fin 2) 2 where
  law := twoCategoricalLaw
  score := twoCategoricalScore
  centered coordinate := by
    fin_cases coordinate <;>
      norm_num [twoCategoricalLaw, twoCategoricalScore, Fin.sum_univ_two]

/-- Exact Fisher quadratic representation for the two-outcome model on the
simplex tangent subspace. -/
theorem twoCategorical_metric_on_tangent
    (tangent : Fin 2 → ℝ) (hTangent : IsSimplexTangent tangent) :
    fisherMetric twoCategoricalScoreModel tangent tangent =
      ∑ coordinate, tangent coordinate ^ 2 / twoCategoricalLaw coordinate := by
  have hSum : tangent 0 + tangent 1 = 0 := by
    simpa [IsSimplexTangent, Fin.sum_univ_two] using hTangent
  simp only [fisherMetric, scorePairing, Fin.sum_univ_two]
  norm_num [twoCategoricalScoreModel, twoCategoricalLaw,
    twoCategoricalScore]
  nlinarith

/-- Exact Fisher lowering representation for the same simplex tangent. -/
theorem twoCategorical_lower_on_tangent
    (tangent : Fin 2 → ℝ) (hTangent : IsSimplexTangent tangent) :
    lowerTangent twoCategoricalScoreModel tangent =
      fun coordinate ↦ tangent coordinate / twoCategoricalLaw coordinate := by
  have hSum : tangent 0 + tangent 1 = 0 := by
    simpa [IsSimplexTangent, Fin.sum_univ_two] using hTangent
  funext coordinate
  fin_cases coordinate <;>
    simp only [lowerTangent, fisherMatrix, Fin.sum_univ_two] <;>
    norm_num [twoCategoricalScoreModel, twoCategoricalLaw,
      twoCategoricalScore] <;>
    linarith

/-- Concrete dimension-two carrier for the categorical Fisher geometry. -/
noncomputable def twoCategoricalFisherCarrier : CategoricalFisherCarrier 2 where
  law := twoCategoricalLaw
  law_pos _ := by norm_num [twoCategoricalLaw]
  model := twoCategoricalScoreModel
  model_law := rfl
  metric_on_tangent := twoCategorical_metric_on_tangent
  lower_on_tangent := twoCategorical_lower_on_tangent

/-- Explicit nonzero tangent of the two-outcome simplex. -/
def twoCategoricalTangent : Fin 2 → ℝ :=
  fun coordinate ↦ if coordinate = 0 then 1 else -1

/-- The explicit tangent lies in the affine simplex tangent space. -/
theorem twoCategoricalTangent_isSimplexTangent :
    IsSimplexTangent twoCategoricalTangent := by
  norm_num [IsSimplexTangent, twoCategoricalTangent, Fin.sum_univ_two]

/-- The explicit simplex tangent is nonzero. -/
theorem twoCategoricalTangent_ne_zero : twoCategoricalTangent ≠ 0 := by
  intro hZero
  have hCoordinate := congrFun hZero (0 : Fin 2)
  norm_num [twoCategoricalTangent] at hCoordinate

/-- Every two-outcome simplex tangent is a scalar multiple of the explicit
`(1, -1)` direction, so the tangent carrier is genuinely one-dimensional. -/
theorem twoCategoricalTangent_spans
    (tangent : Fin 2 → ℝ) (hTangent : IsSimplexTangent tangent) :
    tangent = fun coordinate ↦ tangent 0 * twoCategoricalTangent coordinate := by
  have hSum : tangent 0 + tangent 1 = 0 := by
    simpa [IsSimplexTangent, Fin.sum_univ_two] using hTangent
  funext coordinate
  fin_cases coordinate
  · norm_num [twoCategoricalTangent]
  · norm_num [twoCategoricalTangent]
    linarith

/-- Positive definiteness on all nonzero simplex tangents is the full-rank
certificate for the one-dimensional tangent geometry. -/
theorem twoCategorical_simplexMetric_fullRank
    (tangent : Fin 2 → ℝ) (hTangent : IsSimplexTangent tangent)
    (hNonzero : tangent ≠ 0) :
    0 < fisherMetric twoCategoricalFisherCarrier.model tangent tangent :=
  categoricalFisher_pos twoCategoricalFisherCarrier tangent hTangent hNonzero

/-- The explicit nonzero tangent has Fisher energy exactly four. -/
theorem twoCategorical_nonzeroTangent_metric :
    IsSimplexTangent twoCategoricalTangent ∧
      twoCategoricalTangent ≠ 0 ∧
      fisherMetric twoCategoricalFisherCarrier.model
        twoCategoricalTangent twoCategoricalTangent = 4 := by
  refine ⟨twoCategoricalTangent_isSimplexTangent,
    twoCategoricalTangent_ne_zero, ?_⟩
  norm_num [twoCategoricalFisherCarrier, twoCategoricalScoreModel,
    twoCategoricalLaw, twoCategoricalScore, twoCategoricalTangent,
    fisherMetric, scorePairing, Fin.sum_univ_two]

/-- The inherited one-coordinate fair-Bernoulli Fisher model supplies an
explicit full-rank, positive-metric example. -/
theorem fairBernoulli_fullRank_example :
    0 < fisherMetric fairBernoulliScoreModel (fun _ ↦ 1) (fun _ ↦ 1) := by
  apply bernoulli_fisherMetric_pos (1 / 2 : ℝ) (by norm_num) (by norm_num)
  intro hZero
  have hCoordinate := congrFun hZero (0 : Fin 1)
  norm_num at hCoordinate

/-- The inherited duplicated-score model supplies an explicit nonzero null
direction, pinning the rank-deficient boundary. -/
theorem duplicatedScore_nullDirection_example :
    duplicatedScoreNullTangent ≠ 0 ∧
      fisherMetric duplicatedFairBernoulliScoreModel
        duplicatedScoreNullTangent duplicatedScoreNullTangent = 0 :=
  ⟨duplicatedScoreNullTangent_ne_zero,
    duplicatedScore_fisherMetric_eq_zero⟩

/-! ## Fisher pullback and natural-gradient chart transport -/

/-- Pullback through a composite chart agrees with successive pullback on the
existing score-model metric. -/
theorem fisherPullback_comp
    (model : ScoreModel Outcome d)
    (outer : Matrix (Fin d) (Fin k) ℝ)
    (inner : Matrix (Fin k) (Fin d) ℝ)
    (left right : Fin d → ℝ) :
    pullbackMetric model (outer * inner) left right =
      pullbackMetric model outer (inner.mulVec left) (inner.mulVec right) :=
  pullbackMetric_comp model outer inner left right

/-- Lowering in chart coordinates by the pulled-back Fisher matrix. -/
def chartPullbackLower (model : ScoreModel Outcome d)
    (jacobian : Matrix (Fin d) (Fin d) ℝ)
    (tangent : Fin d → ℝ) : Fin d → ℝ :=
  jacobian.transpose.mulVec
    (lowerTangent model (jacobian.mulVec tangent))

/-- Pull a covector back through a chart Jacobian. -/
def chartCovector (jacobian : Matrix (Fin d) (Fin d) ℝ)
    (covector : Fin d → ℝ) : Fin d → ℝ :=
  jacobian.transpose.mulVec covector

/-- Coordinate representation of a tangent under an invertible chart. -/
noncomputable def chartCoordinates
    (jacobian : Matrix (Fin d) (Fin d) ℝ) [Invertible jacobian]
    (tangent : Fin d → ℝ) : Fin d → ℝ :=
  jacobian⁻¹ *ᵥ tangent

/-- An invertible chart transports every Fisher-dual tangent to the pulled-back
covector. -/
theorem naturalGradient_chart_transport
    (model : ScoreModel Outcome d)
    (jacobian : Matrix (Fin d) (Fin d) ℝ) [Invertible jacobian]
    (covector tangent : Fin d → ℝ)
    (hNatural : IsNaturalGradient model covector tangent) :
    chartPullbackLower model jacobian
        (chartCoordinates jacobian tangent) =
      chartCovector jacobian covector := by
  change lowerTangent model tangent = covector at hNatural
  unfold chartPullbackLower chartCoordinates chartCovector
  rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible,
    Matrix.one_mulVec, hNatural]

/-- Natural gradients are equivariant under an invertible chart when the
inherited Fisher metric is full rank. -/
theorem naturalGradient_equivariant
    (model : ScoreModel Outcome d) [Invertible (fisherMatrix model)]
    (jacobian : Matrix (Fin d) (Fin d) ℝ) [Invertible jacobian]
    (covector : Fin d → ℝ) :
    chartPullbackLower model jacobian
        (chartCoordinates jacobian (naturalGradient model covector)) =
      chartCovector jacobian covector :=
  naturalGradient_chart_transport model jacobian covector
    (naturalGradient model covector)
    (naturalGradient_isNaturalGradient model covector)

/-! ## A finite weighted Cauchy--Schwarz proof and Cramér--Rao -/

/-- Finite variance of a scalar estimation error. -/
def estimatorVariance (law : FiniteLaw Outcome)
    (estimator : Outcome → ℝ) (target : ℝ) : ℝ :=
  ∑ outcome, law outcome * (estimator outcome - target) ^ 2

/-- Scalar score covariance for a one-coordinate score model. -/
def scalarScoreCovariance (model : ScoreModel Outcome 1)
    (estimator : Outcome → ℝ) (target : ℝ) : ℝ :=
  ∑ outcome, model.law outcome *
    (estimator outcome - target) * model.score outcome 0

/-- Scalar Fisher information, computed on the inherited score field. -/
def scalarFisher (model : ScoreModel Outcome 1) : ℝ :=
  ∑ outcome, model.law outcome * model.score outcome 0 ^ 2

/-- The scalar definition is exactly the inherited Fisher self-metric on the
unit coordinate tangent. -/
theorem scalarFisher_eq_fisherMetric (model : ScoreModel Outcome 1) :
    scalarFisher model =
      fisherMetric model (fun _ ↦ 1) (fun _ ↦ 1) := by
  simp only [scalarFisher, fisherMetric, scorePairing, Fin.sum_univ_one,
    mul_one, pow_two]
  apply Finset.sum_congr rfl
  intro outcome _
  ring

/-- Finite weighted Cauchy--Schwarz with a strictly positive right quadratic
factor.  The proof expands a nonnegative weighted residual square. -/
theorem weightedCauchySchwarz_of_right_pos
    (law : FiniteLaw Outcome) (left right : Outcome → ℝ)
    (hRight : 0 < ∑ outcome, law outcome * right outcome ^ 2) :
    (∑ outcome, law outcome * left outcome * right outcome) ^ 2 ≤
      (∑ outcome, law outcome * left outcome ^ 2) *
        ∑ outcome, law outcome * right outcome ^ 2 := by
  let leftEnergy := ∑ outcome, law outcome * left outcome ^ 2
  let rightEnergy := ∑ outcome, law outcome * right outcome ^ 2
  let covariance := ∑ outcome, law outcome * left outcome * right outcome
  have hResidual :
      0 ≤ ∑ outcome, law outcome *
        (rightEnergy * left outcome - covariance * right outcome) ^ 2 :=
    Finset.sum_nonneg fun outcome _ ↦
      mul_nonneg (law.nonneg outcome) (sq_nonneg _)
  have hExpansion :
      (∑ outcome, law outcome *
        (rightEnergy * left outcome - covariance * right outcome) ^ 2) =
        rightEnergy * (leftEnergy * rightEnergy - covariance ^ 2) := by
    calc
      (∑ outcome, law outcome *
          (rightEnergy * left outcome - covariance * right outcome) ^ 2) =
          ∑ outcome, (
            (rightEnergy ^ 2) * (law outcome * left outcome ^ 2) -
              (2 * rightEnergy * covariance) *
                (law outcome * left outcome * right outcome) +
              (covariance ^ 2) * (law outcome * right outcome ^ 2)) := by
        apply Finset.sum_congr rfl
        intro outcome _
        ring
      _ = rightEnergy ^ 2 * leftEnergy -
            (2 * rightEnergy * covariance) * covariance +
            covariance ^ 2 * rightEnergy := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        simp_rw [← Finset.mul_sum]
        rfl
      _ = rightEnergy * (leftEnergy * rightEnergy - covariance ^ 2) := by
        ring
  rw [hExpansion] at hResidual
  change 0 < rightEnergy at hRight
  change covariance ^ 2 ≤ leftEnergy * rightEnergy
  nlinarith

/-- Exact assumptions for the scalar Cramér--Rao proxy: ordinary
unbiasedness, the differentiated-unbiasedness/score-regularity identity, and
strictly positive Fisher information. -/
structure ScalarCramerRaoCertificate
    (model : ScoreModel Outcome 1) (estimator : Outcome → ℝ)
    (target : ℝ) : Prop where
  unbiased :
    ∑ outcome, model.law outcome * (estimator outcome - target) = 0
  scoreRegularity : scalarScoreCovariance model estimator target = 1
  fisher_pos : 0 < scalarFisher model

/-- Unbiased scalar Cramér--Rao inequality under finite score regularity and
positive Fisher information. -/
theorem scalarCramerRao
    (model : ScoreModel Outcome 1) (estimator : Outcome → ℝ)
    (target : ℝ)
    (certificate : ScalarCramerRaoCertificate model estimator target) :
    1 ≤ estimatorVariance model.law estimator target * scalarFisher model := by
  have hCauchy := weightedCauchySchwarz_of_right_pos model.law
    (fun outcome ↦ estimator outcome - target)
    (fun outcome ↦ model.score outcome 0) certificate.fisher_pos
  change (scalarScoreCovariance model estimator target) ^ 2 ≤
    estimatorVariance model.law estimator target * scalarFisher model at hCauchy
  rw [certificate.scoreRegularity] at hCauchy
  simpa [estimatorVariance, scalarFisher] using hCauchy

/-! ## Mirror descent and affine Bregman projection -/

/-- Finite coordinate pairing. -/
def coordinatePairing (left right : Fin d → ℝ) : ℝ :=
  ∑ coordinate, left coordinate * right coordinate

/-- Algebraic Bregman divergence associated with supplied potential values
and a supplied gradient field. -/
def bregmanDivergence (potential : (Fin d → ℝ) → ℝ)
    (gradient : (Fin d → ℝ) → Fin d → ℝ)
    (left right : Fin d → ℝ) : ℝ :=
  potential left - potential right -
    coordinatePairing (gradient right)
      (fun coordinate ↦ left coordinate - right coordinate)

/-- Exact mirror-descent three-point identity. -/
theorem mirrorDescent_threePoint_identity
    (potential : (Fin d → ℝ) → ℝ)
    (gradient : (Fin d → ℝ) → Fin d → ℝ)
    (left middle right : Fin d → ℝ) :
    bregmanDivergence potential gradient left right -
        bregmanDivergence potential gradient left middle -
        bregmanDivergence potential gradient middle right =
      coordinatePairing
        (fun coordinate ↦
          gradient middle coordinate - gradient right coordinate)
        (fun coordinate ↦ left coordinate - middle coordinate) := by
  have hSplit :
      coordinatePairing (gradient right)
          (fun coordinate ↦ left coordinate - right coordinate) =
        coordinatePairing (gradient right)
            (fun coordinate ↦ left coordinate - middle coordinate) +
          coordinatePairing (gradient right)
            (fun coordinate ↦ middle coordinate - right coordinate) := by
    unfold coordinatePairing
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro coordinate _
    ring
  have hDifference :
      coordinatePairing
          (fun coordinate ↦
            gradient middle coordinate - gradient right coordinate)
          (fun coordinate ↦ left coordinate - middle coordinate) =
        coordinatePairing (gradient middle)
            (fun coordinate ↦ left coordinate - middle coordinate) -
          coordinatePairing (gradient right)
            (fun coordinate ↦ left coordinate - middle coordinate) := by
    unfold coordinatePairing
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro coordinate _
    ring
  rw [bregmanDivergence, bregmanDivergence, bregmanDivergence,
    hSplit, hDifference]
  ring

/-- Affine information-projection certificate.  Orthogonality is stated on
the complete maintained affine set rather than inferred from convexity. -/
structure AffineBregmanProjection
    (potential : (Fin d → ℝ) → ℝ)
    (gradient : (Fin d → ℝ) → Fin d → ℝ)
    (affineSet : Set (Fin d → ℝ))
    (base projection : Fin d → ℝ) : Prop where
  projection_mem : projection ∈ affineSet
  orthogonal : ∀ candidate ∈ affineSet,
    coordinatePairing
      (fun coordinate ↦
        gradient projection coordinate - gradient base coordinate)
      (fun coordinate ↦ candidate coordinate - projection coordinate) = 0

/-- Bregman Pythagorean equality for an affine information projection. -/
theorem affineProjection_bregmanPythagorean
    (potential : (Fin d → ℝ) → ℝ)
    (gradient : (Fin d → ℝ) → Fin d → ℝ)
    (affineSet : Set (Fin d → ℝ))
    (base projection candidate : Fin d → ℝ)
    (hProjection : AffineBregmanProjection potential gradient affineSet
      base projection)
    (hCandidate : candidate ∈ affineSet) :
    bregmanDivergence potential gradient candidate base =
      bregmanDivergence potential gradient candidate projection +
        bregmanDivergence potential gradient projection base := by
  have hThree := mirrorDescent_threePoint_identity potential gradient
    candidate projection base
  rw [hProjection.orthogonal candidate hCandidate] at hThree
  linarith

/-- If the residual Bregman term is nonnegative, the affine projection is an
actual minimizer of divergence to the base point over the affine set. -/
theorem affineProjection_minimizes
    (potential : (Fin d → ℝ) → ℝ)
    (gradient : (Fin d → ℝ) → Fin d → ℝ)
    (affineSet : Set (Fin d → ℝ))
    (base projection candidate : Fin d → ℝ)
    (hProjection : AffineBregmanProjection potential gradient affineSet
      base projection)
    (hCandidate : candidate ∈ affineSet)
    (hNonnegative :
      0 ≤ bregmanDivergence potential gradient candidate projection) :
    bregmanDivergence potential gradient projection base ≤
      bregmanDivergence potential gradient candidate base := by
  rw [affineProjection_bregmanPythagorean potential gradient affineSet base
    projection candidate hProjection hCandidate]
  linarith

/-! ## Replicator dynamics as categorical natural gradient -/

/-- Mean fitness under a finite categorical law. -/
def meanFitness (law : FiniteLaw (Fin d)) (fitness : Fin d → ℝ) : ℝ :=
  ∑ coordinate, law coordinate * fitness coordinate

/-- Replicator vector field in finite categorical coordinates. -/
def replicatorVector (law : FiniteLaw (Fin d))
    (fitness : Fin d → ℝ) : Fin d → ℝ :=
  fun coordinate ↦
    law coordinate * (fitness coordinate - meanFitness law fitness)

/-- The replicator vector conserves simplex mass. -/
theorem replicatorVector_isSimplexTangent
    (law : FiniteLaw (Fin d)) (fitness : Fin d → ℝ) :
    IsSimplexTangent (replicatorVector law fitness) := by
  simp only [IsSimplexTangent, replicatorVector, meanFitness, mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, law.sum_one, one_mul,
    sub_self]

/-- On a certified categorical Fisher carrier, the replicator vector is the
natural gradient of centered fitness. -/
theorem replicator_naturalGradient_equivalence
    (carrier : CategoricalFisherCarrier d) (fitness : Fin d → ℝ) :
    IsNaturalGradient carrier.model
      (fun coordinate ↦ fitness coordinate - meanFitness carrier.law fitness)
      (replicatorVector carrier.law fitness) := by
  change lowerTangent carrier.model (replicatorVector carrier.law fitness) = _
  rw [carrier.lower_on_tangent (replicatorVector carrier.law fitness)
    (replicatorVector_isSimplexTangent carrier.law fitness)]
  funext coordinate
  simp only [replicatorVector]
  field_simp [ne_of_gt (carrier.law_pos coordinate)]

/-! ### Concrete nonstationary categorical replicator witness -/

/-- Antisymmetric fitness on the two-outcome carrier. -/
def twoCategoricalFitness : Fin 2 → ℝ := twoCategoricalTangent

/-- The antisymmetric fitness has zero mean under the uniform categorical
law. -/
theorem twoCategorical_meanFitness_zero :
    meanFitness twoCategoricalLaw twoCategoricalFitness = 0 := by
  norm_num [meanFitness, twoCategoricalLaw, twoCategoricalFitness,
    twoCategoricalTangent, Fin.sum_univ_two]

/-- The resulting replicator field moves positive mass toward the fitter
outcome and away from the less-fit outcome. -/
theorem twoCategorical_replicator_values :
    replicatorVector twoCategoricalLaw twoCategoricalFitness 0 = 1 / 2 ∧
      replicatorVector twoCategoricalLaw twoCategoricalFitness 1 = -(1 / 2) := by
  simp only [replicatorVector]
  rw [twoCategorical_meanFitness_zero]
  norm_num [twoCategoricalLaw, twoCategoricalFitness,
    twoCategoricalTangent]

/-- The concrete replicator vector is nonzero. -/
theorem twoCategorical_replicator_ne_zero :
    replicatorVector twoCategoricalLaw twoCategoricalFitness ≠ 0 := by
  intro hZero
  have hCoordinate := congrFun hZero (0 : Fin 2)
  rw [twoCategorical_replicator_values.1] at hCoordinate
  norm_num at hCoordinate

/-- A closed, nonstationary natural-gradient witness on the genuine
two-outcome categorical carrier. -/
theorem twoCategorical_replicator_nonzero_witness :
    twoCategoricalFitness 0 ≠ twoCategoricalFitness 1 ∧
      replicatorVector twoCategoricalLaw twoCategoricalFitness ≠ 0 ∧
      IsNaturalGradient twoCategoricalFisherCarrier.model
        (fun coordinate ↦
          twoCategoricalFitness coordinate -
            meanFitness twoCategoricalLaw twoCategoricalFitness)
        (replicatorVector twoCategoricalLaw twoCategoricalFitness) := by
  exact
    ⟨by norm_num [twoCategoricalFitness, twoCategoricalTangent],
      twoCategorical_replicator_ne_zero,
      replicator_naturalGradient_equivalence
        twoCategoricalFisherCarrier twoCategoricalFitness⟩

/-! ## Fisher geometry of an arbitrary interior categorical law -/

/-- Center the coordinate score by subtracting one from every outcome. -/
noncomputable def categoricalScore (p : FiniteLaw (Fin d)) (i j : Fin d) : ℝ :=
  (if i = j then (p j)⁻¹ else 0) - 1

theorem categoricalScore_centered (p : FiniteLaw (Fin d))
    (hp : ∀ i, 0 < p i) (j : Fin d) :
    ∑ i, p i * categoricalScore p i j = 0 := by
  simp [categoricalScore, mul_sub, mul_ite, Finset.sum_sub_distrib, p.sum_one,
    ne_of_gt (hp j)]

/-- Realize the categorical score on the existing ambient model. -/
noncomputable def categoricalScoreModel (p : FiniteLaw (Fin d))
    (hp : ∀ i, 0 < p i) : ScoreModel (Fin d) d where
  law := p
  score := categoricalScore p
  centered := categoricalScore_centered p hp

/-- The correction term vanishes exactly on the tangent space. -/
theorem categorical_scorePairing (p : FiniteLaw (Fin d)) (hp : ∀ i, 0 < p i)
    (v : Fin d → ℝ) (i : Fin d) :
    scorePairing (categoricalScoreModel p hp) v i = v i / p i - ∑ j, v j := by
  simp [scorePairing, categoricalScoreModel, categoricalScore, sub_mul, ite_mul,
    Finset.sum_sub_distrib, div_eq_mul_inv]
  exact mul_comm _ _

/-- Mixed Fisher pairing on the zero-sum subspace. -/
theorem categorical_metric_on_tangents (p : FiniteLaw (Fin d)) (hp : ∀ i, 0 < p i)
    (u v : Fin d → ℝ) (hu : IsSimplexTangent u) (hv : IsSimplexTangent v) :
    fisherMetric (categoricalScoreModel p hp) u v = ∑ i, u i * v i / p i := by
  unfold IsSimplexTangent at hu hv
  apply Finset.sum_congr rfl
  intro i _
  rw [categorical_scorePairing, categorical_scorePairing, hu, hv, sub_zero, sub_zero]
  change p i * (u i / p i) * (v i / p i) = _
  field_simp [ne_of_gt (hp i)]

/-- Lower a simplex tangent using the actual score Gram matrix. -/
theorem categorical_lower_on_tangent (p : FiniteLaw (Fin d)) (hp : ∀ i, 0 < p i)
    (v : Fin d → ℝ) (hv : IsSimplexTangent v) :
    lowerTangent (categoricalScoreModel p hp) v = fun i ↦ v i / p i := by
  unfold IsSimplexTangent at hv
  funext j
  calc
    lowerTangent (categoricalScoreModel p hp) v j =
        ∑ i, p i * categoricalScore p i j *
          scorePairing (categoricalScoreModel p hp) v i := by
      unfold lowerTangent fisherMatrix scorePairing
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      exact mul_assoc _ _ _
    _ = ∑ i, categoricalScore p i j * v i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [categorical_scorePairing, hv, sub_zero]
      field_simp [ne_of_gt (hp i)]
    _ = v j / p j := by
      simp [categoricalScore, sub_mul, ite_mul, Finset.sum_sub_distrib, hv,
        div_eq_mul_inv]
      exact mul_comm _ _

/-- Every interior categorical law supplies both fields of the certificate. -/
noncomputable def categoricalFisherCarrier (p : FiniteLaw (Fin d))
    (hp : ∀ i, 0 < p i) : CategoricalFisherCarrier d where
  law := p
  law_pos := hp
  model := categoricalScoreModel p hp
  model_law := rfl
  metric_on_tangent v hv := by
    simpa only [pow_two] using categorical_metric_on_tangents p hp v v hv hv
  lower_on_tangent := categorical_lower_on_tangent p hp

theorem categorical_metric_pos (p : FiniteLaw (Fin d)) (hp : ∀ i, 0 < p i)
    (v : Fin d → ℝ) (hv : IsSimplexTangent v) (hne : v ≠ 0) :
    0 < fisherMetric (categoricalScoreModel p hp) v v :=
  categoricalFisher_pos (categoricalFisherCarrier p hp) v hv hne

/-- The replicator field raises a covector. Lowering it gives the unique
representative with zero p-mean. -/
theorem categorical_lower_replicator (p : FiniteLaw (Fin d)) (hp : ∀ i, 0 < p i)
    (f : Fin d → ℝ) :
    lowerTangent (categoricalScoreModel p hp) (replicatorVector p f) =
      fun i ↦ f i - meanFitness p f :=
  replicator_naturalGradient_equivalence (categoricalFisherCarrier p hp) f

/-- Raising after lowering recovers every zero-sum tangent. -/
theorem categorical_replicator_lower (p : FiniteLaw (Fin d)) (hp : ∀ i, 0 < p i)
    (v : Fin d → ℝ) (hv : IsSimplexTangent v) :
    replicatorVector p (lowerTangent (categoricalScoreModel p hp) v) = v := by
  rw [categorical_lower_on_tangent p hp v hv]
  have hmean : meanFitness p (fun i ↦ v i / p i) = 0 := by
    refine Eq.trans (Finset.sum_congr rfl ?_) (show ∑ i, v i = 0 from hv)
    intro i _
    exact mul_div_cancel₀ _ (ne_of_gt (hp i))
  funext i
  simp only [replicatorVector, hmean, sub_zero]
  exact mul_div_cancel₀ _ (ne_of_gt (hp i))

/-- On the interior, adding a constant accounts for all ambiguity in fitness. -/
theorem categorical_replicator_eq_iff (p : FiniteLaw (Fin d)) (hp : ∀ i, 0 < p i)
    (f g : Fin d → ℝ) :
    replicatorVector p f = replicatorVector p g ↔ ∃ c : ℝ, ∀ i, f i - g i = c := by
  constructor
  · intro h
    have heq := congrArg (lowerTangent (categoricalScoreModel p hp)) h
    rw [categorical_lower_replicator, categorical_lower_replicator] at heq
    refine ⟨meanFitness p f - meanFitness p g, fun i ↦ ?_⟩
    have hi : f i - meanFitness p f = g i - meanFitness p g := congrFun heq i
    linarith
  · rintro ⟨c, hc⟩
    have hmean : meanFitness p f - meanFitness p g = c := by
      unfold meanFitness
      rw [← Finset.sum_sub_distrib]
      simp_rw [← mul_sub, hc, ← Finset.sum_mul, p.sum_one, one_mul]
    funext i
    unfold replicatorVector
    exact congrArg (fun a ↦ p i * a) (show f i - meanFitness p f =
      g i - meanFitness p g by linarith [hc i])

/-- The ambient score model is singular even on the interior. -/
theorem categorical_mass_null_direction (p : FiniteLaw (Fin d)) (hp : ∀ i, 0 < p i) :
    p.mass ≠ 0 ∧ ∀ i, scorePairing (categoricalScoreModel p hp) p.mass i = 0 := by
  constructor
  · intro h
    have hone := p.sum_one
    rw [h] at hone
    simp at hone
  · intro i
    rw [categorical_scorePairing, p.sum_one, div_self (ne_of_gt (hp i)), sub_self]

theorem categorical_boundary_excludes_carrier (p : FiniteLaw (Fin d))
    (i : Fin d) (hi : p i = 0) :
    ¬ ∃ carrier : CategoricalFisherCarrier d, carrier.law = p := by
  rintro ⟨carrier, rfl⟩
  exact ne_of_gt (carrier.law_pos i) hi

theorem singleton_tangent_eq_zero (v : Fin 1 → ℝ) (hv : IsSimplexTangent v) :
    v = 0 := by
  funext i
  fin_cases i
  simpa [IsSimplexTangent, Fin.sum_univ_one] using hv

/-- Recover the original two-coordinate score and its energy. -/
theorem categorical_fair_two_agreement :
    categoricalScore twoCategoricalLaw = twoCategoricalScore ∧
      fisherMetric (categoricalScoreModel twoCategoricalLaw (by
        intro i
        norm_num [twoCategoricalLaw])) twoCategoricalTangent twoCategoricalTangent = 4 := by
  constructor
  · funext i j
    by_cases hij : i = j <;> norm_num [categoricalScore, twoCategoricalScore,
      twoCategoricalLaw, hij]
  · rw [categorical_metric_on_tangents _ _ _ _
        twoCategoricalTangent_isSimplexTangent twoCategoricalTangent_isSimplexTangent]
    norm_num [twoCategoricalTangent, twoCategoricalLaw, Fin.sum_univ_two]

/-- A nonuniform interior law for a genuinely two-dimensional tangent space. -/
noncomputable def threeCategoricalLaw : FiniteLaw (Fin 3) where
  mass := ![1 / 2, 1 / 3, 1 / 6]
  nonneg i := by fin_cases i <;> norm_num
  sum_one := by norm_num [Fin.sum_univ_three]

theorem threeCategoricalLaw_pos (i : Fin 3) : 0 < threeCategoricalLaw i := by
  fin_cases i <;> norm_num [threeCategoricalLaw]

theorem categorical_three_lower_and_energy :
    let model := categoricalScoreModel threeCategoricalLaw threeCategoricalLaw_pos
    let v : Fin 3 → ℝ := ![1, -1, 0]
    lowerTangent model v = ![2, -3, 0] ∧ fisherMetric model v v = 5 := by
  let v : Fin 3 → ℝ := ![1, -1, 0]
  have hv : IsSimplexTangent v := by norm_num [IsSimplexTangent, v, Fin.sum_univ_three]
  dsimp only
  rw [categorical_lower_on_tangent _ _ v hv, categorical_metric_on_tangents _ _ v v hv hv]
  constructor
  · funext i
    fin_cases i <;> norm_num [v, threeCategoricalLaw]
  · norm_num [v, threeCategoricalLaw, Fin.sum_univ_three]

/-! ## Congruent refinements of finite categorical laws -/

namespace Refinement

variable {m n : ℕ}

/-- Signed tangent transport uses the same rows as prediction. -/
def push (K : FiniteKernel (Fin m) (Fin n)) (u : Fin m → ℝ) (j : Fin n) : ℝ :=
  ∑ i, u i * K i j

theorem push_tangent (K : FiniteKernel (Fin m) (Fin n)) (u : Fin m → ℝ)
    (hu : IsSimplexTangent u) : IsSimplexTangent (push K u) := by
  unfold IsSimplexTangent push
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, K.sum_one, mul_one]
  exact hu

/-- Deterministic readout inverts a probabilistic split. -/
def IsSplit (K : FiniteKernel (Fin m) (Fin n)) : Prop :=
  ∃ read : Fin n → Fin m,
    FiniteKernel.comp (FiniteKernel.deterministic read) K = FiniteKernel.identity

theorem split_iff_disjoint (K : FiniteKernel (Fin m) (Fin n)) (read : Fin n → Fin m) :
    FiniteKernel.comp (FiniteKernel.deterministic read) K = FiniteKernel.identity ↔
      ∀ i j, i ≠ read j → K i j = 0 := by
  constructor
  · intro h i j hij
    have hz : (∑ y, K i y * (if read j = read y then (1 : ℝ) else 0)) = 0 := by
      change FiniteKernel.comp (FiniteKernel.deterministic read) K i (read j) = 0
      rw [h]
      simp [FiniteKernel.identity, FiniteKernel.deterministic, Ne.symm hij]
    have hle := Finset.single_le_sum (f := fun y ↦ K i y *
      (if read j = read y then (1 : ℝ) else 0))
      (fun y _ ↦ mul_nonneg (K.nonneg i y) (by split <;> norm_num))
      (Finset.mem_univ j)
    rw [hz] at hle
    exact le_antisymm (by simpa using hle) (K.nonneg i j)
  · intro h
    apply FiniteKernel.ext_mass
    funext i k
    change (∑ y, K i y * (if k = read y then (1 : ℝ) else 0)) =
      (if k = i then 1 else 0)
    conv_rhs => rw [← one_mul (if k = i then (1 : ℝ) else 0), ← K.sum_one i,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hi : i = read y
    · rw [hi, K.sum_one]
    · simp [h i y hi]

theorem push_on_fiber (K : FiniteKernel (Fin m) (Fin n)) (read : Fin n → Fin m)
    (hs : ∀ i j, i ≠ read j → K i j = 0) (v : Fin m → ℝ) (j : Fin n) :
    push K v j = v (read j) * K (read j) j := by
  unfold push
  rw [Finset.sum_eq_single_of_mem (read j) (Finset.mem_univ _)]
  exact fun i _ hi ↦ by rw [hs i j hi, mul_zero]

theorem fisher_invariant (p : FiniteLaw (Fin m)) (hp : ∀ i, 0 < p i)
    (K : FiniteKernel (Fin m) (Fin n)) (hs : IsSplit K)
    (hq : ∀ j, 0 < K.predictive p j) (u v : Fin m → ℝ) :
    (∑ j, push K u j * push K v j / K.predictive p j) =
      ∑ i, u i * v i / p i := by
  obtain ⟨read, hr⟩ := hs
  have hd := (split_iff_disjoint K read).mp hr
  let w := fun i ↦ u i * v i / p i
  have heq : ∀ j, push K u j * push K v j / K.predictive p j = push K w j := by
    intro j
    have h : K.predictive p j = p (read j) * K (read j) j :=
      push_on_fiber K read hd p.mass j
    have hk : K (read j) j ≠ 0 := by
      intro hz
      have hj := hq j
      rw [h, hz, mul_zero] at hj
      exact lt_irrefl _ hj
    rw [push_on_fiber K read hd u, push_on_fiber K read hd v, h,
      push_on_fiber K read hd w]
    unfold w
    field_simp [ne_of_gt (hp (read j)), hk]

  simp_rw [heq, push]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, K.sum_one, mul_one]
  rfl

/-- Ambient representatives of bilinear forms. Only restrictions to zero-sum
vectors are compared, so extensions off that subspace are immaterial. -/
abbrev Family :=
  ∀ d : ℕ, FiniteLaw (Fin d) → (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ

def Invariant (g : Family) : Prop :=
  ∀ {m n : ℕ}, 2 ≤ m → 2 ≤ n → ∀ (p : FiniteLaw (Fin m)),
    (∀ i, 0 < p i) → ∀ K : FiniteKernel (Fin m) (Fin n), IsSplit K →
    (∀ j, 0 < K.predictive p j) → ∀ u v, IsSimplexTangent u → IsSimplexTangent v →
      g n (K.predictive p) (push K u) (push K v) = g m p u v

theorem relabel_push (e : Equiv.Perm (Fin n)) (v : Fin n → ℝ) (j : Fin n) :
    push (FiniteKernel.deterministic e) v j = v (e.symm j) := by
  simp [push, FiniteKernel.deterministic, ← e.symm_apply_eq, mul_ite]

theorem relabel_isSplit (e : Equiv.Perm (Fin n)) :
    IsSplit (FiniteKernel.deterministic e) := by
  refine ⟨e.symm, (split_iff_disjoint _ _).mpr ?_⟩
  intro i j hij
  simp [FiniteKernel.deterministic, ← e.symm_apply_eq, Ne.symm hij]

variable [NeZero n]

/-- Center the canonical basis at the uniform law. -/
noncomputable def centeredUnit (i : Fin n) : Fin n → ℝ :=
  fun j ↦ (if i = j then 1 else 0) - (n : ℝ)⁻¹

theorem centeredUnit_tangent (i : Fin n) : IsSimplexTangent (centeredUnit i) := by
  simp [centeredUnit, IsSimplexTangent, Finset.sum_sub_distrib, NeZero.ne n]

omit [NeZero n] in
theorem centeredUnit_span (v : Fin n → ℝ) (hv : IsSimplexTangent v) :
    ∑ i, v i • centeredUnit i = v := by
  unfold IsSimplexTangent at hv
  funext j
  simp [Finset.sum_apply, centeredUnit, mul_sub, mul_ite, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hv]

theorem uniform_permute (g : Family) (hg : Invariant g) (hn : 2 ≤ n)
    (e : Equiv.Perm (Fin n)) (i j : Fin n) :
    g n FiniteLaw.uniform (centeredUnit (e i)) (centeredUnit (e j)) =
      g n FiniteLaw.uniform (centeredUnit i) (centeredUnit j) := by
  let K := FiniteKernel.deterministic e
  have hp : ∀ k : Fin n, 0 < FiniteLaw.uniform k := by
    intro k
    simp [FiniteLaw.uniform]
    positivity
  have hu : K.predictive FiniteLaw.uniform = FiniteLaw.uniform := by
    apply FiniteLaw.ext_mass
    funext k
    exact relabel_push e FiniteLaw.uniform.mass k
  have hb : ∀ k, push K (centeredUnit k) = centeredUnit (e k) := by
    intro k
    funext x
    rw [relabel_push]
    simp [centeredUnit, e.eq_symm_apply]
  have h := hg hn hn FiniteLaw.uniform hp K (relabel_isSplit e) (by rw [hu]; exact hp)
    _ _ (centeredUnit_tangent i) (centeredUnit_tangent j)
  rw [hu, hb, hb] at h
  exact h

omit [NeZero n] in
theorem pair_permutation {i j a b : Fin n} (hij : i ≠ j) (hab : a ≠ b) :
    ∃ e : Equiv.Perm (Fin n), e i = a ∧ e j = b := by
  -- Use the same computable swap function with a direct involution proof.
  -- The bundled permutation inherits choice from its inverse proof.
  have invol (x y z : Fin n) : Equiv.swapCore x y (Equiv.swapCore x y z) = z := by
    unfold Equiv.swapCore
    by_cases hx : z = x
    · subst z
      by_cases hy : y = x
      · subst y
        rw [ite_eq_left rfl, ite_eq_left rfl]
      rw [ite_eq_left rfl, ite_eq_right hy, ite_eq_left rfl]
    rw [ite_eq_right hx]
    by_cases hy : z = y
    · rw [ite_eq_left hy, ite_eq_left rfl, hy]
    rw [ite_eq_right hy, ite_eq_right hx, ite_eq_right hy]
  let swap (x y : Fin n) : Equiv.Perm (Fin n) :=
    ⟨Equiv.swapCore x y, Equiv.swapCore x y, invol x y, invol x y⟩
  have left (x y : Fin n) : swap x y x = y := ite_eq_left rfl
  let t := swap i a
  have hia : t i = a := left i a
  have h : a ≠ t j := hia ▸ t.injective.ne hij
  refine ⟨t.trans (swap (t j) b), ?_, left _ _⟩
  change Equiv.swapCore (t j) b (t i) = a
  rw [hia, Equiv.swapCore, ite_eq_right h, ite_eq_right hab]

/-- At a uniform law the centered Gram matrix has only a diagonal and
an off-diagonal entry. Its second term vanishes on zero-sum vectors. -/
theorem uniform_dot (g : Family) (hg : Invariant g) (hn : 2 ≤ n) :
    ∃ a : ℝ, ∀ u v : Fin n → ℝ, IsSimplexTangent u → IsSimplexTangent v →
      g n FiniteLaw.uniform u v = a * (u ⬝ᵥ v) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁]
  let B := g n FiniteLaw.uniform
  let D := B (centeredUnit i₀) (centeredUnit i₀)
  let E := B (centeredUnit i₀) (centeredUnit i₁)
  have hmat (i j : Fin n) : B (centeredUnit i) (centeredUnit j) =
      (if i = j then D - E else 0) + E := by
    by_cases h : i = j
    · subst j
      simp only [↓reduceIte, sub_add_cancel]
      simpa [B, D] using (uniform_permute g hg hn (Equiv.swap i₀ i) i₀ i₀)
    · simp only [h, ↓reduceIte, zero_add]
      obtain ⟨e, ha, hb⟩ := pair_permutation hne h
      simpa only [ha, hb] using uniform_permute g hg hn e i₀ i₁
  have hrow (i : Fin n) (v : Fin n → ℝ) (hv : IsSimplexTangent v) :
      B (centeredUnit i) v = v i * (D - E) := by
    conv_lhs => rw [← centeredUnit_span v hv]
    unfold IsSimplexTangent at hv
    simp [map_sum, hmat, mul_add, Finset.sum_add_distrib, mul_ite, ← Finset.sum_mul, hv]
  refine ⟨D - E, fun u v hu hv ↦ ?_⟩
  change B u v = _
  conv_lhs => rw [← centeredUnit_span u hu]
  rw [map_sum, LinearMap.sum_apply, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hrow i v hv]
  ring

/-- Split a rational law into one equiprobable atom for every count. -/
theorem split_uniform (p : FiniteLaw (Fin m)) (k : Fin m → ℕ) (hk : ∀ i, 0 < k i)
    (hsum : ∑ i, k i = n) (hcount : ∀ i, p i = (k i : ℝ) / n) :
    ∃ K : FiniteKernel (Fin m) (Fin n), IsSplit K ∧
      K.predictive p = FiniteLaw.uniform := by
  let e : (Σ i, Fin (k i)) ≃ Fin n :=
    Fintype.equivFinOfCardEq (by simpa only [Fintype.card_sigma, Fintype.card_fin] using hsum)
  let read := fun j ↦ (e.symm j).1
  let K : FiniteKernel (Fin m) (Fin n) := {
    mass := fun i j ↦ if read j = i then (k i : ℝ)⁻¹ else 0
    nonneg := by intro i j; split <;> positivity
    sum_one := by
      intro i
      rw [← e.sum_comp, Fintype.sum_sigma]
      have hi : (k i : ℝ) ≠ 0 := by exact_mod_cast (hk i).ne'
      simp [read, hi]
  }
  have hd : ∀ i j, i ≠ read j → K i j = 0 := by
    intro i j hij
    simp [K, Ne.symm hij]
  refine ⟨K, ⟨read, (split_iff_disjoint K read).mpr hd⟩, ?_⟩
  apply FiniteLaw.ext_mass
  funext j
  change push K p.mass j = _
  rw [push_on_fiber K read hd, hcount]
  have hne : (k (read j) : ℝ) ≠ 0 := by exact_mod_cast (hk (read j)).ne'
  simp only [K, ↓reduceIte, FiniteLaw.uniform, Fintype.card_fin]
  field_simp

theorem uniform_ratio (g : Family) (hg : Invariant g) (hn : 2 ≤ n) :
    ∃ c : ℝ, ∀ u v : Fin n → ℝ, IsSimplexTangent u → IsSimplexTangent v →
      g n FiniteLaw.uniform u v =
        c * ∑ i, u i * v i / (FiniteLaw.uniform : FiniteLaw (Fin n)) i := by
  obtain ⟨a, ha⟩ := uniform_dot g hg hn
  refine ⟨a / n, fun u v hu hv ↦ ?_⟩
  rw [ha u v hu hv]
  simp only [dotProduct, FiniteLaw.uniform, Fintype.card_fin, div_inv_eq_mul,
    ← Finset.sum_mul]
  field_simp

theorem transport_uniform_ratio (g : Family) (hg : Invariant g) (hm : 2 ≤ m)
    (hn : 2 ≤ n) (c : ℝ)
    (hc : ∀ u v : Fin n → ℝ, IsSimplexTangent u → IsSimplexTangent v →
      g n FiniteLaw.uniform u v =
        c * ∑ i, u i * v i / (FiniteLaw.uniform : FiniteLaw (Fin n)) i)
    (p : FiniteLaw (Fin m)) (hp : ∀ i, 0 < p i)
    (k : Fin m → ℕ) (hk : ∀ i, 0 < k i)
    (hsum : ∑ i, k i = n) (hcount : ∀ i, p i = (k i : ℝ) / n)
    (u v : Fin m → ℝ) (hu : IsSimplexTangent u) (hv : IsSimplexTangent v) :
    g m p u v = c * ∑ i, u i * v i / p i := by
  obtain ⟨K, hs, hq⟩ := split_uniform p k hk hsum hcount
  have hpos : ∀ j, 0 < K.predictive p j := by
    rw [hq]
    intro j
    simp [FiniteLaw.uniform]
    positivity
  rw [← hg hm hn p hp K hs hpos u v hu hv, ← fisher_invariant p hp K hs hpos u v, hq]
  exact hc _ _ (push_tangent K u hu) (push_tangent K v hv)

/-- Fix the scale on two outcomes. Every rational law with total count N
and the fair bit split to the same uniform law on 2N outcomes. -/
noncomputable def scale (g : Family) : ℝ :=
  g 2 twoCategoricalLaw twoCategoricalTangent twoCategoricalTangent / 4

omit [NeZero n] in
theorem rational_classification (g : Family) (hg : Invariant g) (hm : 2 ≤ m)
    (p : FiniteLaw (Fin m)) (hp : ∀ i, 0 < p i)
    (k : Fin m → ℕ) (hk : ∀ i, 0 < k i)
    (hn : 0 < n) (hsum : ∑ i, k i = n) (hcount : ∀ i, p i = (k i : ℝ) / n)
    (u v : Fin m → ℝ) (hu : IsSimplexTangent u) (hv : IsSimplexTangent v) :
    g m p u v = scale g * ∑ i, u i * v i / p i := by
  have hn' : 2 ≤ 2 * n := by omega
  have : NeZero (2 * n) := ⟨by omega⟩
  obtain ⟨c, hc⟩ := uniform_ratio g hg hn'
  have hbit := transport_uniform_ratio g hg (by decide : 2 ≤ 2) hn' c hc
    twoCategoricalLaw (by intro i; norm_num [twoCategoricalLaw])
    (fun _ ↦ n) (fun _ ↦ hn) (by simp [two_mul])
    (by intro i; simp only [twoCategoricalLaw, Nat.cast_mul, Nat.cast_ofNat]; field_simp)
    _ _ twoCategoricalTangent_isSimplexTangent twoCategoricalTangent_isSimplexTangent
  have hscale : scale g = c := by
    unfold scale
    rw [hbit]
    norm_num [twoCategoricalLaw, twoCategoricalTangent, Fin.sum_univ_two]
  rw [hscale]
  refine transport_uniform_ratio g hg hm hn' c hc p hp (fun i ↦ 2 * k i)
    (fun i ↦ Nat.mul_pos (by decide) (hk i)) ?_ ?_ u v hu hv
  · rw [← Finset.mul_sum, hsum]
  · intro i
    rw [hcount, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    field_simp

open Filter Topology

/-- The only limits required are coordinatewise limits of interior laws,
with the two zero-sum arguments held fixed. -/
def InteriorContinuous (g : Family) : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ (p : FiniteLaw (Fin d)) {ι : Type} (l : Filter ι) (q : ι → FiniteLaw (Fin d)),
    (∀ i, 0 < p i) → (∀ t i, 0 < q t i) →
    (∀ i, Tendsto (fun t ↦ q t i) l (𝓝 (p i))) →
    ∀ u v, IsSimplexTangent u → IsSimplexTangent v →
      Tendsto (fun t ↦ g d (q t) u v) l (𝓝 (g d p u v))

def Positive (g : Family) : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ (p : FiniteLaw (Fin d)), (∀ i, 0 < p i) →
    ∀ u, IsSimplexTangent u → u ≠ 0 → 0 < g d p u u

theorem scale_pos (g : Family) (h : Positive g) : 0 < scale g := by
  exact div_pos (h (by decide : 2 ≤ 2) twoCategoricalLaw
    (by intro i; norm_num [twoCategoricalLaw]) _ twoCategoricalTangent_isSimplexTangent
    twoCategoricalTangent_ne_zero) (by norm_num)

theorem classification (g : Family) (hg : Invariant g) (hc : InteriorContinuous g)
    (hm : 2 ≤ m) (p : FiniteLaw (Fin m)) (hp : ∀ i, 0 < p i)
    (u v : Fin m → ℝ) (hu : IsSimplexTangent u) (hv : IsSimplexTangent v) :
    g m p u v = scale g * ∑ i, u i * v i / p i := by
  have : NeZero m := ⟨by omega⟩
  let k := fun (t : ℝ) (i : Fin m) ↦ ⌊p i * t⌋₊ + 1
  let N := fun t ↦ ∑ i, k t i
  have hk (t : ℝ) (i : Fin m) : 0 < k t i := Nat.succ_pos _
  have hN (t : ℝ) : 0 < N t := Finset.sum_pos (fun i _ ↦ hk t i) Finset.univ_nonempty
  let q := fun t ↦ (⟨fun i ↦ (k t i : ℝ) / N t,
    fun i ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    by
      rw [← Finset.sum_div, ← Nat.cast_sum]
      exact div_self (ne_of_gt (Nat.cast_pos.mpr (hN t)))⟩ : FiniteLaw (Fin m))
  have hq (t : ℝ) (i : Fin m) : 0 < q t i :=
    div_pos (Nat.cast_pos.mpr (hk t i)) (Nat.cast_pos.mpr (hN t))
  have hk_lim (i : Fin m) :
      Tendsto (fun t ↦ (k t i : ℝ) / t) atTop (𝓝 (p i)) := by
    simpa [k, add_div] using (tendsto_nat_floor_mul_div_atTop (p.nonneg i)).add
      (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hN_lim : Tendsto (fun t ↦ (N t : ℝ) / t) atTop (𝓝 1) := by
    simpa [N, Finset.sum_div, p.sum_one] using
      (tendsto_finsetSum Finset.univ (fun i _ ↦ hk_lim i))
  have hq_lim (i : Fin m) : Tendsto (fun t ↦ q t i) atTop (𝓝 (p i)) := by
    have hlim := (hk_lim i).div hN_lim one_ne_zero
    rw [div_one] at hlim
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    change (k t i : ℝ) / t / ((N t : ℝ) / t) = (k t i : ℝ) / N t
    field_simp
  have hlim := hc hm p atTop q hp hq hq_lim u v hu hv
  apply tendsto_nhds_unique hlim
  have hratio (t : ℝ) :
      g m (q t) u v = scale g * ∑ i, u i * v i / q t i :=
    rational_classification g hg hm (q t) (hq t) (k t) (hk t) (hN t) rfl
      (fun _ ↦ rfl) u v hu hv
  simp_rw [hratio]
  exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ ↦
    tendsto_const_nhds.div (hq_lim i) (hp i).ne')

theorem invariant_iff_scaled_fisher (g : Family) (hpos : Positive g)
    (hc : InteriorContinuous g) :
    Invariant g ↔ ∃ c : ℝ, 0 < c ∧ ∀ {d : ℕ}, 2 ≤ d → ∀ (p : FiniteLaw (Fin d)),
      (∀ i, 0 < p i) → ∀ u v, IsSimplexTangent u → IsSimplexTangent v →
        g d p u v = c * ∑ i, u i * v i / p i := by
  constructor
  · intro hg
    exact ⟨scale g, scale_pos g hpos, fun {_} ↦ classification g hg hc⟩
  · rintro ⟨c, _, h⟩ m n hm hn p hp K hs hq u v hu hv
    rw [h hn _ hq _ _ (push_tangent K u hu) (push_tangent K v hv), h hm p hp u v hu hv,
      fisher_invariant p hp K hs hq u v]

/-- Bundle the existing categorical Fisher form. The arbitrary zero extension
on the boundary never enters the interior theorem. -/
noncomputable def fisherFamily : Family := by
  classical
  intro d p
  by_cases hp : ∀ i, 0 < p i
  · let model := (categoricalFisherCarrier p hp).model
    exact {
      toFun := fun u ↦ {
        toFun := fisherMetric model u
        map_add' := fun v w ↦ fisherMetric_add_right model u v w
        map_smul' := fun c v ↦ fisherMetric_smul_right model c u v
      }
      map_add' := fun u v ↦ LinearMap.ext fun w ↦ fisherMetric_add_left model u v w
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦ fisherMetric_smul_left model c u v
    }
  · exact 0

theorem fisherFamily_eq (p : FiniteLaw (Fin m)) (hp : ∀ i, 0 < p i)
    (u v : Fin m → ℝ) (hu : IsSimplexTangent u) (hv : IsSimplexTangent v) :
    fisherFamily m p u v = ∑ i, u i * v i / p i := by
  simp only [fisherFamily, dite_eq_left hp]
  exact categorical_metric_on_tangents p hp u v hu hv

theorem fisherFamily_pos : Positive fisherFamily := by
  intro d _ p hp u hu hne
  rw [fisherFamily_eq p hp u u hu hu, ← categorical_metric_on_tangents p hp u u hu hu]
  exact categorical_metric_pos p hp u hu hne

theorem fisherFamily_continuous : InteriorContinuous fisherFamily := by
  intro d _ p ι l q hp hq hlim u v hu hv
  simp_rw [fisherFamily_eq p hp u v hu hv,
    fun t ↦ fisherFamily_eq (q t) (hq t) u v hu hv]
  exact tendsto_finsetSum _ fun i _ ↦ tendsto_const_nhds.div (hlim i) (hp i).ne'

theorem fisherFamily_invariant : Invariant fisherFamily := by
  apply (invariant_iff_scaled_fisher _ fisherFamily_pos fisherFamily_continuous).mpr
  refine ⟨1, one_pos, fun {_} _ p hp u v hu hv ↦ ?_⟩
  rw [one_mul, fisherFamily_eq p hp u v hu hv]

/-- Split the second atom in half, leaving the first atom unchanged. -/
noncomputable def splitTwoThree : FiniteKernel (Fin 2) (Fin 3) where
  mass := ![![1, 0, 0], ![0, 1 / 2, 1 / 2]]
  nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num
  sum_one i := by fin_cases i <;> norm_num [Fin.sum_univ_three]

noncomputable def splitSource : FiniteLaw (Fin 2) where
  mass := ![1 / 3, 2 / 3]
  nonneg i := by fin_cases i <;> norm_num
  sum_one := by norm_num [Fin.sum_univ_two]

theorem splitTwoThree_law :
    IsSplit splitTwoThree ∧ splitTwoThree.predictive splitSource = FiniteLaw.uniform := by
  constructor
  · refine ⟨![0, 1, 1], (split_iff_disjoint _ _).mpr ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [splitTwoThree]
  · apply FiniteLaw.ext_mass
    funext j
    fin_cases j <;> norm_num [FiniteKernel.predictive_mass, Fin.sum_univ_two,
      splitSource, splitTwoThree, FiniteLaw.uniform]

/-- Euclidean energy is permutation invariant but changes under this split. -/
theorem splitTwoThree_energies :
    let v := twoCategoricalTangent
    let w := push splitTwoThree v
    w = ![1, -(1 / 2), -(1 / 2)] ∧
      fisherFamily 2 splitSource v v = 9 / 2 ∧
      fisherFamily 3 FiniteLaw.uniform w w = 9 / 2 ∧
      (v ⬝ᵥ v) = 2 ∧ (w ⬝ᵥ w) = 3 / 2 := by
  have hp : ∀ i, 0 < splitSource i := by
    intro i
    fin_cases i <;> norm_num [splitSource]
  have hq : ∀ j, 0 < splitTwoThree.predictive splitSource j := by
    rw [splitTwoThree_law.2]
    intro j
    norm_num [FiniteLaw.uniform]
  have hv := twoCategoricalTangent_isSimplexTangent
  have h := fisherFamily_invariant (by decide : 2 ≤ 2) (by decide : 2 ≤ 3)
    splitSource hp splitTwoThree splitTwoThree_law.1 hq _ _ hv hv
  rw [splitTwoThree_law.2] at h
  have hw : push splitTwoThree twoCategoricalTangent = ![1, -(1 / 2), -(1 / 2)] := by
    funext j
    fin_cases j <;> norm_num [push, splitTwoThree, twoCategoricalTangent, Fin.sum_univ_two]
  dsimp only
  rw [h, fisherFamily_eq _ hp _ _ hv hv, hw]
  norm_num [dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, splitSource, twoCategoricalTangent]

/-- Complete erasure kills a nonzero tangent and has no deterministic inverse. -/
theorem erasure_control :
    let K := FiniteKernel.deterministic (fun _ : Fin 2 ↦ (0 : Fin 2))
    twoCategoricalTangent ≠ 0 ∧ push K twoCategoricalTangent = 0 ∧ ¬ IsSplit K := by
  refine ⟨twoCategoricalTangent_ne_zero, ?_, ?_⟩
  · funext j
    simp [push, Fin.sum_univ_two, FiniteKernel.deterministic, twoCategoricalTangent]
  · rintro ⟨read, h⟩
    have hs := (split_iff_disjoint _ _).mp h
    have hzero : (0 : Fin 2) = read 0 := by
      by_contra hne
      simpa [FiniteKernel.deterministic] using hs 0 0 hne
    have hone : (1 : Fin 2) = read 0 := by
      by_contra hne
      simpa [FiniteKernel.deterministic] using hs 1 0 hne
    exact zero_ne_one (hzero.trans hone.symm)

theorem euclidean_relabeling (e : Equiv.Perm (Fin m)) (v : Fin m → ℝ) :
    let w := push (FiniteKernel.deterministic e) v
    (w ⬝ᵥ w) = (v ⬝ᵥ v) := by
  simp only [dotProduct, relabel_push]
  exact e.symm.sum_comp (fun i ↦ v i * v i)

end Refinement

end FEP.GeometricOptimization
