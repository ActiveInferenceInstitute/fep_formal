import FepSketches.decision_risk
import FepSketches.active_inference
import FepSketches.controlled_markov
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Reference measures and the limit of finite observation models

The finite score uses probability masses. To approximate a score on densities
one must account for the reference mass of each cell. We derive quantitative
bounds for the pragmatic and epistemic terms and pass to the shrinking-mesh
limit, allowing the alphabet to change at each step.
-/

open MeasureTheory Filter FEP.ActiveInference FEP.FiniteInformation
  FEP.DecisionRisk FEP.ControlledMarkov
open scoped Topology ENNReal

namespace FEP.ObservationLimit
noncomputable section

variable {Ω I A S : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [Fintype I] [Fintype A] [Fintype S]

/-- A strictly positive normalized density relative to μ. -/
structure Density (μ : Measure Ω) where
  f : Ω → ℝ
  pos : ∀ x, 0 < f x
  int : Integrable f μ
  norm : (∫ x, f x ∂μ) = 1

/-- A finite measurable partition. Every listed cell has positive finite volume. -/
structure Cells (μ : Measure Ω) (I : Type*) [Fintype I] where
  cell : I → Set Ω
  measurable : ∀ i, MeasurableSet (cell i)
  disjoint : Pairwise (Function.onFun Disjoint cell)
  cover : (⋃ i, cell i) = Set.univ
  volume_pos : ∀ i, 0 < μ.real (cell i)

variable (P : Cells μ I) (p q : Density μ)

theorem sum_cells (g : Ω → ℝ) (hg : Integrable g μ) :
    ∑ i, ∫ x in P.cell i, g x ∂μ = ∫ x, g x ∂μ := by
  rw [← integral_iUnion_fintype P.measurable P.disjoint (fun _ => hg.integrableOn),
    P.cover, setIntegral_univ]

/-- Actual cell masses obtained by integrating the density. -/
def histogram : FiniteLaw I where
  mass i := ∫ x in P.cell i, p.f x ∂μ
  nonneg i := setIntegral_nonneg (P.measurable i) (fun x _ => (p.pos x).le)
  sum_one := (sum_cells P p.f p.int).trans p.norm

theorem histogram_pos (i : I) : 0 < histogram P p i := by
  have hs : Function.support p.f = Set.univ :=
    Set.eq_univ_of_forall fun x => (p.pos x).ne'
  change 0 < ∫ x in P.cell i, p.f x ∂μ
  rw [setIntegral_pos_iff_support_of_nonneg_ae
        (Eventually.of_forall fun x => (p.pos x).le) p.int.integrableOn, hs, Set.univ_inter]
  exact (ENNReal.toReal_pos_iff.mp (P.volume_pos i)).1

def average (i : I) : ℝ := histogram P q i / μ.real (P.cell i)

theorem average_pos (i : I) : 0 < average P q i :=
  div_pos (histogram_pos P q i) (P.volume_pos i)

/-- Adjust each reported cost by the log reference volume of its own cell. -/
def volumeTerm (r : FiniteLaw I) : ℝ := ∑ i, r i * Real.log (μ.real (P.cell i))

def cellCost : ℝ := ∑ i, -Real.log (average P q i) * histogram P p i

def cost : ℝ := ∫ x, -Real.log (q.f x) * p.f x ∂μ

theorem cost_identity :
    cellCost P p q =
      crossEntropy (histogram P p) (histogram P q) + volumeTerm P (histogram P p) := by
  rw [cellCost, crossEntropy, volumeTerm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [average, Real.log_div (histogram_pos P q i).ne' (P.volume_pos i).ne']
  ring

/-- Control of the log density inside individual partition cells. -/
def Osc (e : ℝ) : Prop :=
  ∀ i, ∀ x ∈ P.cell i, ∀ y ∈ P.cell i, |Real.log (q.f x) - Real.log (q.f y)| ≤ e

theorem log_average_error {e : ℝ} (h : Osc P q e)
    (i : I) (x : Ω) (hx : x ∈ P.cell i) :
    |Real.log (average P q i) - Real.log (q.f x)| ≤ e := by
  have hv := P.volume_pos i
  have hfin := (ENNReal.toReal_pos_iff.mp hv).2
  have hc (r : ℝ) : IntegrableOn (fun _ : Ω => r) (P.cell i) μ :=
    integrableOn_const hfin.ne
  have hlo : Real.log (q.f x) - e ≤ Real.log (average P q i) := by
    apply (Real.le_log_iff_exp_le (average_pos P q i)).mpr
    apply (le_div_iff₀ hv).mpr
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    apply setIntegral_mono_on (hc _) q.int.integrableOn (P.measurable i)
    intro y hy
    apply (Real.le_log_iff_exp_le (q.pos y)).mp
    linarith [(abs_le.mp (h i x hx y hy)).2]
  have hhi : Real.log (average P q i) ≤ Real.log (q.f x) + e := by
    apply (Real.log_le_iff_le_exp (average_pos P q i)).mpr
    apply (div_le_iff₀ hv).mpr
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    apply setIntegral_mono_on q.int.integrableOn (hc _) (P.measurable i)
    intro y hy
    apply (Real.log_le_iff_le_exp (q.pos y)).mp
    linarith [(abs_le.mp (h i x hx y hy)).1]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Integrability of the continuous score follows from the oscillation bound. -/
theorem cost_integrable {e : ℝ} (h : Osc P q e) :
    Integrable (fun x => -Real.log (q.f x) * p.f x) μ := by
  apply p.int.bdd_mul (c := (∑ i, |Real.log (average P q i)|) + e)
    q.int.aestronglyMeasurable.aemeasurable.log.aestronglyMeasurable.neg
  refine Eventually.of_forall fun x => ?_
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (P.cover.symm ▸ Set.mem_univ x : x ∈ ⋃ i, P.cell i)
  rw [Real.norm_eq_abs, Pi.neg_apply, abs_neg]
  have hsum := Finset.single_le_sum (f := fun j => |Real.log (average P q j)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have he := abs_le.mp (log_average_error P q h i x hi)
  exact abs_le.mpr ⟨by linarith [neg_le_abs (Real.log (average P q i))],
    by linarith [le_abs_self (Real.log (average P q i))]⟩

theorem cost_error {e : ℝ} (h : Osc P q e) :
    |cellCost P p q - cost p q| ≤ e := by
  have hg := cost_integrable P p q h
  rw [cellCost, cost, ← sum_cells P _ hg, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, e * histogram P p i := by
      refine Finset.sum_le_sum fun i _ => ?_
      have low := setIntegral_mono_on
        (p.int.const_mul (-Real.log (average P q i) - e)).integrableOn
        hg.integrableOn (P.measurable i) (fun x hx => mul_le_mul_of_nonneg_right
          (by linarith [(abs_le.mp (log_average_error P q h i x hx)).1]) (p.pos x).le)
      have high := setIntegral_mono_on hg.integrableOn
        (p.int.const_mul (-Real.log (average P q i) + e)).integrableOn
        (P.measurable i) (fun x hx => mul_le_mul_of_nonneg_right
          (by linarith [(abs_le.mp (log_average_error P q h i x hx)).2]) (p.pos x).le)
      rw [integral_const_mul] at low high
      change |-Real.log (average P q i) * (∫ x in P.cell i, p.f x ∂μ) -
        (∫ x in P.cell i, -Real.log (q.f x) * p.f x ∂μ)| ≤ e * (∫ x in P.cell i, p.f x ∂μ)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ = e := by rw [← Finset.mul_sum, (histogram P p).sum_one, mul_one]

/-- The finite KL is a difference of corrected costs. All reference terms cancel. -/
theorem cell_kl :
    finiteKL (histogram P p) (histogram P q) = cellCost P p q - cellCost P p p := by
  have he := finiteKL_eq_crossEntropy_sub_entropy (histogram P p) (histogram P p)
    (histogram_pos P p)
  rw [finiteKL_self] at he
  rw [cost_identity, cost_identity, finiteKL_eq_crossEntropy_sub_entropy _ _ (histogram_pos P q)]
  linarith

def divergence : ℝ := cost p q - cost p p

theorem divergence_integral {a b : ℝ} (hp : Osc P p a) (hq : Osc P q b) :
    divergence p q = ∫ x, p.f x * Real.log (p.f x / q.f x) ∂μ := by
  rw [divergence, cost, cost, ← integral_sub (cost_integrable P p q hq) (cost_integrable P p p hp)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [Real.log_div (p.pos x).ne' (q.pos x).ne']
  ring

theorem kl_error {a b : ℝ} (hp : Osc P p a) (hq : Osc P q b) :
    |finiteKL (histogram P p) (histogram P q) - divergence p q| ≤ a + b := by
  rw [cell_kl, divergence]
  have hlo := abs_le.mp (cost_error P p p hp)
  have hhi := abs_le.mp (cost_error P p q hq)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A finite hidden state may have zero predictive mass. -/
def mixture (s : FiniteLaw S) (k : S → Density μ) : Density μ where
  f x := ∑ z, s z * (k z).f x
  pos x := by
    have ht : 0 < ∑ z, s z := s.sum_one.symm ▸ zero_lt_one
    obtain ⟨z, hz, h⟩ := (Finset.sum_pos_iff_of_nonneg (fun z _ => s.nonneg z)).mp ht
    exact (Finset.sum_pos_iff_of_nonneg
      (fun i _ => mul_nonneg (s.nonneg i) ((k i).pos x).le)).mpr
      ⟨z, hz, mul_pos h ((k z).pos x)⟩
  int := integrable_finsetSum _ fun z _ => (k z).int.const_mul _
  norm := by
    rw [integral_finsetSum _ fun z _ => (k z).int.const_mul (s z)]
    simp_rw [integral_const_mul, Density.norm, mul_one]
    exact s.sum_one

variable (s : FiniteLaw S) (k : S → Density μ)

/-- The same log oscillation controls every convex mixture of sensor rows. -/
theorem mixture_osc {e : ℝ} (h : ∀ z, Osc P (k z) e) :
    Osc P (mixture s k) e := by
  have upper (i : I) (x : Ω) (hx : x ∈ P.cell i) (y : Ω) (hy : y ∈ P.cell i) :
      Real.log ((mixture s k).f x) - Real.log ((mixture s k).f y) ≤ e := by
    rw [sub_le_iff_le_add, Real.log_le_iff_le_exp ((mixture s k).pos x),
      Real.exp_add, Real.exp_log ((mixture s k).pos y)]
    change ∑ z, s z * (k z).f x ≤ Real.exp e * ∑ z, s z * (k z).f y
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have he := (abs_le.mp (h z i x hx y hy)).2
    rw [sub_le_iff_le_add, Real.log_le_iff_le_exp ((k z).pos x),
      Real.exp_add, Real.exp_log ((k z).pos y)] at he
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left he (s.nonneg z)
  intro i x hx y hy
  exact abs_le.mpr ⟨by linarith [upper i y hy x hx], upper i x hx y hy⟩

def sensor : FiniteKernel S I where
  mass z := (histogram P (k z)).mass
  nonneg z := (histogram P (k z)).nonneg
  sum_one z := (histogram P (k z)).sum_one

theorem predictive_histogram :
    (sensor P k).predictive s = histogram P (mixture s k) := by
  apply FiniteLaw.ext_mass
  funext i
  change _ = ∫ x in P.cell i, ∑ z, s z * (k z).f x ∂μ
  rw [integral_finsetSum _ fun z _ => ((k z).int.const_mul (s z)).integrableOn]
  simp_rw [integral_const_mul]
  rfl

/-- The continuous information is the mean log density ratio against the mixture. -/
def information : ℝ := ∑ z, s z * divergence (k z) (mixture s k)

theorem information_error {e : ℝ} (h : ∀ z, Osc P (k z) e) :
    |mutualInformation ((sensor P k).joint s) - information s k| ≤ 2 * e := by
  rw [mutualInformation_eq_mean_row_KL, predictive_histogram, information,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ z, s z * (e + e) := by
      refine Finset.sum_le_sum fun z _ => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (s.nonneg z)]
      exact mul_le_mul_of_nonneg_left
        (kl_error P _ _ (h z) (mixture_osc P s k h)) (s.nonneg z)
    _ = _ := by rw [← Finset.sum_mul, s.sum_one]; ring

/-- The state and policy carriers stay finite while the sensor uses densities. -/
structure Model (μ : Measure Ω) (A S : Type*) [Fintype A] [Fintype S] where
  initial : FiniteLaw S
  transition : A → FiniteKernel S S
  likelihood : S → Density μ
  preference : Density μ
  prior : FiniteLaw A

variable (M : Model μ A S)

def states (a : A) : FiniteLaw S := (M.transition a).predictive M.initial

def finiteModel : GenerativeModel A S I :=
  ⟨M.initial, M.transition, sensor P M.likelihood, histogram P M.preference, M.prior⟩

def score (a : A) : ℝ :=
  cost (mixture (states M a) M.likelihood) M.preference - information (states M a) M.likelihood

/-- Add the expected log volume once. The epistemic term already uses ratios. -/
def adjustedScore (a : A) : ℝ :=
  expectedFreeEnergy (finiteModel P M) a + volumeTerm P (predictedOutcome (finiteModel P M) a)

theorem adjustedScore_eq (a : A) :
    adjustedScore P M a = cellCost P (mixture (states M a) M.likelihood) M.preference -
      mutualInformation ((sensor P M.likelihood).joint (states M a)) := by
  rw [adjustedScore, expectedFreeEnergy, pragmaticCost, cost_identity,
    ← predictive_histogram]
  change crossEntropy _ _ - _ + _ = crossEntropy (predictedOutcome (finiteModel P M) a)
    (finiteModel P M).preferences + volumeTerm P (predictedOutcome (finiteModel P M) a)
      - epistemicValue (finiteModel P M) a
  ring

theorem score_error {u v : ℝ} (h : Osc P M.preference u)
    (hk : ∀ z, Osc P (M.likelihood z) v) (a : A) :
    |adjustedScore P M a - score M a| ≤ u + 2 * v := by
  rw [adjustedScore_eq, score]
  have hc := abs_le.mp (cost_error P (mixture (states M a) M.likelihood) _ h)
  have hi := abs_le.mp (information_error P (states M a) M.likelihood hk)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Interface to the normalized prior-weighted Boltzmann posterior.
Policy prior atoms may vanish. Odds only compare positive-prior policies. -/
def posterior (γ : ℝ) (g : A → ℝ) : FiniteLaw A :=
  boltzmannPosterior M.prior (fun a => γ * g a)

def logOdds (π : FiniteLaw A) (a b : A) : ℝ := Real.log (π a / π b)

variable (γ : ℝ) (a b : A) (ha : 0 < M.prior a) (hb : 0 < M.prior b)
include ha hb in
theorem posterior_odds (g : A → ℝ) :
    logOdds (posterior M γ g) a b = logOdds M.prior a b - γ * (g a - g b) := by
  have hp (j : A) (hj : 0 < M.prior j) : 0 < posterior M γ g j :=
    (boltzmannPosterior_pos_iff _ _ _).mpr hj
  rw [logOdds, logOdds, Real.log_div (hp a ha).ne' (hp b hb).ne', Real.log_div ha.ne' hb.ne',
    posterior, log_boltzmannPosterior _ _ _ ha, log_boltzmannPosterior _ _ _ hb]
  ring

include ha hb in
theorem odds_error {u v : ℝ} (h : Osc P M.preference u)
    (hk : ∀ z, Osc P (M.likelihood z) v) :
    |logOdds (posterior M γ (adjustedScore P M)) a b -
      logOdds (posterior M γ (score M)) a b| ≤ |γ| * (2 * (u + 2 * v)) := by
  rw [posterior_odds M γ a b ha hb, posterior_odds M γ a b ha hb,
    sub_sub_sub_cancel_left, ← mul_sub, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg γ)
  have h₁ := abs_le.mp (score_error P M h hk a)
  have h₂ := abs_le.mp (score_error P M h hk b)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The same correction can be implemented by normalizing the cell averages. -/
def densityModel : GenerativeModel A S I :=
  { finiteModel P M with
    preferences := boltzmannPosterior (histogram P M.preference)
      (fun i => Real.log (μ.real (P.cell i))) }

def averageNormalizer : ℝ :=
  boltzmannPartition (histogram P M.preference) (fun i => Real.log (μ.real (P.cell i)))

theorem averageNormalizer_eq :
    averageNormalizer P M = ∑ i, average P M.preference i := by
  apply Finset.sum_congr rfl
  intro i _
  rw [boltzmannWeight, Real.exp_neg, Real.exp_log (P.volume_pos i), average, div_eq_mul_inv]

theorem densityModel_fullSupport (hs : ∀ a z, 0 < states M a z) : FullSupport (densityModel P M) where
  state_pos := hs
  outcome_pos a i := by
    change 0 < (sensor P M.likelihood).predictive (states M a) i
    rw [predictive_histogram]
    exact histogram_pos _ _ _
  preference_pos i := (boltzmannPosterior_pos_iff _ _ _).mpr (histogram_pos P M.preference i)

theorem densityModel_score :
    expectedFreeEnergy (densityModel P M) a =
      adjustedScore P M a + Real.log (averageNormalizer P M) := by
  let r := predictedOutcome (finiteModel P M) a
  have hc : crossEntropy r (densityModel P M).preferences =
      crossEntropy r (finiteModel P M).preferences +
        volumeTerm P r + Real.log (averageNormalizer P M) := by
    have term (i : I) : -r i * Real.log ((densityModel P M).preferences i) =
        -r i * Real.log ((finiteModel P M).preferences i) + r i * Real.log (μ.real (P.cell i))
          + r i * Real.log (averageNormalizer P M) := by
      change -r i * Real.log (boltzmannPosterior (histogram P M.preference)
        (fun j => Real.log (μ.real (P.cell j))) i) = _
      rw [log_boltzmannPosterior _ _ _ (histogram_pos P M.preference i)]
      change -r i * (Real.log ((finiteModel P M).preferences i) -
        Real.log (μ.real (P.cell i)) - Real.log (averageNormalizer P M)) = _
      ring
    simp_rw [crossEntropy, term, Finset.sum_add_distrib, ← Finset.sum_mul, r.sum_one, one_mul]
    rfl
  change crossEntropy r (densityModel P M).preferences - epistemicValue (finiteModel P M) a =
    crossEntropy r (finiteModel P M).preferences - epistemicValue (finiteModel P M) a +
      volumeTerm P r + Real.log (averageNormalizer P M)
  linarith

theorem densityModel_posterior (hs : FullSupport (densityModel P M)) :
    policyPosterior γ (densityModel P M) hs = posterior M γ (adjustedScore P M) := by
  let c := Real.exp (-γ * Real.log (averageNormalizer P M))
  let E := fun j => γ * adjustedScore P M j
  have hw (j : A) :
      policyWeight γ (densityModel P M) j = boltzmannWeight M.prior E j * c := by
    rw [policyWeight, densityModel_score, mul_add, Real.exp_add, ← mul_assoc, neg_mul]
    rfl
  have hz : policyPartition γ (densityModel P M) = boltzmannPartition M.prior E * c := by
    rw [policyPartition, boltzmannPartition, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => hw j
  apply FiniteLaw.ext_mass
  funext j
  change policyWeight γ (densityModel P M) j / policyPartition γ (densityModel P M) =
    boltzmannWeight M.prior E j / boltzmannPartition M.prior E
  rw [hw, hz, mul_div_mul_right _ _ (show c ≠ 0 from (Real.exp_pos _).ne')]

/-- A raw mass score gives a policy-independent shift precisely when expected
log volumes agree. Equal-volume cells are a sufficient special case. -/
theorem raw_contrast_iff :
    expectedFreeEnergy (finiteModel P M) a - expectedFreeEnergy (finiteModel P M) b =
      adjustedScore P M a - adjustedScore P M b ↔
    volumeTerm P (predictedOutcome (finiteModel P M) a) =
      volumeTerm P (predictedOutcome (finiteModel P M) b) := by
  unfold adjustedScore
  constructor <;> intro h <;> linarith

theorem equal_volumes {v : ℝ} (h : ∀ i, μ.real (P.cell i) = v) (r : FiniteLaw I) :
    volumeTerm P r = Real.log v := by
  simp_rw [volumeTerm, h, ← Finset.sum_mul, r.sum_one, one_mul]

section Limits

variable [PseudoMetricSpace Ω]

def Mesh (d : ℝ) : Prop := ∀ i, ∀ x ∈ P.cell i, ∀ y ∈ P.cell i, dist x y ≤ d

open scoped NNReal

variable {d : ℝ} {L B : ℝ≥0}

theorem osc_of_mesh (h : Mesh P d) (hq : LipschitzWith L (fun x => Real.log (q.f x))) :
    Osc P q (L * d) := by
  intro i x hx y hy
  rw [← Real.dist_eq]
  exact (hq.dist_le_mul x y).trans (mul_le_mul_of_nonneg_left (h i x hx y hy) L.coe_nonneg)

variable (hq : LipschitzWith L (fun x => Real.log (M.preference.f x)))
  (hk : ∀ z, LipschitzWith B (fun x => Real.log ((M.likelihood z).f x)))

include hq hk

theorem mesh_error (h : Mesh P d) :
    |adjustedScore P M a - score M a| ≤ ((L : ℝ) + 2 * B) * d := by
  rw [add_mul, mul_assoc]
  exact score_error P M (osc_of_mesh P _ h hq) (fun z => osc_of_mesh P _ h (hk z)) a

variable {J : ℕ → Type*} [∀ n, Fintype (J n)] (Ps : ∀ n, Cells μ (J n)) {δ : ℕ → ℝ}
  (hm : ∀ n, Mesh (Ps n) (δ n)) (hδ : Tendsto δ atTop (𝓝 0))

include hm hδ

/-- Convergence permits varying finite alphabets. Nestedness is unnecessary. -/
theorem score_tendsto :
    Tendsto (fun n => adjustedScore (Ps n) M a) atTop (𝓝 (score M a)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun n => (Real.norm_eq_abs _).le.trans (mesh_error (Ps n) M a hq hk (hm n)))
  simpa using hδ.const_mul ((L : ℝ) + 2 * B)

include ha hb in
theorem logOdds_tendsto :
    Tendsto (fun n => logOdds (posterior M γ (adjustedScore (Ps n) M)) a b)
      atTop (𝓝 (logOdds (posterior M γ (score M)) a b)) := by
  simp_rw [posterior_odds M γ a b ha hb]
  exact tendsto_const_nhds.sub (((score_tendsto M a hq hk Ps hm hδ).sub
    (score_tendsto M b hq hk Ps hm hδ)).const_mul γ)

/-- All posterior masses converge, including zeros of the policy prior. -/
theorem posterior_tendsto :
    Tendsto (fun n => posterior M γ (adjustedScore (Ps n) M) a)
      atTop (𝓝 (posterior M γ (score M) a)) := by
  let E := fun n j => γ * adjustedScore (Ps n) M j
  let F := fun j => γ * score M j
  have weights (j : A) : Tendsto (fun n => boltzmannWeight M.prior (E n) j)
      atTop (𝓝 (boltzmannWeight M.prior F j)) := by
    exact (((score_tendsto M j hq hk Ps hm hδ).const_mul γ).neg.rexp).const_mul (M.prior j)
  have totals : Tendsto (fun n => boltzmannPartition M.prior (E n))
      atTop (𝓝 (boltzmannPartition M.prior F)) :=
    tendsto_finsetSum Finset.univ fun j _ => weights j
  exact (weights a).div totals (boltzmannPartition_pos M.prior F).ne'

theorem policyPosterior_tendsto (hs : ∀ j z, 0 < states M j z) :
    Tendsto (fun n => policyPosterior γ (densityModel (Ps n) M)
      (densityModel_fullSupport (Ps n) M hs) a) atTop (𝓝 (posterior M γ (score M) a)) := by
  simp_rw [densityModel_posterior]
  exact posterior_tendsto M γ a hq hk Ps hm hδ

end Limits

/-- A refinement can divide different cells into different numbers of pieces.
For widths h/2^j, the entire policy-dependent bias is a mean extra depth. -/
def meanDepth (j : I → ℕ) (r : FiniteLaw I) : ℝ := ∑ i, r i * (j i : ℝ)

theorem dyadic_volume (j : I → ℕ) {h : ℝ} (hh : 0 < h)
    (vol : ∀ i, μ.real (P.cell i) = h / 2 ^ j i) (r : FiniteLaw I) :
    volumeTerm P r = Real.log h - meanDepth j r * Real.log 2 := by
  have cell (i : I) : r i * Real.log (μ.real (P.cell i)) =
      r i * Real.log h - (r i * j i) * Real.log 2 := by
    rw [vol, Real.log_div hh.ne' (by positivity), Real.log_pow]
    ring
  simp_rw [volumeTerm, cell, Finset.sum_sub_distrib, ← Finset.sum_mul, r.sum_one, one_mul]
  rfl

include ha hb in
theorem raw_logOdds_bias (j : I → ℕ) {h : ℝ} (hh : 0 < h)
    (vol : ∀ i, μ.real (P.cell i) = h / 2 ^ j i) :
    logOdds (posterior M γ (expectedFreeEnergy (finiteModel P M))) a b -
      logOdds (posterior M γ (adjustedScore P M)) a b =
        -γ * (meanDepth j (predictedOutcome (finiteModel P M) a) -
          meanDepth j (predictedOutcome (finiteModel P M) b)) * Real.log 2 := by
  rw [posterior_odds M γ a b ha hb, posterior_odds M γ a b ha hb,
    adjustedScore, adjustedScore, dyadic_volume P j hh vol, dyadic_volume P j hh vol]
  ring
section Coordinates

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
  {τ : Ξ ≃ᵐ Ω} (hτ : MeasurePreserving τ ν μ)

/-- Transport the reference together with the density across a measurable
coordinate equivalence. No Jacobian is inserted a second time. -/
def pull (p : Density μ) : Density ν where
  f := p.f ∘ τ
  pos x := p.pos (τ x)
  int := hτ.integrable_comp_of_integrable p.int
  norm := (hτ.integral_comp' p.f).trans p.norm

def pullCells (P : Cells μ I) : Cells ν I where
  cell i := τ ⁻¹' P.cell i
  measurable i := τ.measurable (P.measurable i)
  disjoint _ _ h := (P.disjoint h).preimage τ
  cover := by rw [← Set.preimage_iUnion, P.cover, Set.preimage_univ]
  volume_pos i := by
    rw [hτ.measureReal_preimage (P.measurable i).nullMeasurableSet]
    exact P.volume_pos i

theorem pull_histogram :
    histogram (pullCells hτ P) (pull hτ p) = histogram P p := by
  apply FiniteLaw.ext_mass
  funext i
  exact (hτ.restrict_preimage (P.measurable i)).integral_comp' p.f

theorem pull_cost : cost (pull hτ p) (pull hτ q) = cost p q :=
  hτ.integral_comp' (fun x => -Real.log (q.f x) * p.f x)

theorem pull_cellCost :
    cellCost (pullCells hτ P) (pull hτ p) (pull hτ q) = cellCost P p q := by
  rw [cost_identity, pull_histogram, pull_histogram, cost_identity]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ * Real.log (ν.real (τ ⁻¹' P.cell i)) = _
  rw [hτ.measureReal_preimage (P.measurable i).nullMeasurableSet]

def pullModel (M : Model μ A S) : Model ν A S :=
  ⟨M.initial, M.transition, (fun z => pull hτ (M.likelihood z)), pull hτ M.preference, M.prior⟩

theorem pull_score : score (pullModel hτ M) a = score M a := by
  change cost (pull hτ (mixture (states M a) M.likelihood)) (pull hτ M.preference) -
    (∑ z, states M a z * divergence (pull hτ (M.likelihood z))
      (pull hτ (mixture (states M a) M.likelihood))) = _
  simp_rw [divergence, pull_cost]
  rfl

end Coordinates

end
end FEP.ObservationLimit
