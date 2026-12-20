import ObservationLimit
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The shrinking partitions are realized on a non-atomic measured space. -/

open MeasureTheory Filter FEP FEP.ObservationLimit
open scoped Topology ENNReal NNReal

namespace ObservationLimitChecks
noncomputable section

abbrev Domain := Set.Ico (0 : ℝ) 1
def reference : Measure Domain := Measure.comap Subtype.val volume

variable (n : ℕ)

def bin (i : Fin (n + 1)) : Set Domain :=
  Subtype.val ⁻¹' Set.Ico (i.val / (n + 1 : ℝ)) ((i.val + 1 : ℝ) / (n + 1 : ℝ))

private theorem bin_iff (i : Fin (n + 1)) (x : Domain) :
    x ∈ bin n i ↔ ⌊x.val * (n + 1 : ℝ)⌋₊ = i.val := by
  have hp : (0 : ℝ) < n + 1 := by positivity
  rw [Nat.floor_eq_iff (mul_nonneg x.property.1 hp.le)]
  exact and_congr (div_le_iff₀ hp) (lt_div_iff₀ hp)

private theorem bin_volume (i : Fin (n + 1)) :
    reference.real (bin n i) = 1 / (n + 1 : ℝ) := by
  have sub : Set.Ico ((i.val : ℝ) / (n + 1)) ((i.val + 1 : ℝ) / (n + 1)) ⊆
      Set.range (Subtype.val : Domain → ℝ) := by
    intro x hx
    have h : (i.val : ℝ) + 1 ≤ n + 1 := by exact_mod_cast i.isLt
    have he : ((i.val : ℝ) + 1) / (n + 1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity), one_mul]
      exact h
    exact ⟨⟨x, le_trans (by positivity) hx.1, hx.2.trans_le he⟩, rfl⟩
  rw [Measure.real, reference, bin, (MeasurableEmbedding.subtypeVal measurableSet_Ico).comap_apply,
    Set.image_preimage_eq_of_subset sub, Real.volume_Ico, ← sub_div]
  simp
  positivity

def grid : Cells reference (Fin (n + 1)) where
  cell := bin n
  measurable _ := measurable_subtypeVal measurableSet_Ico
  disjoint := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hi hj =>
      hij (Fin.ext (((bin_iff n i x).mp hi).symm.trans ((bin_iff n j x).mp hj)))
  cover := by
    refine Set.eq_univ_of_forall fun x => ?_
    have hp : (0 : ℝ) < n + 1 := by positivity
    have h : ⌊x.val * (n + 1 : ℝ)⌋₊ < n + 1 := by
      rw [Nat.floor_lt (mul_nonneg x.property.1 hp.le), Nat.cast_add_one]
      simpa using mul_lt_mul_of_pos_right x.property.2 hp
    exact Set.mem_iUnion.mpr ⟨⟨_, h⟩, (bin_iff n _ x).mpr rfl⟩
  volume_pos i := by rw [bin_volume]; positivity

theorem grid_mesh : Mesh (grid n) (1 / (n + 1 : ℝ)) := by
  intro i x hx y hy
  have hx' := (Nat.floor_eq_iff (mul_nonneg x.property.1 (by positivity))).mp
    ((bin_iff n i x).mp hx)
  have hy' := (Nat.floor_eq_iff (mul_nonneg y.property.1 (by positivity))).mp
    ((bin_iff n i y).mp hy)
  rw [Subtype.dist_eq, Real.dist_eq, le_div_iff₀ (by positivity), ← abs_of_pos
    (show (0 : ℝ) < n + 1 by positivity), ← abs_mul]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Every bin in the doubled grid has a parent in the original grid. -/
theorem grid_refines (i : Fin (2 * n + 1 + 1)) :
    ∃ j : Fin (n + 1), (grid (2 * n + 1)).cell i ⊆ (grid n).cell j := by
  let j : Fin (n + 1) := ⟨i.val / 2, by omega⟩
  refine ⟨j, fun x hx => ?_⟩
  have hx' := (Nat.floor_eq_iff (mul_nonneg x.property.1 (by positivity))).mp
    ((bin_iff _ i x).mp hx)
  have h₁ : 2 * (j.val : ℝ) ≤ i.val := by
    exact_mod_cast (show 2 * j.val ≤ i.val by dsimp [j]; omega)
  have h₂ : (i.val : ℝ) + 1 ≤ 2 * (j.val + 1 : ℝ) := by
    exact_mod_cast (show i.val + 1 ≤ 2 * (j.val + 1) by dsimp [j]; omega)
  apply (bin_iff n j x).mpr
  apply (Nat.floor_eq_iff (mul_nonneg x.property.1 (by positivity))).mpr
  push_cast at hx'
  constructor <;> linarith

def resolution : ℕ → ℕ
  | 0 => 0
  | m + 1 => 2 * resolution m + 1

theorem resolution_tendsto : Tendsto resolution atTop atTop := by
  refine tendsto_atTop_mono (f := fun m : ℕ => m) ?_ tendsto_id
  intro m
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih => rw [resolution]; omega

private theorem reference_total : reference.real Set.univ = 1 := by
  have he : bin 0 0 = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    change x.val ∈ Set.Ico _ _
    simp
  simpa [he] using bin_volume 0 0

/-- This density on a non-atomic space witnesses the hypotheses. -/
def flat : Density reference where
  f _ := 1
  pos _ := zero_lt_one
  int := by
    have hf : reference Set.univ ≠ ∞ :=
      (ENNReal.toReal_pos_iff.mp (show 0 < reference.real Set.univ by rw [reference_total]; simp)).2.ne
    exact integrableOn_univ.mp (integrableOn_const hf)
  norm := by rw [integral_const, reference_total, one_smul]

def flatModel : Model reference Unit Unit where
  initial := FiniteLaw.pointMass ()
  transition _ := FiniteKernel.identity
  likelihood _ := flat
  preference := flat
  prior := FiniteLaw.pointMass ()

variable {A S : Type*} [Fintype A] [Fintype S] (M : Model reference A S)
  {L B : ℝ≥0} (a : A)
  (hq : LipschitzWith L (fun x => Real.log (M.preference.f x)))
  (hk : ∀ z, LipschitzWith B (fun x => Real.log ((M.likelihood z).f x)))

include hq hk in
theorem interval_limit :
    Tendsto (fun n => adjustedScore (grid n) M a) atTop (𝓝 (score M a)) :=
  score_tendsto M a hq hk grid grid_mesh tendsto_one_div_add_atTop_nhds_zero_nat

include hq hk in
/-- Raw mass scores diverge even on the equal-width grid. The extra common
term is invisible to the normalized policy posterior. -/
theorem raw_diverges :
    Tendsto (fun n => ActiveInference.expectedFreeEnergy (finiteModel (grid n) M) a)
      atTop atTop := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n + 1 : ℝ)) atTop atTop := by
    apply Real.tendsto_log_atTop.comp (f := fun n : ℕ => (n + 1 : ℝ))
    simpa using (tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_natCast_atTop_atTop (R := ℝ))
  refine tendsto_atTop.2 fun t => ?_
  have hc := (interval_limit M a hq hk).eventually
    (lt_mem_nhds (show score M a - 1 < score M a by linarith))
  filter_upwards [hc, hlog.eventually (eventually_ge_atTop (t - score M a + 1))]
    with n hn ht
  change score M a - 1 < adjustedScore (grid n) M a at hn
  change t - score M a + 1 ≤ Real.log (n + 1 : ℝ) at ht
  rw [adjustedScore, equal_volumes _ (bin_volume n), one_div, Real.log_inv] at hn
  linarith

include hq hk in
theorem nested_limit :
    Tendsto (fun m => adjustedScore (grid (resolution m)) M a) atTop (𝓝 (score M a)) :=
  (interval_limit M a hq hk).comp resolution_tendsto

theorem flat_diverges :
    Tendsto (fun n => ActiveInference.expectedFreeEnergy (finiteModel (grid n) flatModel) ())
      atTop atTop :=
  raw_diverges flatModel () (LipschitzWith.const (Real.log 1)) (fun _ => LipschitzWith.const (Real.log 1))

theorem flat_corrected :
    adjustedScore (grid n) flatModel () = score flatModel () := by
  have ho : Osc (grid n) flat 0 := by
    intro i x _ y _
    simp [flat]
  have he := score_error (grid n) flatModel ho (fun _ => ho) ()
  simpa [sub_eq_zero] using he

end
end ObservationLimitChecks

#print axioms FEP.ObservationLimit.sum_cells
#print axioms FEP.ObservationLimit.histogram_pos
#print axioms FEP.ObservationLimit.average_pos
#print axioms FEP.ObservationLimit.cost_identity
#print axioms FEP.ObservationLimit.log_average_error
#print axioms FEP.ObservationLimit.cost_integrable
#print axioms FEP.ObservationLimit.cost_error
#print axioms FEP.ObservationLimit.cell_kl
#print axioms FEP.ObservationLimit.divergence_integral
#print axioms FEP.ObservationLimit.kl_error
#print axioms FEP.ObservationLimit.mixture_osc
#print axioms FEP.ObservationLimit.predictive_histogram
#print axioms FEP.ObservationLimit.information_error
#print axioms FEP.ObservationLimit.adjustedScore_eq
#print axioms FEP.ObservationLimit.score_error
#print axioms FEP.ObservationLimit.posterior_odds
#print axioms FEP.ObservationLimit.odds_error
#print axioms FEP.ObservationLimit.averageNormalizer_eq
#print axioms FEP.ObservationLimit.densityModel_fullSupport
#print axioms FEP.ObservationLimit.densityModel_score
#print axioms FEP.ObservationLimit.densityModel_posterior
#print axioms FEP.ObservationLimit.raw_contrast_iff
#print axioms FEP.ObservationLimit.equal_volumes
#print axioms FEP.ObservationLimit.osc_of_mesh
#print axioms FEP.ObservationLimit.mesh_error
#print axioms FEP.ObservationLimit.score_tendsto
#print axioms FEP.ObservationLimit.logOdds_tendsto
#print axioms FEP.ObservationLimit.posterior_tendsto
#print axioms FEP.ObservationLimit.policyPosterior_tendsto
#print axioms FEP.ObservationLimit.dyadic_volume
#print axioms FEP.ObservationLimit.raw_logOdds_bias
#print axioms FEP.ObservationLimit.pull_histogram
#print axioms FEP.ObservationLimit.pull_cost
#print axioms FEP.ObservationLimit.pull_cellCost
#print axioms FEP.ObservationLimit.pull_score
#print axioms ObservationLimitChecks.grid_mesh
#print axioms ObservationLimitChecks.grid_refines
#print axioms ObservationLimitChecks.resolution_tendsto
#print axioms ObservationLimitChecks.interval_limit
#print axioms ObservationLimitChecks.raw_diverges
#print axioms ObservationLimitChecks.nested_limit
#print axioms ObservationLimitChecks.flat_diverges
#print axioms ObservationLimitChecks.flat_corrected
