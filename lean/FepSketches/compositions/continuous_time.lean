module
public import FepSketches.families.continuous_time_thermodynamics
public import FepSketches.families.core_bayesian_mechanics
public import FepSketches.families.core_free_energy
public import FepSketches.continuous_time_markov
public import FepSketches.path_thermodynamics

@[expose] public section

/-!
# Exact two-state continuous-time topic compositions

These bridges pair the exact two-state semigroup with the nearest discrete or
measure-native catalog law.  The conjunctions preserve the different time
domains and carriers instead of asserting an unsupported general equivalence.
-/

namespace FEPComposed

open FEP FEP.ContinuousTimeMarkov
open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal MeasureTheory ProbabilityTheory

/-- Exact continuous-time row normalization is paired with the original
symmetric two-state discrete transition normalization. -/
theorem fep149_continuousKernel_extends_fep020
    (rates : TwoStateRates) (time switching : ℝ)
    (source discreteSource : Bool) :
    (∑ target, rates.transition time source target = 1) ∧
      (∑ target : Bool,
        fep_fep020.FEP020.fep020_transition switching discreteSource target =
          1) := by
  exact
    ⟨fep_fep149.FEP149.fep149_twoStateSemigroup_rowSum rates time source,
      fep_fep020.FEP020.fep020_transition_sum_one
        switching discreteSource⟩

/-- The continuous semigroup and an arbitrary discrete iterate both reduce to
their respective identity maps at zero time. -/
theorem fep150_semigroupZero_extends_fep006
    {State : Type*} (rates : TwoStateRates) (source target : Bool)
    (step : State → State) :
    (rates.transition 0 source target = if source = target then 1 else 0) ∧
      fep_fep006.FEP006.fep006_iterateFlow step 0 = id := by
  exact
    ⟨fep_fep150.FEP150.fep150_twoStateSemigroup_zero rates source target,
      fep_fep006.FEP006.fep006_iterateFlow_zero step⟩

/-- Chapman--Kolmogorov addition and discrete iterate addition expose the
same semigroup law on their explicitly different time domains. -/
theorem fep151_semigroupAdd_extends_fep006
    {State : Type*} (rates : TwoStateRates) (left right : ℝ)
    (source target : Bool) (step : State → State) (m n : ℕ)
    (state : State) :
    (rates.transition (left + right) source target =
      ∑ middle,
        rates.transition left source middle *
          rates.transition right middle target) ∧
      (fep_fep006.FEP006.fep006_iterateFlow step (m + n) state =
        fep_fep006.FEP006.fep006_iterateFlow step m
          (fep_fep006.FEP006.fep006_iterateFlow step n state)) := by
  exact
    ⟨fep_fep151.FEP151.fep151_twoStateSemigroup_add
        rates left right source target,
      fep_fep006.FEP006.fep006_iterateFlow_add step m n state⟩

/-- The continuous generator equation is paired with the original affine
one-step two-state master equation, without conflating derivatives and steps. -/
theorem fep152_masterEquation_extends_fep020
    (rates : TwoStateRates) (time : ℝ) (source target : Bool)
    (switching probability : ℝ) :
    HasDerivAt (fun candidate ↦ rates.transition candidate source target)
        (∑ middle,
          rates.generator source middle * rates.transition time middle target)
        time ∧
      (fep_fep020.FEP020.fep020_evolve switching probability =
        switching + (1 - 2 * switching) * probability) := by
  exact
    ⟨(fep_fep152.FEP152.fep152_twoStateSemigroup_hasDerivAt
        rates time source target).1,
      fep_fep020.FEP020.fep020_evolve_affine switching probability⟩

/-- Exact finite detailed balance is paired with the original native identity
kernel's reversibility witness; their carriers remain separate. -/
theorem fep153_continuousDetailedBalance_extends_fep010
    {Native : Type*} [MeasurableSpace Native]
    (rates : TwoStateRates) (time : ℝ) (source target : Bool)
    (nativeLaw : Measure Native) :
    (rates.stationaryLaw source * rates.transition time source target =
      rates.stationaryLaw target * rates.transition time target source) ∧
      Kernel.IsReversible (Kernel.id : Kernel Native Native) nativeLaw := by
  exact
    ⟨fep_fep153.FEP153.fep153_twoStateSemigroup_detailedBalance
        rates time source target,
      fep_fep010.FEP010.fep010_identity_reversible nativeLaw⟩

/-- Exact exponential relaxation and the original discrete deviation update
are paired as distinct closed-form two-state contraction laws. -/
theorem fep154_continuousRelaxation_extends_fep020
    (rates : TwoStateRates) (initial : FiniteLaw Bool) (time : ℝ)
    (switching probability : ℝ) :
    (rates.trueMass initial time - rates.stationaryTrue =
      rates.rho time * (initial true - rates.stationaryTrue)) ∧
      (fep_fep020.FEP020.fep020_evolve switching probability - 1 / 2 =
        (1 - 2 * switching) * (probability - 1 / 2)) := by
  exact
    ⟨fep_fep154.FEP154.fep154_twoStateRelaxation_exact rates initial time,
      fep_fep020.FEP020.fep020_deviation_step switching probability⟩

/-- Exact continuous Lyapunov differentiation is paired with the original
nonincrease certificate for one stable quadratic-descent step. -/
theorem fep155_lyapunovDecay_extends_fep032
    (rates : TwoStateRates) (initial : FiniteLaw Bool) (time : ℝ)
    {step center state : ℝ} (hStepNonnegative : 0 ≤ step)
    (hStepAtMostTwo : step ≤ 2) :
    HasDerivAt (rates.lyapunov initial)
        (-2 * rates.decayRate * rates.lyapunov initial time) time ∧
      (fep_fep032.FEP032.fep032_quadraticUpdate step center state - center) ^ 2 ≤
        (state - center) ^ 2 := by
  exact
    ⟨fep_fep155.FEP155.fep155_twoStateLyapunov_hasDerivAt
        rates initial time,
      fep_fep032.FEP032.fep032_quadraticEnergy_descent
        hStepNonnegative hStepAtMostTwo⟩

/-- Exact relaxation makes the actual Lyapunov derivative strictly negative away from stationarity. -/
theorem fep154_nonstationary_relaxation_supplies_fep155_strict_decay
    (rates : TwoStateRates) (initial : FiniteLaw Bool)
    (nonstationary : initial true ≠ rates.stationaryTrue) (time : ℝ) :
    HasDerivAt (rates.lyapunov initial)
      (-2 * rates.decayRate * rates.lyapunov initial time) time ∧
      -2 * rates.decayRate * rates.lyapunov initial time < 0 := by
  have relaxation := fep_fep154.FEP154.fep154_twoStateRelaxation_exact rates initial time
  have deviation : rates.trueMass initial time - rates.stationaryTrue ≠ 0 := by
    rw [relaxation]
    exact mul_ne_zero (ne_of_gt (rates.rho_pos time)) (sub_ne_zero.mpr nonstationary)
  have positive : 0 < rates.lyapunov initial time := by
    exact sq_pos_of_ne_zero deviation
  exact ⟨fep_fep155.FEP155.fep155_twoStateLyapunov_hasDerivAt rates initial time,
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) rates.decayRate_pos) positive⟩

/-! ## Entropy production from increasingly fine finite samples -/

open FEP.PathThermodynamics FEP.FiniteInformation Filter Topology

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Sample the same kernel in both directions, with the reverse law initialized
at the actual endpoint. Only positive sampling intervals enter the limits. -/
noncomputable def sampledProduction (g : FiniteRateGenerator S) (p : FiniteLaw S)
    (h : ℝ) : ℝ :=
  let K := g.semigroup.kernel (max h 0) (le_max_right _ _)
  entropyProduction (markovPathProtocol K p K (K.predictive p) 1)

/-- A weighted flux sum over the positive directed rates. Use the finite
formula only under bidirectional support. -/
noncomputable def fluxRate (g : FiniteRateGenerator S) (p π : FiniteLaw S) : ℝ :=
  ∑ i, ∑ j with 0 < g i j, p i * g i j * Real.log (π i * g i j / (π j * g j i))

/-- A missing edge has zero first-order transition probability. -/
theorem transition_div_tendsto_rate (g : FiniteRateGenerator S) {i j : S} (hne : i ≠ j) :
    Tendsto (fun t => g.semigroup.transition t i j / t) (𝓝[>] 0) (𝓝 (g i j)) := by
  have h := (hasDerivAt_iff_tendsto_slope.mp
    (g.transition_hasDerivAt_zero i j)).mono_left (nhdsGT_le_nhdsNE 0)
  apply h.congr'
  filter_upwards with t
  rw [slope_def_field, g.semigroup.transition_zero, ite_eq_right hne, sub_zero, sub_zero]

/-- If there is no direct jump, degrees zero and one vanish. Compare the
remaining series with the shifted exponential at time one. -/
private theorem missing_edge_bound (g : FiniteRateGenerator S) {i j : S}
    (hne : i ≠ j) (hz : g i j = 0) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    g.semigroup.transition t i j ≤ t^2 * NormedSpace.exp g.uniformShift i j := by
  have hB : g.uniformShift i j = 0 := by
    rw [FiniteRateGenerator.uniformShift, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_ne hne, smul_zero, add_zero]
    exact hz
  have hBound : NormedSpace.exp (t • g.uniformShift) i j ≤
      t^2 * NormedSpace.exp g.uniformShift i j := by
    refine hasSum_le ?_ (exp_hasSum_entry (t • g.uniformShift) i j)
      ((exp_hasSum_entry g.uniformShift i j).mul_left (t^2))
    intro n
    simp only [smul_pow, Matrix.smul_apply, smul_eq_mul]
    by_cases hn : 2 ≤ n
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht.le ht1 hn)
        (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (matrixNonneg_pow g.uniformShift_nonneg n i j))
    · interval_cases n <;> simp [Matrix.one_apply_ne hne, hB]
  change NormedSpace.exp (t • g.matrix) i j ≤ _
  rw [g.exp_eq_exp_uniformShift_mul, Matrix.mul_smul, mul_one, Matrix.smul_apply, smul_eq_mul]
  exact (mul_le_of_le_one_left (matrixNonneg_exp_smul g.uniformShift_nonneg ht.le i j)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg g.uniformRate_pos.le ht.le)))).trans hBound

/-- Any positive walk supplies a polynomial lower bound. Multiplication by
the time step therefore controls the logarithm even for indirect jumps. -/
private theorem time_mul_log_transition (g : FiniteRateGenerator S) (i j : S)
    (hPath : g.Reachable i j) :
    Tendsto (fun t => t * Real.log (g.semigroup.transition t i j)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨d, hd⟩ := g.exists_pos_power_of_reachable hPath
  let c := (g.uniformShift ^ d) i j / (d.factorial : ℝ)
  have hc : 0 < c := by dsimp [c]; positivity
  have hT : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hLog : Tendsto (fun t : ℝ => t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuous_negMulLog.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [Real.negMulLog_zero] at h
    simpa only [Real.negMulLog_eq_neg, neg_neg, neg_zero] using h.neg
  have hLow : Tendsto (fun t => t * (-(g.uniformRate * t)) +
      d * (t * Real.log t) + t * Real.log c) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((hT.mul (hT.const_mul g.uniformRate).neg).add
      (hLog.const_mul (d : ℝ))).add (hT.mul_const (Real.log c))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    have hBound : Real.exp (-(g.uniformRate * t)) * t ^ d * c ≤
        g.semigroup.transition t i j := by
      rw [show c = _ / _ from rfl, ← mul_div_assoc]
      exact g.transition_walk_lower_bound ht'.le i j d
    have hLogBound := Real.log_le_log (by positivity) hBound
    rw [Real.log_mul (by positivity) hc.ne', Real.log_mul (Real.exp_pos _).ne'
      (pow_pos ht' d).ne', Real.log_exp, Real.log_pow] at hLogBound
    convert mul_le_mul_of_nonneg_left hLogBound ht'.le using 1
    ring
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    exact mul_nonpos_of_nonneg_of_nonpos ht'.le (Real.log_nonpos
      (g.semigroup.transition_nonneg ht'.le i j)
      (((g.semigroup.kernel t ht'.le).row i).mass_le_one j))

private theorem sampled_edge_tendsto (g : FiniteRateGenerator S)
    (hConn : ∀ i j, g.Reachable i j) (hBi : ∀ i j, 0 < g i j ↔ 0 < g j i)
    (π : FiniteLaw S) (hπ : ∀ i, 0 < π i) (i j : S) :
    Tendsto (fun t => (g.semigroup.transition t i j / t) *
      Real.log (π i * g.semigroup.transition t i j / (π j * g.semigroup.transition t j i)))
      (𝓝[>] 0) (𝓝 (if 0 < g i j then g i j * Real.log (π i * g i j / (π j * g j i)) else 0)) := by
  by_cases hEq : i = j
  · subst j
    rw [ite_eq_right (not_lt_of_ge (g.rate_diag_nonpos i))]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    have hPos := (g.transition_pos_iff_reachable ht' i i).mpr (hConn i i)
    rw [div_self (mul_pos (hπ i) hPos).ne', Real.log_one, mul_zero]
  by_cases h : 0 < g i j
  · rw [ite_eq_left h]
    have hr := (hBi i j).mp h
    have hx := transition_div_tendsto_rate g hEq
    have hy := transition_div_tendsto_rate g (Ne.symm hEq)
    have hRatio := ((hx.const_mul (π i)).div (hy.const_mul (π j)) (mul_pos (hπ j) hr).ne').log
      (div_pos (mul_pos (hπ i) h) (mul_pos (hπ j) hr)).ne'
    apply (hx.mul hRatio).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    rw [Pi.div_apply, ← mul_div_assoc, ← mul_div_assoc, div_div_div_cancel_right₀ ht'.ne']
  rw [ite_eq_right h]
  have hz := le_antisymm (le_of_not_gt h) (g.offDiagonal_nonneg i j hEq)
  have hT : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hR : Tendsto (fun t => t *
      Real.log (π i * g.semigroup.transition t i j / (π j * g.semigroup.transition t j i)))
      (𝓝[>] 0) (𝓝 0) := by
    have hDiff := ((hT.mul_const (Real.log (π i))).add
      (time_mul_log_transition g i j (hConn i j))).sub
      ((hT.mul_const (Real.log (π j))).add (time_mul_log_transition g j i (hConn j i)))
    simp only [zero_mul, zero_add, sub_zero] at hDiff
    apply hDiff.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    have hF := (g.transition_pos_iff_reachable ht' i j).mpr (hConn i j)
    have hR := (g.transition_pos_iff_reachable ht' j i).mpr (hConn j i)
    rw [Real.log_div (mul_pos (hπ i) hF).ne' (mul_pos (hπ j) hR).ne',
      Real.log_mul (hπ i).ne' hF.ne', Real.log_mul (hπ j).ne' hR.ne']
    ring
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hM := hR.norm.const_mul (NormedSpace.exp g.uniformShift i j)
  rw [norm_zero, mul_zero] at hM
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hM
  have hSmall : Set.Iio (1 : ℝ) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin, hSmall] with t ht ht1
  have ht' : 0 < t := ht
  have hBound := missing_edge_bound g hEq hz ht' (le_of_lt ht1)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg ht'.le,
    Real.norm_of_nonneg (div_nonneg (g.semigroup.transition_nonneg ht'.le _ _) ht'.le),
    ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [div_le_iff₀ ht']
  convert hBound using 1
  ring

/-- The extra KL cost of retaining the forward kernel instead of using the
stationary adjoint. -/
private noncomputable def sampledExcess (g : FiniteRateGenerator S) (p π : FiniteLaw S)
    (t : ℝ) : ℝ :=
  ∑ i, ∑ j, p i * (g.semigroup.transition t i j / t) *
    Real.log (π i * g.semigroup.transition t i j / (π j * g.semigroup.transition t j i))

private theorem excess_tendsto_fluxRate (g : FiniteRateGenerator S)
    (hConn : ∀ i j, g.Reachable i j) (hBi : ∀ i j, 0 < g i j ↔ 0 < g j i)
    (p π : FiniteLaw S) (hπ : ∀ i, 0 < π i) :
    Tendsto (sampledExcess g p π) (𝓝[>] 0) (𝓝 (fluxRate g p π)) := by
  unfold sampledExcess fluxRate
  apply tendsto_finsetSum
  intro i _
  rw [Finset.sum_filter]
  apply tendsto_finsetSum
  intro j _
  simpa only [mul_ite, mul_zero, mul_assoc] using
    (sampled_edge_tendsto g hConn hBi π hπ i j).const_mul (p i)

omit [DecidableEq S] in
private theorem adjoint_cost_log (K : FiniteKernel S S) (π : FiniteLaw S)
    (hπ : ∀ i, 0 < π i) (hK : ∀ i j, 0 < K i j)
    (hInv : FEP.FiniteMarkovDynamics.IsInvariant π K) (i : S) :
    finiteKL (K.row i) ((reversedKernel π K hπ hInv).row i) =
      ∑ j, K i j * Real.log (π i * K i j / (π j * K j i)) := by
  let adj := reversedKernel π K hπ hInv
  have hAdj (j : S) : 0 < adj i j :=
    div_pos (mul_pos (hπ j) (hK j i)) (hπ i)
  rw [finiteKL_eq_crossEntropy_sub_entropy _ (adj.row i) hAdj,
    crossEntropy, entropy, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hRatio : π i * K i j / (π j * K j i) = K i j / adj i j := by
    change _ = K i j / (π j * K j i / π i)
    field_simp [(hπ i).ne', (hπ j).ne', (hK j i).ne']
  rw [hRatio, Real.log_div (hK i j).ne' (hAdj j).ne', Real.negMulLog_eq_neg]
  simp only [FiniteKernel.row]
  ring

private theorem sampledProduction_split [Nonempty S] (g : FiniteRateGenerator S)
    (hConn : ∀ i j, g.Reachable i j) (p π : FiniteLaw S)
    (hp : ∀ i, 0 < p i) (hπ : ∀ i, 0 < π i) (hInv : g.IsStationary π)
    {t : ℝ} (ht : 0 < t) :
    sampledProduction g p t / t =
      -(slope (g.entropyProfile p π) 0 t) + sampledExcess g p π t := by
  let K := g.semigroup.kernel t ht.le
  have hK : ∀ i j, 0 < K i j := fun i j =>
    (g.transition_pos_iff_reachable ht i j).mpr (hConn i j)
  have hI := (g.isStationary_iff_semigroup π).mp hInv t ht.le
  have hSplit := entropyProduction_markov_adjoint_split K p π hp hπ hK hI 1
  rw [entropyProduction_markov_adjoint_KL_drop K p π hp hπ hK hI 1] at hSplit
  simp only [Fin.sum_univ_one, Fin.val_zero, FEP.FiniteMarkovDynamics.kernelPower_zero,
    FiniteKernel.predictive_identity] at hSplit
  rw [show FEP.FiniteMarkovDynamics.kernelPower K 1 = K from FiniteKernel.comp_identity_right _]
    at hSplit
  simp only [sampledProduction, max_eq_left ht.le]
  rw [hSplit, add_div, slope_def_field, sub_zero, g.entropyProfile_eq p π ht.le,
    g.entropyProfile_zero, ← neg_div, neg_sub]
  congr 1
  unfold conditionalKL sampledExcess
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [adjoint_cost_log K π hπ hK hI, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  change p i * (K i j * Real.log (π i * K i j / (π j * K j i))) / t =
    p i * (K i j / t) * Real.log (π i * K i j / (π j * K j i))
  ring

/-- For bidirectional support, the total flux rate splits into the initial
relative-entropy loss and the rate of the stationary-adjoint cost. -/
theorem fluxRate_eq_loss_add_excess (g : FiniteRateGenerator S)
    (hBi : ∀ i j, 0 < g i j ↔ 0 < g j i) (p π : FiniteLaw S)
    (hp : ∀ i, 0 < p i) (hπ : ∀ i, 0 < π i) (hInv : g.IsStationary π) :
    fluxRate g p p = -derivWithin (g.entropyProfile p π) (Set.Ici 0) 0 + fluxRate g p π := by
  rw [(g.entropyProfile_hasDerivWithinAt_zero p π hp hπ hInv).derivWithin
    (uniqueDiffWithinAt_Ici 0), g.neg_klDissipation_eq_sum p π hp hπ hInv]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold fluxRate
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hZero : ∑ j, p i * g i j * Real.log (p i / π i) = 0 := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, g.row_sum_zero, mul_zero, zero_mul]
  have hShift (x : ℝ) : x = -(∑ j, p i * g i j * Real.log (p i / π i)) + x := by
    rw [hZero, neg_zero, zero_add]
  refine (hShift _).trans ?_
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : 0 < g i j
  · have hr := (hBi i j).mp h
    rw [ite_eq_left h, ite_eq_left h,
      Real.log_div (mul_pos (hp i) h).ne' (mul_pos (hp j) hr).ne',
      Real.log_div (mul_pos (hπ i) h).ne' (mul_pos (hπ j) hr).ne',
      Real.log_div (hp i).ne' (hπ i).ne', Real.log_div (hp j).ne' (hπ j).ne',
      Real.log_mul (hp i).ne' h.ne', Real.log_mul (hp j).ne' hr.ne',
      Real.log_mul (hπ i).ne' h.ne', Real.log_mul (hπ j).ne' hr.ne']
    ring
  · rw [ite_eq_right h, ite_eq_right h]
    by_cases he : i = j
    · subst j; ring
    · rw [le_antisymm (le_of_not_gt h) (g.offDiagonal_nonneg i j he)]
      ring

/-- The one-step path KL divided by elapsed time converges to the oriented
flux sum. Missing edges are allowed in both directions simultaneously. -/
theorem sampledProduction_tendsto_fluxRate [Nonempty S] (g : FiniteRateGenerator S)
    (hConn : ∀ i j, g.Reachable i j) (hBi : ∀ i j, 0 < g i j ↔ 0 < g j i)
    (p π : FiniteLaw S) (hp : ∀ i, 0 < p i) (hπ : ∀ i, 0 < π i) (hInv : g.IsStationary π) :
    Tendsto (fun t => sampledProduction g p t / t) (𝓝[>] 0) (𝓝 (fluxRate g p p)) := by
  have hd := g.entropyProfile_hasDerivWithinAt_zero p π hp hπ hInv
  have hSlope := (hasDerivWithinAt_iff_tendsto_slope' (s := Set.Ioi 0)
    (by simp)).mp (hd.mono Set.Ioi_subset_Ici_self)
  rw [fluxRate_eq_loss_add_excess g hBi p π hp hπ hInv,
    hd.derivWithin (uniqueDiffWithinAt_Ici 0)]
  apply (hSlope.neg.add (excess_tendsto_fluxRate g hConn hBi p π hπ)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (sampledProduction_split g hConn p π hp hπ hInv ht).symm

private theorem singular_atom_diverges {x y : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hx : Tendsto (fun t => x t / t) (𝓝[>] 0) (𝓝 a))
    (hy : Tendsto (fun t => y t / t) (𝓝[>] 0) (𝓝 0))
    (hyPos : ∀ t, 0 < t → 0 < y t) :
    Tendsto (fun t => (y t * InformationTheory.klFun (x t / y t)) / t) (𝓝[>] 0) atTop := by
  have hyR : Tendsto (fun t => y t / t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hy, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_pos (hyPos t ht) ht
  have hRatio : Tendsto (fun t => x t / y t) (𝓝[>] 0) atTop := by
    apply (hx.pos_mul_atTop ha hyR.inv_tendsto_nhdsGT_zero).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    rw [Pi.inv_apply, ← div_eq_mul_inv, div_div_div_cancel_right₀ ht'.ne']
  have hLog := Real.tendsto_log_atTop.comp hRatio
  apply ((hx.pos_mul_atTop ha hLog).atTop_add (hy.sub hx)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [InformationTheory.klFun_apply, Function.comp_apply]
  have hY := hyPos t ht
  have ht' : 0 < t := ht
  field_simp
  ring

omit [DecidableEq S] in
private theorem single_path_cost_le (K : FiniteKernel S S) (p : FiniteLaw S) (i j : S) :
    let x := p i * K i j
    let y := K.predictive p j * K j i
    y * InformationTheory.klFun (x / y) ≤
      entropyProduction (markovPathProtocol K p K (K.predictive p) 1) := by
  let A := markovPathLaw K p 1
  let B := markovReversePathLaw K (K.predictive p) 1
  have hAtom : B ![i,j] * InformationTheory.klFun (A ![i,j] / B ![i,j]) ≤ finiteKL A B :=
    Finset.single_le_sum
      (fun path _ => mul_nonneg (B.nonneg path)
        (InformationTheory.klFun_nonneg (div_nonneg (A.nonneg path) (B.nonneg path))))
      (Finset.mem_univ _)
  rw [show A ![i,j] = p i * K i j from markovPathMass_one K p ![i,j],
    show B ![i,j] = K.predictive p j * K j i from markovReverseMass_one K _ ![i,j]] at hAtom
  exact hAtom

/-- A single unpaired positive rate forces infinite limiting production,
even though all sampled positive-time transition probabilities are positive. -/
theorem sampledProduction_tendsto_atTop (g : FiniteRateGenerator S)
    (hConn : ∀ i j, g.Reachable i j) (p : FiniteLaw S) (hp : ∀ i, 0 < p i)
    {i j : S} (hRate : 0 < g i j) (hMissing : g j i = 0) :
    Tendsto (fun t => sampledProduction g p t / t) (𝓝[>] 0) atTop := by
  have hne : i ≠ j := by
    rintro rfl
    exact (not_lt_of_ge (g.rate_diag_nonpos _)) hRate
  let x := fun t => p i * g.semigroup.transition t i j
  let y := fun t => g.evolvedMass p t j * g.semigroup.transition t j i
  have hx : Tendsto (fun t => x t / t) (𝓝[>] 0) (𝓝 (p i * g i j)) := by
    simpa only [x, mul_div_assoc] using (transition_div_tendsto_rate g hne).const_mul (p i)
  have hy : Tendsto (fun t => y t / t) (𝓝[>] 0) (𝓝 0) := by
    have hMass := (g.evolvedMass_hasDerivAt p 0 j).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa only [y, mul_div_assoc, hMissing, mul_zero] using
      hMass.mul (transition_div_tendsto_rate g hne.symm)
  have hPos (t : ℝ) (ht : 0 < t) : 0 < y t := by
    unfold y
    rw [g.evolvedMass_eq p ht.le]
    exact mul_pos (g.predictive_pos_of_reachable hConn p ht j)
      ((g.transition_pos_iff_reachable ht j i).mpr (hConn j i))
  refine tendsto_atTop_mono' _ ?_ (singular_atom_diverges (mul_pos (hp i) hRate) hx hy hPos)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  simp only [x, y, g.evolvedMass_eq p ht'.le, sampledProduction, max_eq_left ht'.le]
  exact div_le_div_of_nonneg_right (single_path_cost_le (g.semigroup.kernel t ht'.le) p i j) ht'.le

/-- Stationary same-kernel path comparison across n equal subintervals. -/
noncomputable def stationaryGridProduction (g : FiniteRateGenerator S) (π : FiniteLaw S)
    (T : ℝ) (n : ℕ) : ℝ :=
  let K := g.semigroup.kernel (max (T / n) 0) (le_max_right _ _)
  entropyProduction (markovPathProtocol K π K π n)

private theorem sampled_grid_time {T : ℝ} (hT : 0 < T) :
    Tendsto (fun n : ℕ => T / (n : ℝ)) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_natCast_atTop_atTop.const_div_atTop T, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact div_pos hT (Nat.cast_pos.mpr hn)

private theorem stationaryGrid_eq (g : FiniteRateGenerator S) (hConn : ∀ i j, g.Reachable i j)
    (π : FiniteLaw S) (hπ : ∀ i, 0 < π i) (hInv : g.IsStationary π) {T : ℝ} (hT : 0 < T)
    {n : ℕ} (hn : 0 < n) :
    stationaryGridProduction g π T n =
      T * (sampledProduction g π (T / n) / (T / n)) := by
  have ht : 0 < T / (n : ℝ) := div_pos hT (Nat.cast_pos.mpr hn)
  let K := g.semigroup.kernel (T / n) ht.le
  have hK : ∀ i j, 0 < K i j := fun i j =>
    (g.transition_pos_iff_reachable ht i j).mpr (hConn i j)
  have hI : K.predictive π = π := (g.isStationary_iff_semigroup π).mp hInv _ ht.le
  simp only [stationaryGridProduction, sampledProduction, max_eq_left ht.le]
  rw [entropyProduction_markov_stationary_horizon K π hπ hK hI, hI]
  field_simp
  rfl

/-- The total on a fixed stationary time interval tends to duration times
the flux rate, as the finite sampling mesh tends to zero. -/
theorem stationaryGridProduction_tendsto [Nonempty S] (g : FiniteRateGenerator S)
    (hConn : ∀ i j, g.Reachable i j) (hBi : ∀ i j, 0 < g i j ↔ 0 < g j i)
    (π : FiniteLaw S) (hπ : ∀ i, 0 < π i) (hInv : g.IsStationary π) {T : ℝ} (hT : 0 < T) :
    Tendsto (stationaryGridProduction g π T) atTop (𝓝 (T * fluxRate g π π)) := by
  apply (((sampledProduction_tendsto_fluxRate g hConn hBi π π hπ hπ hInv).comp
    (sampled_grid_time hT)).const_mul T).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (stationaryGrid_eq g hConn π hπ hInv hT hn).symm

/-- A one-way jump forces divergence on every positive stationary interval. -/
theorem stationaryGridProduction_tendsto_atTop (g : FiniteRateGenerator S)
    (hConn : ∀ i j, g.Reachable i j) (π : FiniteLaw S)
    (hπ : ∀ i, 0 < π i) (hInv : g.IsStationary π) {T : ℝ} (hT : 0 < T)
    {i j : S} (hRate : 0 < g i j) (hMissing : g j i = 0) :
    Tendsto (stationaryGridProduction g π T) atTop atTop := by
  apply (((sampledProduction_tendsto_atTop g hConn π hπ hRate hMissing).comp
    (sampled_grid_time hT)).const_mul_atTop hT).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (stationaryGrid_eq g hConn π hπ hInv hT hn).symm

end FEPComposed
