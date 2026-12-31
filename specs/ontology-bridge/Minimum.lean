module
public import FepSketches.state_resolution
public import FepSketches.generalized_inference

@[expose] public section

/-!
# Comparing independent minima at two state resolutions

The certificate encloses a minimum value, even when no rational minimizer
exists. The endpoints are positive rationals in the generated experiments.
The optimizing state law can be different at each resolution.
The second part separates the lost observed KL from the future value of
keeping the states distinct and characterizes equality on sparse supports.
-/

open FEP FEP.FiniteInformation FEP.StateResolution FEP.VariationalDuality
open FEP.GeneralizedInference

noncomputable section
namespace OntologyReplay

variable {S Y : Type*} [Fintype S] [Fintype Y]

/-- Infimum on the prediction's support, with the observed score fixed. -/
def minimumCost (past : ℝ) (r : FiniteLaw S) (A : FiniteKernel S Y) (c : FiniteLaw Y) : ℝ :=
  sInf {z | ∃ b : FiniteLaw S, (∀ i, b i ≠ 0 → 0 < r i) ∧ generalized past b r A c = z}

/-- The interval is in units of D times the cost, on a natural log scale. -/
structure LogBand (D : ℕ) (x lo hi : ℝ) : Prop where
  scale : 0 < (D : ℝ)
  left : 0 < lo
  right : 0 < hi
  lower : Real.log lo ≤ (D : ℝ) * x
  upper : (D : ℝ) * x ≤ Real.log hi

variable {D : ℕ} {x y l u l' u' : ℝ}

theorem LogBand.sub (hx : LogBand D x l u) (hy : LogBand D y l' u') :
    LogBand D (x - y) (l / u') (u / l') := by
  refine ⟨hx.scale, div_pos hx.left hy.right, div_pos hx.right hy.left, ?_, ?_⟩
  · rw [Real.log_div hx.left.ne' hy.right.ne', mul_sub]
    exact sub_le_sub hx.lower hy.upper
  · rw [Real.log_div hx.right.ne' hy.left.ne', mul_sub]
    exact sub_le_sub hx.upper hy.lower

theorem LogBand.positive (h : LogBand D x l u) (hl : 1 < l) : 0 < x :=
  pos_of_mul_pos_right ((Real.log_pos hl).trans_le h.lower) h.scale.le

theorem LogBand.negative (h : LogBand D x l u) (hu : u < 1) : x < 0 :=
  neg_of_mul_neg_right (h.upper.trans_lt (Real.log_neg h.right hu)) h.scale.le

theorem LogBand.zero (h : LogBand D x l u) (hl : l = 1) (hu : u = 1) : x = 0 := by
  have eq := le_antisymm (hu ▸ h.upper : (D : ℝ) * x ≤ Real.log 1)
    (hl ▸ h.lower : Real.log 1 ≤ (D : ℝ) * x)
  rw [Real.log_one] at eq
  exact (mul_eq_zero.mp eq).resolve_left h.scale.ne'

private theorem mean_bounds (b : FiniteLaw S) (f : S → ℝ) (d p a z : ℝ)
    (h : ∀ i, b i ≠ 0 → a ≤ d * (p + f i) ∧ d * (p + f i) ≤ z) :
    a ≤ d * (p + expectation b f) ∧ d * (p + expectation b f) ≤ z := by
  let g := fun i => d * (p + f i)
  have weighted (i : S) : b i * a ≤ b i * g i ∧ b i * g i ≤ b i * z := by
    by_cases hi : b i = 0
    · simp [hi]
    exact ⟨mul_le_mul_of_nonneg_left (h i hi).1 (b.nonneg i),
      mul_le_mul_of_nonneg_left (h i hi).2 (b.nonneg i)⟩
  have lower := Finset.sum_le_sum (s := Finset.univ) fun i _ => (weighted i).1
  have upper := Finset.sum_le_sum (s := Finset.univ) fun i _ => (weighted i).2
  have avg : ∑ i, b i * g i = d * (p + expectation b f) := by
    simp only [g, mul_left_comm (b _) d, ← Finset.mul_sum, expectation,
      mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, b.sum_one, one_mul]
  rw [avg, ← Finset.sum_mul, b.sum_one, one_mul] at lower upper
  exact ⟨lower, upper⟩

private theorem attained (past : ℝ) (r : FiniteLaw S) (A : FiniteKernel S Y)
    (c : FiniteLaw Y) (hc : ∀ y, A.predictive r y ≠ 0 → 0 < c y) :
    ∃ a : FiniteLaw S, (∀ s, a s ≠ 0 → 0 < r s) ∧ (∀ s, r s ≠ 0 → 0 < a s) ∧
      minimumCost past r A c = generalized past a r A c ∧
      ∀ b : FiniteLaw S, (∀ s, b s ≠ 0 → 0 < r s) →
        generalized past a r A c ≤ generalized past b r A c := by
  obtain ⟨a, ha, best⟩ := exists_minimizer past r A c hc
  have least : IsLeast {z | ∃ b : FiniteLaw S, (∀ i, b i ≠ 0 → 0 < r i) ∧
      generalized past b r A c = z} (generalized past a r A c) := by
    refine ⟨⟨a, ha, rfl⟩, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    exact best b hb
  exact ⟨a, ha, minimizer_support past a r A c ha hc best, least.csInf_eq, best⟩

/-- The lower bound applies to every supported competitor by the two KL
remainders. The upper bound only needs the proposed law a. Multiplying by
the observed factor v includes the evidence and recognition cost. -/
theorem minimum_band (past : ℝ) (a r : FiniteLaw S) (A : FiniteKernel S Y) (c : FiniteLaw Y)
    (D : ℕ) (m : S → Y → ℕ) (v lo hi : ℝ) (hD : 0 < D)
    (hv : 0 < v) (hlo : 0 < lo) (hhi : 0 < hi) (hp : Real.log v = (D : ℝ) * past)
    (hm : ∀ i j, (m i j : ℝ) = D * A i j)
    (ha : ∀ i, 0 < a i ↔ 0 < r i) (hc : ∀ j, A.predictive r j ≠ 0 → 0 < c j)
    (bounds : ∀ i, 0 < r i → lo ≤ v * marginalProduct a r A c D m i ∧
      v * marginalProduct a r A c D m i ≤ hi) :
    LogBand D (minimumCost past r A c) lo hi := by
  obtain ⟨w, hw, _, value, best⟩ := attained past r A c hc
  rw [value]
  have mid (b : FiniteLaw S) (hb : ∀ i, b i ≠ 0 → 0 < r i) :=
    mean_bounds b (marginalCost a r A c) D past (Real.log lo) (Real.log hi) (by
      intro i hi
      have h := hb i hi
      obtain ⟨pos, eq⟩ := marginalProduct_spec a r A c D m hm ha hc i h
      rw [mul_add, ← hp, ← eq, ← Real.log_mul hv.ne' pos.ne']
      exact ⟨Real.log_le_log hlo (bounds i h).1, Real.log_le_log (mul_pos hv pos) (bounds i h).2⟩)
  have haa : ∀ i, a i ≠ 0 → 0 < a i := fun i h => lt_of_le_of_ne (a.nonneg i) h.symm
  have har : ∀ i, a i ≠ 0 → 0 < r i := fun i h => (ha i).mp (haa i h)
  have dp : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨dp, hlo, hhi, (mid w hw).1.trans (mul_le_mul_of_nonneg_left ?_ dp.le), ?_⟩
  · rw [generalized_expansion past w a r A c hw (fun i h => (ha i).mpr (hw i h)) hc]
    exact (le_add_of_nonneg_right (finiteKL_nonneg w a)).trans
      (le_add_of_nonneg_right (finiteKL_nonneg _ _))
  · apply (mul_le_mul_of_nonneg_left (best a har) dp.le).trans
    rw [generalized_expansion past a a r A c har haa hc, finiteKL_self, finiteKL_self,
      add_zero, add_zero]
    exact (mid a har).2

/-- One row-product check supplies a formula for all competing laws. -/
theorem marginal_profile {S Y : Type} [Fintype S] [Fintype Y]
    (past : ℝ) (b a r : FiniteLaw S) (A : FiniteKernel S Y) (c : FiniteLaw Y)
    (D : ℕ) (m : S → Y → ℕ) (L : ℝ)
    (ha : ∀ i, 0 < a i) (hr : ∀ i, 0 < r i) (hc : ∀ i, 0 < c i)
    (hD : 0 < D) (hm : ∀ i j, (m i j : ℝ) = D * A i j)
    (eq : ∀ i, marginalProduct a r A c D m i = L) :
    generalized past b r A c = past + Real.log L / D +
      finiteKL b a + finiteKL (A.predictive b) (A.predictive a) := by
  have rows : marginalCost a r A c = fun _ => Real.log L / D := by
    funext i
    have proof := (marginalProduct_spec a r A c D m hm
      (fun j => iff_of_true (ha j) (hr j)) (fun j _ => hc j) i (hr i)).2
    rw [eq i] at proof
    exact (eq_div_iff (by positivity : (D : ℝ) ≠ 0)).mpr (by rw [mul_comm, ← proof])
  rw [generalized_expansion past b a r A c (fun i _ => hr i)
        (fun i _ => ha i) (fun j _ => hc j),
      rows, expectation, ← Finset.sum_mul, b.sum_one, one_mul]

/-- The common row value supplies both a minimum and its unique attaining law.
The two excess KL terms are nonnegative even at a boundary competitor. -/
theorem row_optimum {S Y : Type} [Fintype S] [Fintype Y]
    (past : ℝ) (a r : FiniteLaw S) (A : FiniteKernel S Y) (c : FiniteLaw Y)
    (D : ℕ) (m : S → Y → ℕ) (L : ℝ)
    (ha : ∀ i, 0 < a i) (hr : ∀ i, 0 < r i) (hc : ∀ i, 0 < c i)
    (hD : 0 < D) (hm : ∀ i j, (m i j : ℝ) = D * A i j)
    (eq : ∀ i, marginalProduct a r A c D m i = L) :
    minimumCost past r A c = past + Real.log L / D ∧
      ∀ b, generalized past b r A c = past + Real.log L / D ↔ b = a := by
  have profile (b : FiniteLaw S) :=
    marginal_profile past b a r A c D m L ha hr hc hD hm eq
  have tight (b : FiniteLaw S) :
      generalized past b r A c = past + Real.log L / D ↔ b = a := by
    rw [profile]
    constructor
    · intro e
      apply (finiteKL_eq_zero_iff _ _).mp
      exact le_antisymm (by linarith only [e, finiteKL_nonneg (A.predictive b) (A.predictive a)])
        (finiteKL_nonneg b a)
    · rintro rfl
      rw [finiteKL_self, finiteKL_self, add_zero, add_zero]
  have least : IsLeast {z | ∃ b : FiniteLaw S, (∀ i, b i ≠ 0 → 0 < r i) ∧
      generalized past b r A c = z} (past + Real.log L / D) := by
    refine ⟨⟨a, fun i _ => hr i, (tight a).mpr rfl⟩, ?_⟩
    rintro _ ⟨b, _, rfl⟩
    rw [profile]
    exact (le_add_of_nonneg_right (finiteKL_nonneg b a)).trans
      (le_add_of_nonneg_right (finiteKL_nonneg _ _))
  exact ⟨least.csInf_eq, tight⟩

open FEP.DecisionRisk

variable {Z : Type*} [Fintype Z]

/-- Additional minimum cost of choosing a cell law and using its pooled
sensor. The reference on states is exactly the expansion of the cell law.
This definition compares future terms only. -/
def futureLoss (t : FiniteLaw Z) (R : FiniteKernel Z S) (A : FiniteKernel S Y)
    (c : FiniteLaw Y) : ℝ :=
  minimumCost 0 t (A.comp R) c - minimumCost 0 (R.predictive t) A c

/-- The observed contribution is a constant on the whole feasible face. -/
theorem minimumCost_shift (past : ℝ) (r : FiniteLaw S) (A : FiniteKernel S Y)
    (c : FiniteLaw Y) (hc : ∀ y, A.predictive r y ≠ 0 → 0 < c y) :
    minimumCost past r A c = past + minimumCost 0 r A c := by
  obtain ⟨a, ha, _, ea, ba⟩ := attained past r A c hc
  obtain ⟨b, hb, _, eb, bb⟩ := attained 0 r A c hc
  specialize ba b hb
  specialize bb a ha
  rw [ea, eb]
  unfold generalized at *
  linarith only [ba, bb]

/-- A known future penalty log w gives an exact band from the two
observed factors. Neither minimizing law needs a rational witness. -/
theorem penalty_band (vc vf : ℝ) (t : FiniteLaw Z) (R : FiniteKernel Z S)
    (r : FiniteLaw S) (A : FiniteKernel S Y) (c : FiniteLaw Y)
    (D : ℕ) (u v w k : ℝ) (hD : 0 < D) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hk : u / v * w ^ D = k) (hr : R.predictive t = r)
    (hc : ∀ y, A.predictive r y ≠ 0 → 0 < c y)
    (h : futureLoss t R A c = Real.log w)
    (cp : Real.log u = (D : ℝ) * vc) (fp : Real.log v = (D : ℝ) * vf) :
    LogBand D (minimumCost vc t (A.comp R) c - minimumCost vf r A c) k k := by
  have hc' : ∀ y, (A.comp R).predictive t y ≠ 0 → 0 < c y := by
    rw [FiniteKernel.predictive_comp, hr]
    exact hc
  rw [futureLoss, hr] at h
  have eq : Real.log k = (D : ℝ) *
      (minimumCost vc t (A.comp R) c - minimumCost vf r A c) := by
    rw [← hk, Real.log_mul (div_pos hu hv).ne' (pow_pos hw D).ne', Real.log_pow,
      Real.log_div hu.ne' hv.ne', cp, fp, ← h, minimumCost_shift vc _ _ _ hc',
      minimumCost_shift vf _ _ _ hc]
    ring
  have positive : 0 < k := hk ▸ mul_pos (div_pos hu hv) (pow_pos hw D)
  exact ⟨by exact_mod_cast hD, positive, positive, eq.le, eq.ge⟩

/-- Exact threshold for the gap of two independently optimized objectives.
The fine prior and the recognition law may have different supports. -/
theorem minimumCost_gap (q p r : FiniteLaw S) (C : FiniteKernel S Z)
    (f : Z → FiniteLaw S) (A : FiniteKernel S Y) (c : FiniteLaw Y)
    (surprise : ℝ) (hq : ∀ s, q s ≠ 0 → 0 < p s)
    (hc : ∀ y, A.predictive r y ≠ 0 → 0 < c y) :
    let t := C.predictive r
    let R := bayesReverse r C f
    minimumCost (observed (C.predictive q) (C.predictive p) surprise) t (A.comp R) c -
        minimumCost (observed q p surprise) r A c =
      futureLoss t R A c - discarded q p C := by
  intro t R
  have hr : R.predictive t = r := bayesReverse_recovers r C f
  have hc' : ∀ y, (A.comp R).predictive t y ≠ 0 → 0 < c y := by
    rw [FiniteKernel.predictive_comp, hr]
    exact hc
  rw [minimumCost_shift _ _ _ _ hc', minimumCost_shift (observed q p surprise) _ _ _ hc,
    futureLoss, hr]
  linarith only [observed_gap q p C hq surprise]

private theorem contract (a r : FiniteLaw S) (C : FiniteKernel S Z)
    (ha : ∀ s, a s ≠ 0 → 0 < r s) :
    finiteKL (C.predictive a) (C.predictive r) ≤ finiteKL a r := by
  apply sub_nonneg.mp
  rw [finiteKL_gap_eq_posterior a r C ha (fun _ => a) (fun _ => r)]
  exact conditionalKL_nonneg _ _ _

private theorem entropy_map_le (a r : FiniteLaw S) (A : FiniteKernel S Y)
    (U : FiniteKernel S Z) (B : FiniteKernel Z Y) (d : ℝ)
    (ha : ∀ s, a s ≠ 0 → 0 < r s)
    (h : ∀ s z, 0 < r s * U s z → entropy (B.row z) ≤ entropy (A.row s) + d) :
    conditionalEntropy (U.predictive a) B ≤ conditionalEntropy a A + d := by
  simp only [conditionalEntropy, FiniteKernel.predictive_mass, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ s, ∑ z, a s * U s z * (entropy (A.row s) + d) := by
      refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun z _ => ?_
      by_cases hs : a s = 0
      · simp [hs]
      by_cases hz : U s z = 0
      · simp [hz]
      exact mul_le_mul_of_nonneg_left
        (h s z (mul_pos (ha s hs) (lt_of_le_of_ne (U.nonneg s z) (Ne.symm hz))))
        (mul_nonneg (a.nonneg s) (U.nonneg s z))
    _ = _ := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, U.sum_one, mul_one, mul_add]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, a.sum_one, one_mul]

/-- Map states through U and reports through a preference-preserving V.
If the two routes agree, neither KL can increase. Only the entropy
change on supported state transitions needs an upper bound. -/
theorem minimumCost_map_le (r : FiniteLaw S) (A : FiniteKernel S Y) (c : FiniteLaw Y)
    (U : FiniteKernel S Z) (B : FiniteKernel Z Y) (V : FiniteKernel Y Y) (d : ℝ)
    (hc : ∀ y, A.predictive r y ≠ 0 → 0 < c y)
    (hv : V.predictive c = c) (routes : B.comp U = V.comp A)
    (h : ∀ s z, 0 < r s * U s z → entropy (B.row z) ≤ entropy (A.row s) + d) :
    minimumCost 0 (U.predictive r) B c ≤ minimumCost 0 r A c + d := by
  have report (a : FiniteLaw S) : B.predictive (U.predictive a) =
      V.predictive (A.predictive a) := by
    rw [← FiniteKernel.predictive_comp, routes, FiniteKernel.predictive_comp]
  have hc' := predictive_relativeSupport (A.predictive r) c V hc
  rw [hv, ← report r] at hc'
  obtain ⟨a, ha, _, ea, _⟩ := attained 0 r A c hc
  obtain ⟨b, _, _, eb, best⟩ := attained 0 (U.predictive r) B c hc'
  have supp (y : Y) (hy : A.predictive a y ≠ 0) : 0 < c y :=
    hc y (predictive_relativeSupport a r A ha y hy).ne'
  have risk := contract (A.predictive a) c V supp
  rw [hv, ← report a] at risk
  rw [ea, eb]
  apply (best _ (predictive_relativeSupport a r U ha)).trans
  unfold generalized predictiveCost
  linarith only [contract a r U ha, risk, entropy_map_le a r A U B d ha h]

/-- A constant entropy increment is exact if a preference-preserving
channel reproduces the pooled sensor from the original report. Reverse
the state map by expansion and leave the reports alone to get the other
inequality. The increment may be strictly positive. -/
theorem futureLoss_eq_rowShift (r : FiniteLaw S) (C : FiniteKernel S Z)
    (R : FiniteKernel Z S) (A : FiniteKernel S Y) (c : FiniteLaw Y)
    (V : FiniteKernel Y Y) (d : ℝ)
    (joint : ∀ z s, C.predictive r z * R z s = r s * C s z)
    (recover : R.predictive (C.predictive r) = r)
    (hc : ∀ y, A.predictive r y ≠ 0 → 0 < c y)
    (hv : V.predictive c = c) (routes : (A.comp R).comp C = V.comp A)
    (h : ∀ s z, 0 < r s * C s z → entropy ((A.comp R).row z) = entropy (A.row s) + d) :
    futureLoss (C.predictive r) R A c = d := by
  classical
  have upper := minimumCost_map_le r A c C (A.comp R) V d hc hv routes
    (fun s z hs => (h s z hs).le)
  have hc' : ∀ y, (A.comp R).predictive (C.predictive r) y ≠ 0 → 0 < c y := by
    rw [FiniteKernel.predictive_comp, recover]
    exact hc
  have lower := minimumCost_map_le (C.predictive r) (A.comp R) c R A
    FiniteKernel.identity (-d) hc' (FiniteKernel.predictive_identity c)
    (FiniteKernel.comp_identity_left _).symm (by
      intro z s hz
      rw [joint] at hz
      linarith only [h s z hz])
  rw [recover] at lower
  rw [futureLoss, recover]
  linarith only [upper, lower]

/-- The future penalty splits into information left inside each cell,
state complexity lost under expansion, and the state and report penalties
of using the lifted optimum in place of the best fine law. -/
theorem futureLoss_decomposition (t : FiniteLaw Z) (R : FiniteKernel Z S)
    (A : FiniteKernel S Y) (c : FiniteLaw Y)
    (hc : ∀ y, A.predictive (R.predictive t) y ≠ 0 → 0 < c y) :
    ∃ (b : FiniteLaw Z) (a : FiniteLaw S),
      (∀ z, 0 < b z ↔ 0 < t z) ∧ (∀ s, 0 < a s ↔ 0 < R.predictive t s) ∧
      minimumCost 0 t (A.comp R) c = generalized 0 b t (A.comp R) c ∧
      minimumCost 0 (R.predictive t) A c = generalized 0 a (R.predictive t) A c ∧
      futureLoss t R A c =
        within b R A + discarded b t R + finiteKL (R.predictive b) a +
          finiteKL (A.predictive (R.predictive b)) (A.predictive a) := by
  have hc' : ∀ y, (A.comp R).predictive t y ≠ 0 → 0 < c y := by
    rw [FiniteKernel.predictive_comp]
    exact hc
  obtain ⟨b, hb, htb, eb, _⟩ := attained 0 t (A.comp R) c hc'
  obtain ⟨a, ha, hra, ea, best⟩ := attained 0 (R.predictive t) A c hc
  refine ⟨b, a, fun z => ⟨fun h => hb z h.ne', fun h => htb z h.ne'⟩,
    fun s => ⟨fun h => ha s h.ne', fun h => hra s h.ne'⟩, eb, ea, ?_⟩
  have fine := generalized_fixed_point_gap 0 a (R.predictive b) (R.predictive t) A c
    (predictive_relativeSupport b t R hb) hc
    (minimizer_is_fixed_point 0 a (R.predictive t) A c ha hc best)
  have state : finiteKL b t - finiteKL (R.predictive b) (R.predictive t) =
      discarded b t R := finiteKL_gap_eq_posterior b t R hb _ _
  rw [futureLoss, eb, ea]
  unfold generalized at fine ⊢
  linarith only [fine, state, predictive_gap b R A c]

private theorem remaining (t : FiniteLaw Z) (R : FiniteKernel Z S)
    (A : FiniteKernel S Y) (c : FiniteLaw Y)
    (hc : ∀ y, A.predictive (R.predictive t) y ≠ 0 → 0 < c y) :
    ∃ b : FiniteLaw Z, (∀ z, 0 < b z ↔ 0 < t z) ∧ within b R A ≤ futureLoss t R A c := by
  obtain ⟨b, a, supp, _, _, _, eq⟩ := futureLoss_decomposition t R A c hc
  refine ⟨b, supp, ?_⟩
  rw [eq]
  exact ((le_add_of_nonneg_right (show 0 ≤ discarded b t R from conditionalKL_nonneg _ _ _)).trans
    (le_add_of_nonneg_right (finiteKL_nonneg _ _))).trans
      (le_add_of_nonneg_right (finiteKL_nonneg _ _))

theorem futureLoss_nonneg (t : FiniteLaw Z) (R : FiniteKernel Z S)
    (A : FiniteKernel S Y) (c : FiniteLaw Y)
    (hc : ∀ y, A.predictive (R.predictive t) y ≠ 0 → 0 < c y) :
    0 ≤ futureLoss t R A c := by
  obtain ⟨b, _, h⟩ := remaining t R A c hc
  exact (within_nonneg b R A).trans h

/-- The optimized penalty adds exactly along successive expansions.
The middle model uses the induced prediction and the induced sensor. -/
theorem futureLoss_cascade {W : Type*} [Fintype W] (w : FiniteLaw W)
    (T : FiniteKernel W Z) (R : FiniteKernel Z S) (A : FiniteKernel S Y)
    (c : FiniteLaw Y) :
    futureLoss w (R.comp T) A c =
      futureLoss w T (A.comp R) c + futureLoss (T.predictive w) R A c := by
  unfold futureLoss
  rw [FiniteKernel.comp_assoc, FiniteKernel.predictive_comp]
  ring

/-- If the report law is constant on every occupied expansion row, then
pushing *any* supported fine law back through the Bayesian inverse of R
preserves every expected statistic of its sensor row. -/
theorem rowStatistic_preserved (t : FiniteLaw Z) (R : FiniteKernel Z S)
    (A : FiniteKernel S Y) (a : FiniteLaw S) (ha : ∀ s, a s ≠ 0 → 0 < R.predictive t s)
    (h : within t R A = 0) (f : S → FiniteLaw Z) (g : FiniteLaw Y → ℝ) :
    let Q := bayesReverse t R f
    expectation (Q.predictive a) (fun z => g ((A.comp R).row z)) =
      expectation a (fun s => g (A.row s)) := by
  intro Q
  simp only [expectation, FiniteKernel.predictive_mass, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  calc
    _ = ∑ z, a s * Q s z * g (A.row s) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hs : a s = 0
      · simp [hs]
      by_cases hz : Q s z = 0
      · simp [hz]
      have joint : 0 < t z * R z s := by
        rw [← bayesReverse_joint t R f s z]
        exact mul_pos (ha s hs) (lt_of_le_of_ne (Q.nonneg s z) (Ne.symm hz))
      have ht : 0 < t z := pos_of_mul_pos_left joint (R.nonneg z s)
      have hr : 0 < R z s := pos_of_mul_pos_right joint (t.nonneg z)
      rw [((within_eq_zero_iff t R A).mp h) z ht s hr]
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, Q.sum_one, mul_one]

private theorem preserve_cost (t : FiniteLaw Z) (R : FiniteKernel Z S)
    (A : FiniteKernel S Y) (a : FiniteLaw S) (ha : ∀ s, a s ≠ 0 → 0 < R.predictive t s)
    (h : within t R A = 0) (f : S → FiniteLaw Z) (c : FiniteLaw Y) :
    let Q := bayesReverse t R f
    predictiveCost (Q.predictive a) (A.comp R) c = predictiveCost a A c := by
  intro Q
  have report : (A.comp R).predictive (Q.predictive a) = A.predictive a := by
    apply FiniteLaw.ext_mass
    funext y
    exact rowStatistic_preserved t R A a ha h f (fun law => law y)
  rw [predictiveCost, predictiveCost, report]
  exact congrArg (finiteKL (A.predictive a) c + ·)
    (rowStatistic_preserved t R A a ha h f entropy)

/-- Optimizing the two future laws independently preserves the value
exactly when the sensor pools without losing conditional information.
Overlaps and zero prior cells are allowed. -/
theorem futureLoss_eq_zero_iff (t : FiniteLaw Z) (R : FiniteKernel Z S)
    (A : FiniteKernel S Y) (c : FiniteLaw Y)
    (hc : ∀ y, A.predictive (R.predictive t) y ≠ 0 → 0 < c y) :
    futureLoss t R A c = 0 ↔ within t R A = 0 := by
  constructor
  · intro h
    obtain ⟨b, supp, lower⟩ := remaining t R A c hc
    have hz : within b R A = 0 := le_antisymm (lower.trans h.le) (within_nonneg b R A)
    rw [within_eq_zero_iff] at hz ⊢
    exact fun z ht => hz z ((supp z).mpr ht)
  · intro h
    apply le_antisymm _ (futureLoss_nonneg t R A c hc)
    have hc' : ∀ y, (A.comp R).predictive t y ≠ 0 → 0 < c y := by
      rw [FiniteKernel.predictive_comp]
      exact hc
    obtain ⟨a, ha, _, ea, _⟩ := attained 0 (R.predictive t) A c hc
    obtain ⟨b, _, _, eb, best⟩ := attained 0 t (A.comp R) c hc'
    let Q := bayesReverse t R (fun _ => t)
    have recovers : Q.predictive (R.predictive t) = t :=
      bayesReverse_recovers t R (fun _ => t)
    have hb := predictive_relativeSupport a (R.predictive t) Q ha
    have kl := contract a (R.predictive t) Q ha
    rw [recovers] at hb kl
    rw [futureLoss, ea, eb]
    apply sub_nonpos.mpr
    apply (best (Q.predictive a) hb).trans
    have score : predictiveCost (Q.predictive a) (A.comp R) c = predictiveCost a A c :=
      preserve_cost t R A a ha h (fun _ => t) c
    rw [generalized, generalized, score]
    exact add_le_add (add_le_add le_rfl kl) le_rfl

/-- The strict test uses only the two channels and the support of the
prediction. Every preference law positive on possible reports agrees on it. -/
theorem futureLoss_pos_iff (t : FiniteLaw Z) (R : FiniteKernel Z S)
    (A : FiniteKernel S Y) (c : FiniteLaw Y)
    (hc : ∀ y, A.predictive (R.predictive t) y ≠ 0 → 0 < c y) :
    0 < futureLoss t R A c ↔
      ∃ z, 0 < t z ∧ ∃ s, 0 < R z s ∧ A.row s ≠ (A.comp R).row z := by
  have nn := futureLoss_nonneg t R A c hc
  rw [lt_iff_le_and_ne, and_iff_right nn, ne_comm, Ne,
    futureLoss_eq_zero_iff t R A c hc, within_eq_zero_iff]
  push Not
  rfl

/-- A simple sign rule for a lossless sensor grouping. It still permits
a strict ranking reversal if the supplied overlapping-cell trial incurs
a state-complexity penalty. -/
theorem sufficient_minimum_gap (q p r : FiniteLaw S) (C : FiniteKernel S Z)
    (f : Z → FiniteLaw S) (A : FiniteKernel S Y) (c : FiniteLaw Y)
    (surprise : ℝ) (hq : ∀ s, q s ≠ 0 → 0 < p s)
    (hc : ∀ y, A.predictive r y ≠ 0 → 0 < c y) :
    let t := C.predictive r
    let R := bayesReverse r C f
    minimumCost (observed (C.predictive q) (C.predictive p) surprise) t (A.comp R) c -
        minimumCost (observed q p surprise) r A c = -discarded q p C ↔
      ∀ z, 0 < t z → ∀ s, 0 < R z s → A.row s = (A.comp R).row z := by
  intro t R
  have permitted : ∀ y, A.predictive (R.predictive t) y ≠ 0 → 0 < c y := by
    rw [show R.predictive t = r from bayesReverse_recovers r C f]
    exact hc
  have h : futureLoss t R A c - discarded q p C = -discarded q p C ↔
      futureLoss t R A c = 0 := by constructor <;> intro h <;> linarith only [h]
  change (_ - _) = _ ↔ _
  rw [show minimumCost (observed (C.predictive q) (C.predictive p) surprise) t (A.comp R) c -
    minimumCost (observed q p surprise) r A c = futureLoss t R A c - discarded q p C from
      minimumCost_gap q p r C f A c surprise hq hc, h, futureLoss_eq_zero_iff t R A c permitted,
    within_eq_zero_iff]

/-- Strict reversal in either direction has one criterion. The observed
KL loss must lie strictly between the future penalty of the supplied trial
and the penalty after independent minimization. Equality at an endpoint
is a tie. -/
theorem reversal_iff (q p r : FiniteLaw S) (C : FiniteKernel S Z)
    (f : Z → FiniteLaw S) (A : FiniteKernel S Y) (c : FiniteLaw Y)
    (b : FiniteLaw Z) (surprise : ℝ) (hq : ∀ s, q s ≠ 0 → 0 < p s)
    (hb : ∀ z, b z ≠ 0 → 0 < C.predictive r z)
    (hc : ∀ y, A.predictive r y ≠ 0 → 0 < c y) :
    let t := C.predictive r
    let R := bayesReverse r C f
    let vf := observed q p surprise
    let vc := observed (C.predictive q) (C.predictive p) surprise
    let fixed := generalized vc b t (A.comp R) c - generalized vf (R.predictive b) r A c
    let optimized := minimumCost vc t (A.comp R) c - minimumCost vf r A c
    let x := within b R A + discarded b t R
    let y := futureLoss t R A c
    let d := discarded q p C
    fixed * optimized < 0 ↔ (x < d ∧ d < y) ∨ (y < d ∧ d < x) := by
  intro t R vf vc fixed optimized x y d
  have hf : fixed = x - d := by
    have h := generalized_gap q p C hq surprise b t hb R A c
    rw [show R.predictive t = r from bayesReverse_recovers r C f] at h
    exact h
  have hm : optimized = y - d := minimumCost_gap q p r C f A c surprise hq hc
  rw [hf, hm, mul_neg_iff]
  simp only [sub_neg, sub_pos]
  tauto

/-- A trial and its expansion predict the same report. Changing preferences
therefore leaves their difference unchanged. -/
theorem trial_preference_invariant (vc vf : ℝ) (b t : FiniteLaw Z)
    (R : FiniteKernel Z S) (r : FiniteLaw S) (A : FiniteKernel S Y) (c d : FiniteLaw Y) :
    generalized vc b t (A.comp R) c - generalized vf (R.predictive b) r A c =
    generalized vc b t (A.comp R) d - generalized vf (R.predictive b) r A d := by
  simp only [generalized, predictiveCost, FiniteKernel.predictive_comp]
  ring

/-- If every supported row has the same report distribution then no
supported change of state law improves on the prediction itself. -/
theorem minimumCost_constant (v : ℝ) (t : FiniteLaw Z) (B : FiniteKernel Z Y)
    (p c : FiniteLaw Y) (h : ∀ z, 0 < t z → B.row z = p) :
    minimumCost v t B c = v + (finiteKL p c + entropy p) := by
  have score (b : FiniteLaw Z) (hb : ∀ z, b z ≠ 0 → 0 < t z) :
      predictiveCost b B c = finiteKL p c + entropy p := by
    have avg (g : FiniteLaw Y → ℝ) : ∑ z, b z * g (B.row z) = g p := by
      calc
        _ = ∑ z, b z * g p := by
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hz : b z = 0
          · simp [hz]
          rw [h z (hb z hz)]
        _ = _ := by rw [← Finset.sum_mul, b.sum_one, one_mul]
    have eq : B.predictive b = p :=
      FiniteLaw.ext_mass (funext fun y => avg (fun law => law y))
    rw [predictiveCost, eq, show conditionalEntropy b B = entropy p from avg entropy]
  have least : IsLeast {x | ∃ b : FiniteLaw Z, (∀ z, b z ≠ 0 → 0 < t z) ∧
      generalized v b t B c = x} (v + (finiteKL p c + entropy p)) := by
    have ht : ∀ z, t z ≠ 0 → 0 < t z := fun z hz => lt_of_le_of_ne (t.nonneg z) hz.symm
    refine ⟨⟨t, ht, ?_⟩, ?_⟩
    · rw [generalized, finiteKL_self, add_zero, score t ht]
    · rintro _ ⟨b, hb, rfl⟩
      rw [generalized, score b hb]
      exact add_le_add (le_add_of_nonneg_right (finiteKL_nonneg b t)) le_rfl
  exact least.csInf_eq

/-- A supported fine law u with the same report p as every occupied
coarse row gives a preference-independent lower bound. Equality holds
exactly when u is the self-consistent fine optimum at the chosen
preferences. The two models need not have the same state space. -/
theorem matched_report_bound (vc vf : ℝ) (t : FiniteLaw Z) (B : FiniteKernel Z Y)
    (u r : FiniteLaw S) (A : FiniteKernel S Y) (p c : FiniteLaw Y)
    (h : ∀ z, 0 < t z → B.row z = p)
    (hu : ∀ s, u s ≠ 0 → 0 < r s) (hp : A.predictive u = p)
    (hc : ∀ y, A.predictive r y ≠ 0 → 0 < c y) :
    let lower := vc - vf + entropy p - conditionalEntropy u A - finiteKL u r
    let gap := minimumCost vc t B c - minimumCost vf r A c
    lower ≤ gap ∧ (gap = lower ↔
      ControlledMarkov.controlPosterior r 1 (rowCost A c p) = u) := by
  intro lower gap
  obtain ⟨a, ha, _, value, best⟩ := attained vf r A c hc
  have diff : gap - lower = generalized vf u r A c - generalized vf a r A c := by
    unfold gap lower
    rw [minimumCost_constant vc t B p c h, value]
    simp only [generalized, predictiveCost, hp]
    ring
  refine ⟨?_, ?_⟩
  · rw [← sub_nonneg, diff]
    exact sub_nonneg.mpr (best u hu)
  rw [← sub_eq_zero, diff, sub_eq_zero, ← hp]
  constructor
  · intro eq
    exact minimizer_is_fixed_point vf u r A c hu hc fun b hb => eq.le.trans (best b hb)
  · intro fixed
    have d := generalized_fixed_point_gap vf u a r A c ha hc fixed
    apply le_antisymm _ (best u hu)
    rw [← sub_nonneg, d]
    exact add_nonneg (finiteKL_nonneg _ _) (finiteKL_nonneg _ _)

private theorem identity_entropy [DecidableEq S] (s : S) :
    entropy (FiniteKernel.identity.row s) = 0 := by
  rw [entropy]
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : i = s <;> simp [FiniteKernel.row, FiniteKernel.identity,
    FiniteKernel.deterministic, h, Real.negMulLog_eq_neg]

private theorem identity_crossEntropy [DecidableEq S] (s : S) (p : FiniteLaw S) :
    crossEntropy (FiniteKernel.identity.row s) p = -Real.log (p s) := by
  simp [crossEntropy, FiniteKernel.row, FiniteKernel.identity, FiniteKernel.deterministic,
    neg_mul, ite_mul]

/-- With a perfect sensor, the optimal state masses are proportional
to the geometric means of forecast and preference masses. -/
theorem perfect_optimum_ratio [DecidableEq S] (r c a : FiniteLaw S)
    (hr : ∀ s, 0 < r s) (hc : ∀ s, 0 < c s) (ha : ∀ s, 0 < a s)
    (value : minimumCost 0 r FiniteKernel.identity c =
      generalized 0 a r FiniteKernel.identity c) :
    ∃ k : ℝ, 0 < k ∧ ∀ s, c s = k * (a s / r s) ^ 2 * r s := by
  obtain ⟨u, _, _, eu, best⟩ := attained 0 r FiniteKernel.identity c (fun y _ => hc y)
  have fixed := minimizer_is_fixed_point 0 a r FiniteKernel.identity c
    (fun s _ => hr s) (fun y _ => hc y) (by rw [← value, eu]; exact best)
  rw [FiniteKernel.predictive_identity] at fixed
  let e := fun s => 1 * rowCost FiniteKernel.identity c a s
  change ControlledMarkov.boltzmannPosterior r e = a at fixed
  refine ⟨ControlledMarkov.boltzmannPartition r e,
    ControlledMarkov.boltzmannPartition_pos r e, fun s => ?_⟩
  have cost : -(e s) = Real.log (c s) - Real.log (a s) := by
    simp only [e, one_mul, rowCost, identity_entropy, identity_crossEntropy]
    ring
  have step := ControlledMarkov.boltzmannPosterior_mul_partition r e s
  rw [fixed, ControlledMarkov.boltzmannWeight, cost, Real.exp_sub,
    Real.exp_log (hc s), Real.exp_log (ha s)] at step
  have eq : a s * ControlledMarkov.boltzmannPartition r e * a s = r s * c s := by
    rw [step, mul_assoc, div_mul_cancel₀ _ (ha s).ne']
  field_simp [(hr s).ne']
  linarith only [eq]

private theorem equal_ratio (a r : FiniteLaw S) (b t : FiniteLaw Z)
    (R : FiniteKernel Z S) (ha : ∀ s, 0 < a s) (hr : ∀ s, 0 < r s)
    (ht : ∀ z, 0 < t z) (lift : R.predictive b = a) (prior : R.predictive t = r)
    (loss : discarded b t R = 0) (z : Z) (s : S) (hs : 0 < R z s) :
    a s / r s = b z / t z := by
  let Q := bayesReverse t R (fun _ => t)
  have rows := (discarded_eq_zero_iff b t R).mp loss s (by rw [lift]; exact ha s)
  have channel := congrArg (fun p : FiniteLaw Z => p z) rows
  change bayesReverse b R (fun _ => b) s z = Q s z at channel
  have h₁ := bayesReverse_joint b R (fun _ => b) s z
  rw [lift, channel] at h₁
  have h₂ : r s * Q s z = t z * R z s := by
    rw [← prior]
    exact bayesReverse_joint t R (fun _ => t) s z
  apply (div_eq_div_iff (hr s).ne' (ht z).ne').mpr
  apply mul_right_cancel₀ hs.ne'
  calc
    a s * t z * R z s = a s * (r s * Q s z) := by rw [h₂, mul_assoc]
    _ = r s * (a s * Q s z) := by ring
    _ = b z * r s * R z s := by rw [h₁]; ring

private theorem preserve_preference (r c : FiniteLaw S) (C : FiniteKernel S Z)
    (R : FiniteKernel Z S) (hr : ∀ s, 0 < r s)
    (joint : ∀ z s, C.predictive r z * R z s = r s * C s z)
    (g : Z → ℝ) (ratio : ∀ z s, 0 < R z s → c s = g z * r s) :
    (R.comp C).predictive c = c := by
  have entry (z : Z) (s : S) : c s * C s z = g z * C.predictive r z * R z s := by
    by_cases hz : R z s = 0
    · have zero := joint z s
      rw [hz, mul_zero] at zero
      have h := (mul_eq_zero.mp zero.symm).resolve_left (hr s).ne'
      rw [hz, h, mul_zero, mul_zero]
    rw [ratio z s (lt_of_le_of_ne (R.nonneg z s) (Ne.symm hz)), mul_assoc, ← joint, mul_assoc]
  have total (z : Z) : C.predictive c z = g z * C.predictive r z := by
    rw [FiniteKernel.predictive_mass]
    simp_rw [entry z]
    rw [← Finset.mul_sum, R.sum_one, mul_one]
  rw [FiniteKernel.predictive_comp]
  apply FiniteLaw.ext_mass
  funext s
  rw [FiniteKernel.predictive_mass]
  simp_rw [total, ← entry _ s]
  rw [← Finset.mul_sum, C.sum_one, mul_one]

/-- A sharp lower bound for perfect reports with constant reverse-row
entropy. At equality the preference/forecast ratio must be constant
within each supported reverse row. This result assumes positive forecast,
cell and preference masses. The grouping can be stochastic. -/
theorem perfect_loss_iff [DecidableEq S] (r c : FiniteLaw S) (C : FiniteKernel S Z)
    (R : FiniteKernel Z S) (d : ℝ) (hr : ∀ s, 0 < r s) (hc : ∀ s, 0 < c s)
    (ht : ∀ z, 0 < C.predictive r z)
    (joint : ∀ z s, C.predictive r z * R z s = r s * C s z)
    (recover : R.predictive (C.predictive r) = r)
    (rows : ∀ z, entropy (R.row z) = d) :
    let loss := futureLoss (C.predictive r) R FiniteKernel.identity c
    d ≤ loss ∧ (loss = d ↔ ∃ g : Z → ℝ, ∀ z s, 0 < R z s → c s = g z * r s) := by
  intro loss
  let t := C.predictive r
  obtain ⟨b, a, _, support, _, value, eq⟩ :=
    futureLoss_decomposition t R FiniteKernel.identity c (fun y _ => hc y)
  have actual (s : S) : 0 < a s := (support s).mpr (by
    change 0 < R.predictive (C.predictive r) s
    rw [recover]
    exact hr s)
  have missing : within b R FiniteKernel.identity = d := by
    rw [within_identity, conditionalEntropy]
    simp_rw [rows]
    rw [← Finset.sum_mul, b.sum_one, one_mul]
  rw [missing] at eq
  have hd : 0 ≤ discarded b t R := conditionalKL_nonneg _ _ _
  have hs := finiteKL_nonneg (R.predictive b) a
  have hy := finiteKL_nonneg (FiniteKernel.identity.predictive (R.predictive b))
    (FiniteKernel.identity.predictive a)
  change loss = _ at eq
  refine ⟨by linarith only [eq, hd, hs, hy], ?_⟩
  constructor
  · intro h
    have h₁ : discarded b t R = 0 := by linarith only [eq, h, hd, hs, hy]
    have h₂ : R.predictive b = a :=
      (finiteKL_eq_zero_iff _ _).mp (by linarith only [eq, h, hd, hs, hy])
    have prior : R.predictive t = r := recover
    rw [prior] at value
    obtain ⟨k, _, scale⟩ := perfect_optimum_ratio r c a hr hc actual value
    refine ⟨fun z => k * (b z / t z) ^ 2, fun z s hz => ?_⟩
    rw [scale s, equal_ratio a r b t R actual hr ht h₂ prior h₁ z s hz]
  · rintro ⟨g, ratio⟩
    refine futureLoss_eq_rowShift r C R FiniteKernel.identity c (R.comp C) d
      joint recover (fun y _ => hc y) (preserve_preference r c C R hr joint g ratio) ?_ ?_
    · rw [FiniteKernel.comp_identity_left, FiniteKernel.comp_identity_right]
    · intro s z _
      rw [FiniteKernel.comp_identity_left, rows, identity_entropy, zero_add]

end OntologyReplay
end
