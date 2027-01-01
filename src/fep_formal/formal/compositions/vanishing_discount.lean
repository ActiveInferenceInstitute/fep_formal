module
public import FepSketches.compositions.compact_control
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# Vanishing discounts on compact belief spaces

A common Lipschitz constant for the discounted values yields compactness
after centering at a reference belief. The minimum over actions depends
continuously on the continuation value, so the limit satisfies the
average cost optimality equation without any convergence assumption on
the selected actions.
-/

namespace FEPComposed.VanishingDiscount

open FEPComposed.DiscountedControl (Model Q)
open FEPComposed.CompactControl Filter
open scoped Topology NNReal BoundedContinuousFunction

noncomputable section

variable {B U Y : Type*} [Fintype Y] (M : Model B U Y)

def reprice (d : ℝ) (hd : 0 ≤ d) (hl : d < 1) : Model B U Y :=
  { M with discount := d, nonneg := hd, lt_one := hl }

variable [MetricSpace B]

def step (h : C(B, ℝ)) (b : B) (a : U) : ℝ :=
  M.stage b a + ∑ y, M.observation b a y * h (M.update b a y)

def Solution (h : C(B, ℝ)) (g : ℝ) : Prop :=
  ∀ b, ∃ a, step M h b a = g + h b ∧ ∀ u, g + h b ≤ step M h b u

def best (h : C(B, ℝ)) (b : B) : ℝ :=
  sInf (step M h b '' Set.univ)

variable [TopologicalSpace U] (R : Regular M)

include R in
theorem regular_reprice (d : ℝ) (hd : 0 ≤ d) (hl : d < 1) :
    Regular (reprice M d hd hl) :=
  ⟨R.stage, R.observation, R.update⟩

variable [CompactSpace B]

include R in
theorem continuous_step (b : B) :
    Continuous (fun p : C(B, ℝ) × U ↦ step M p.1 b p.2) := by
  unfold step
  apply ((R.stage.comp (Continuous.prodMk_right b)).comp continuous_snd).add
  apply continuous_finsetSum
  intro y _
  apply (((R.observation y).comp (Continuous.prodMk_right b)).comp continuous_snd).mul
  exact continuous_eval.comp
    (continuous_fst.prodMk (((R.update y).comp (Continuous.prodMk_right b)).comp continuous_snd))

variable [CompactSpace U]

include R in
theorem continuous_best (b : B) : Continuous (fun h : C(B, ℝ) ↦ best M h b) :=
  isCompact_univ.continuous_sInf (f := fun h a ↦ step M h b a) (continuous_step M R b)

variable [Nonempty U]

include R in
theorem best_attained (h : C(B, ℝ)) (b : B) :
    ∃ a, best M h b = step M h b a ∧ ∀ u, step M h b a ≤ step M h b u := by
  have hf : Continuous (step M h b) := (continuous_step M R b).comp (Continuous.prodMk_right h)
  obtain ⟨a, _, ha, hmin⟩ :=
    isCompact_univ.exists_sInf_image_eq_and_le Set.univ_nonempty hf.continuousOn
  exact ⟨a, ha, fun u ↦ hmin u (Set.mem_univ u)⟩

def discounted (d : ℝ) (hd : 0 ≤ d) (hl : d < 1) : C(B, ℝ) :=
  value (reprice M d hd hl) (regular_reprice M R d hd hl)

def relative (origin : B) (d : ℝ) (hd : 0 ≤ d) (hl : d < 1) : C(B, ℝ) :=
  discounted M R d hd hl - ContinuousMap.const B (discounted M R d hd hl origin)

def charge (origin : B) (d : ℝ) (hd : 0 ≤ d) (hl : d < 1) : ℝ :=
  (1 - d) * discounted M R d hd hl origin

theorem relative_origin (origin : B) (d : ℝ) (hd : 0 ≤ d) (hl : d < 1) :
    relative M R origin d hd hl origin = 0 :=
  sub_self _

theorem relative_lipschitz (origin : B) (d : ℝ) (hd : 0 ≤ d) (hl : d < 1)
    (K : ℝ≥0) (hK : LipschitzWith K (discounted M R d hd hl)) :
    LipschitzWith K (relative M R origin d hd hl) := by
  apply LipschitzWith.of_dist_le_mul
  intro b b'
  simpa only [relative, sub_apply, ContinuousMap.const_apply,
    Real.dist_eq, sub_sub_sub_cancel_right] using hK.dist_le_mul b b'

theorem step_relative (origin : B) (d : ℝ) (hd : 0 ≤ d) (hl : d < 1) (b : B) (a : U) :
    step M (d • relative M R origin d hd hl) b a =
      Q (reprice M d hd hl) (discounted M R d hd hl) b a -
        d * discounted M R d hd hl origin := by
  let v := discounted M R d hd hl
  change M.stage b a + ∑ y, M.observation b a y * (d * (v (M.update b a y) - v origin)) =
    M.stage b a + d * (∑ y, M.observation b a y * v (M.update b a y)) - d * v origin
  simp_rw [mul_left_comm _ d, ← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, (M.observation b a).sum_one, one_mul]
  ring

theorem relative_equation (origin : B) (d : ℝ) (hd : 0 ≤ d) (hl : d < 1) (b : B) :
    best M (d • relative M R origin d hd hl) b =
      charge M R origin d hd hl + relative M R origin d hd hl b := by
  obtain ⟨a, ha, hmin⟩ := best_attained M R (d • relative M R origin d hd hl) b
  let D := reprice M d hd hl
  let S := regular_reprice M R d hd hl
  let v := discounted M R d hd hl
  have hs := hmin (stationary D S b)
  rw [step_relative, step_relative, show discounted M R d hd hl = value D S from rfl,
    ← stationary_eq] at hs
  rw [ha, step_relative]
  change Q D v b a - d * v origin = (1 - d) * v origin + (v b - v origin)
  have he : Q D v b a = v b := le_antisymm ((sub_le_sub_iff_right _).mp hs) (optimal_le D S b a)
  rw [he]
  ring

/-- Centering a uniformly Lipschitz sequence controls its range by the
diameter of the belief space. Arzelà–Ascoli then supplies a uniform limit. -/
theorem centered_subsequence (f : ℕ → C(B, ℝ)) (origin : B) (K : ℝ≥0)
    (hz : ∀ n, f n origin = 0) (hK : ∀ n, LipschitzWith K (f n)) :
    ∃ (h : C(B, ℝ)) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (f ∘ φ) atTop (𝓝 h) := by
  let E := ContinuousMap.isometryEquivBoundedOfCompact B ℝ
  let g := fun n ↦ E (f n)
  let A := Set.range g
  let D := (K : ℝ) * Metric.diam (Set.univ : Set B)
  have hb : ∀ (u : B →ᵇ ℝ) (x : B), u ∈ A → u x ∈ Set.Icc (-D) D := by
    rintro _ x ⟨n, rfl⟩
    have h := (hK n).dist_le_mul x origin
    rw [hz, Real.dist_eq, sub_zero] at h
    exact abs_le.mp (h.trans (mul_le_mul_of_nonneg_left
      (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ x) (Set.mem_univ origin))
      K.coe_nonneg))
  have he : Equicontinuous ((↑) : A → B → ℝ) := by
    apply (LipschitzWith.uniformEquicontinuous _ K ?_).equicontinuous
    rintro ⟨_, n, rfl⟩
    exact hK n
  have hc := BoundedContinuousFunction.arzela_ascoli _ isCompact_Icc A hb he
  obtain ⟨h, _, φ, hφ, ht⟩ := hc.tendsto_subseq (x := g) (fun n ↦ subset_closure
    (Set.mem_range_self n))
  refine ⟨E.symm h, φ, hφ, ?_⟩
  simpa only [Function.comp_def, g, E.symm_apply_apply] using (E.symm.continuous.tendsto h).comp ht

/-- Any sequence of discounts approaching one admits a subsequence with
uniform convergence of the relative values and convergence of the gain.
The limiting bias retains the same Lipschitz constant. -/
theorem solution_subsequence (origin : B) (K : ℝ≥0)
    (d : ℕ → ℝ) (hd : ∀ n, 0 ≤ d n) (hl : ∀ n, d n < 1) (ht : Tendsto d atTop (𝓝 1))
    (hLip : ∀ n, LipschitzWith K (discounted M R (d n) (hd n) (hl n))) :
    ∃ (h : C(B, ℝ)) (g : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n ↦ relative M R origin (d (φ n)) (hd (φ n)) (hl (φ n))) atTop (𝓝 h) ∧
      Tendsto (fun n ↦ charge M R origin (d (φ n)) (hd (φ n)) (hl (φ n))) atTop (𝓝 g) ∧
      h origin = 0 ∧ LipschitzWith K h ∧ Solution M h g := by
  let f := fun n ↦ relative M R origin (d n) (hd n) (hl n)
  have hz : ∀ n, f n origin = 0 := fun n ↦ relative_origin M R origin _ _ _
  have hK : ∀ n, LipschitzWith K (f n) :=
    fun n ↦ relative_lipschitz M R origin _ _ _ K (hLip n)
  obtain ⟨h, φ, hφ, hu⟩ := centered_subsequence f origin K hz hK
  have hp (b : B) : Tendsto (fun n ↦ f (φ n) b) atTop (𝓝 (h b)) :=
    ((continuous_eval_const b).tendsto h).comp hu
  have h0 : h origin = 0 := tendsto_nhds_unique (hp origin) (by
    simp only [hz]
    exact tendsto_const_nhds)
  have hs := (ht.comp hφ.tendsto_atTop).smul hu
  rw [one_smul] at hs
  have hb (b : B) : Tendsto
      (fun n ↦ charge M R origin (d (φ n)) (hd (φ n)) (hl (φ n)) + f (φ n) b)
      atTop (𝓝 (best M h b)) := by
    simpa only [Function.comp_def, f, relative_equation] using
      ((continuous_best M R b).tendsto h).comp hs
  have hg : Tendsto (fun n ↦ charge M R origin (d (φ n)) (hd (φ n)) (hl (φ n)))
      atTop (𝓝 (best M h origin)) := by
    simpa only [hz, add_zero] using hb origin
  refine ⟨h, best M h origin, φ, hφ, hu, hg, h0, ?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    exact le_of_tendsto ((hp x).dist (hp y))
      (Eventually.of_forall fun n ↦ (hK (φ n)).dist_le_mul x y)
  · intro b
    have he := tendsto_nhds_unique (hb b) (hg.add (hp b))
    obtain ⟨a, ha, hmin⟩ := best_attained M R h b
    rw [← he, ha]
    exact ⟨a, rfl, hmin⟩

include R in
theorem exists_solution (origin : B) (K : ℝ≥0)
    (hLip : ∀ (d : ℝ) (hd : 0 ≤ d) (hl : d < 1),
      LipschitzWith K (value (reprice M d hd hl) (regular_reprice M R d hd hl))) :
    ∃ (h : C(B, ℝ)) (g : ℝ), h origin = 0 ∧ Solution M h g := by
  let d := fun n : ℕ ↦ (n : ℝ) / (n + 1)
  have hd : ∀ n, 0 ≤ d n := by intro n; unfold d; positivity
  have hl : ∀ n, d n < 1 := by
    intro n
    exact (div_lt_one (by positivity : (0 : ℝ) < n + 1)).mpr (by linarith)
  obtain ⟨h, g, _, _, _, _, hz, _, hs⟩ := solution_subsequence M R origin K d hd hl
    (tendsto_natCast_div_add_atTop 1) (fun n ↦ hLip (d n) (hd n) (hl n))
  exact ⟨h, g, hz, hs⟩

end

end FEPComposed.VanishingDiscount
