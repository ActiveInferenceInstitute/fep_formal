module
public import FepSketches.compositions.portfolio_impact
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# Optimal rebalancing with a common risk factor

The decision is a real vector of new holdings. Expected external moves
are linear in the holdings. Risk, proportional fees and quadratic slippage
are assessed separately. A supporting inequality keeps the nonsmooth
fee term intact. It certifies global optimality on any feasible set and
is necessary on convex sets, including position boxes.
-/

namespace FEPComposed.PortfolioChoice

open FEPComposed.PortfolioImpact Finset
open scoped NNReal

noncomputable section

variable {I : Type} [Fintype I]

def objective (risk : I → ℝ≥0) (riskLoad : I → ℝ) (fee slip : I → ℝ≥0)
    (μ old q : I → ℝ) : ℝ :=
  ((∑ i, (risk i : ℝ) * (q i)^2) + (factor riskLoad q)^2) +
    friction fee slip old q - ∑ i, q i * μ i

variable (risk : I → ℝ≥0) (riskLoad : I → ℝ) (fee slip : I → ℝ≥0) (μ old : I → ℝ)

def curvature (d : I → ℝ) : ℝ :=
  (∑ i, ((risk i : ℝ) + slip i) * (d i)^2) + (factor riskLoad d)^2

def gradient (q : I → ℝ) (i : I) : ℝ :=
  2 * (risk i : ℝ) * q i + 2 * riskLoad i * factor riskLoad q +
    2 * (slip i : ℝ) * (q i - old i) - μ i

def variation (q r : I → ℝ) : ℝ :=
  ∑ i, (gradient risk riskLoad slip μ old q i * (r i - q i) +
    fee i * (|r i - old i| - |q i - old i|))

def Certified (A : Set (I → ℝ)) (q : I → ℝ) : Prop :=
  q ∈ A ∧ ∀ r ∈ A, 0 ≤ variation risk riskLoad fee slip μ old q r

theorem continuous_objective : Continuous (objective risk riskLoad fee slip μ old) := by
  unfold objective friction factor
  fun_prop

theorem curvature_nonneg (d : I → ℝ) : 0 ≤ curvature risk riskLoad slip d :=
  add_nonneg (sum_nonneg fun i _ ↦ mul_nonneg
    (add_nonneg (risk i).coe_nonneg (slip i).coe_nonneg) (sq_nonneg _)) (sq_nonneg _)

theorem curvature_pos (hp : ∀ i, 0 < (risk i : ℝ) + slip i) (d : I → ℝ) (hd : d ≠ 0) :
    0 < curvature risk riskLoad slip d := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hd
  apply add_pos_of_pos_of_nonneg _ (sq_nonneg _)
  exact (mul_pos (hp i) (sq_pos_of_ne_zero hi)).trans_le
    (single_le_sum (fun j _ ↦ mul_nonneg (hp j).le (sq_nonneg _)) (mem_univ i))

theorem expansion (q r : I → ℝ) :
    objective risk riskLoad fee slip μ old r - objective risk riskLoad fee slip μ old q =
      curvature risk riskLoad slip (r-q) + variation risk riskLoad fee slip μ old q r := by
  have h : (∑ i, ((risk i : ℝ) * (r i)^2 + ((fee i : ℝ) * |r i - old i| +
        (slip i : ℝ) * (r i - old i)^2) - r i * μ i -
        ((risk i : ℝ) * (q i)^2 + ((fee i : ℝ) * |q i - old i| +
        (slip i : ℝ) * (q i - old i)^2) - q i * μ i) +
        2 * factor riskLoad q * (riskLoad i * (r i - q i)))) =
      (∑ i, ((risk i : ℝ) + slip i) * (r i - q i)^2) +
        variation risk riskLoad fee slip μ old q r := by
    rw [variation, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold gradient
    ring
  simp only [sum_add_distrib, sum_sub_distrib] at h
  rw [← Finset.mul_sum, show (∑ i, riskLoad i * (r i - q i)) =
      factor riskLoad r - factor riskLoad q from factor_sub riskLoad q r] at h
  simp only [objective, friction, curvature, factor_sub, Pi.sub_apply, sum_add_distrib]
  linarith only [h]

variable {A : Set (I → ℝ)} {q : I → ℝ}
  (H : Certified risk riskLoad fee slip μ old A q)

include H in
theorem strong_gap (r : I → ℝ) (hr : r ∈ A) :
    curvature risk riskLoad slip (r-q) ≤
      objective risk riskLoad fee slip μ old r - objective risk riskLoad fee slip μ old q := by
  rw [expansion]
  exact le_add_of_nonneg_right (H.2 r hr)

include H in
theorem minimum (r : I → ℝ) (hr : r ∈ A) :
    objective risk riskLoad fee slip μ old q ≤ objective risk riskLoad fee slip μ old r :=
  sub_nonneg.mp ((curvature_nonneg _ _ _ _).trans
    (strong_gap risk riskLoad fee slip μ old H r hr))

include H in
theorem unique (hp : ∀ i, 0 < (risk i : ℝ) + slip i) (r : I → ℝ) (hr : r ∈ A) :
    objective risk riskLoad fee slip μ old r = objective risk riskLoad fee slip μ old q ↔
      r = q := by
  refine ⟨fun he ↦ ?_, by rintro rfl; rfl⟩
  by_contra hn
  exact (sub_pos.mp ((curvature_pos risk riskLoad slip hp _ (sub_ne_zero.mpr hn)).trans_le
    (strong_gap risk riskLoad fee slip μ old H r hr))).ne' he

def segment (q r : I → ℝ) (t : ℝ) := (1-t) • q + t • r

omit [Fintype I] in
theorem segment_sub (q r : I → ℝ) (t : ℝ) : segment q r t - q = t • (r-q) := by
  funext i
  simp only [segment, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  ring

theorem curvature_smul (d : I → ℝ) (t : ℝ) :
    curvature risk riskLoad slip (t • d) = t^2 * curvature risk riskLoad slip d := by
  have he : factor riskLoad (t • d) = t * factor riskLoad d := by
    simp only [factor, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  rw [curvature, he, curvature, mul_add, mul_pow, Finset.mul_sum]
  apply congrArg (· + _)
  exact sum_congr rfl fun i _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

omit [Fintype I] in
theorem segment_abs (q r : I → ℝ) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (i : I) :
    |segment q r t i - old i| ≤ (1-t)*|q i - old i| + t*|r i - old i| := by
  have he : segment q r t i - old i = (1-t)*(q i - old i) + t*(r i - old i) := by
    simp only [segment, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [he]
  apply (abs_add_le _ _).trans_eq
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]

theorem variation_segment (q r : I → ℝ) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    variation risk riskLoad fee slip μ old q (segment q r t) ≤
      t * variation risk riskLoad fee slip μ old q r := by
  rw [variation, variation, Finset.mul_sum]
  apply sum_le_sum
  intro i _
  have he : segment q r t i - q i = t * (r i - q i) := congrFun (segment_sub q r t) i
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left (segment_abs old q r t ht i) (fee i).coe_nonneg]

/-- A negative variation would give a strictly better point at a small
positive distance along the feasible segment. -/
theorem necessary (hA : Convex ℝ A) (hq : q ∈ A)
    (hm : ∀ r ∈ A, objective risk riskLoad fee slip μ old q ≤
      objective risk riskLoad fee slip μ old r) :
    Certified risk riskLoad fee slip μ old A q := by
  refine ⟨hq, fun r hr ↦ ?_⟩
  by_contra! hv
  let v := variation risk riskLoad fee slip μ old q r
  let c := curvature risk riskLoad slip (r-q)
  have hc : 0 ≤ c := curvature_nonneg _ _ _ _
  have hd : 0 < 1+c-v := by change v < 0 at hv; linarith
  let t := -v / (1+c-v)
  have hp : 0 < t := div_pos (neg_pos.mpr hv) hd
  have ht : t ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hh : segment q r t ∈ A := hA hq hr (sub_nonneg.mpr ht) hp.le (by ring)
  have hl := sub_nonneg.mpr (hm _ hh)
  rw [expansion, segment_sub, curvature_smul] at hl
  have hu := hl.trans (add_le_add le_rfl
    (variation_segment risk riskLoad fee slip μ old q r t ⟨hp.le,ht⟩))
  have hn : t*c + v < 0 := by
    suffices ht : t*c < -v by linarith only [ht]
    unfold t
    rw [div_mul_eq_mul_div, div_lt_iff₀ hd]
    change v < 0 at hv
    nlinarith only [hv, sq_nonneg v]
  change 0 ≤ t^2*c + t*v at hu
  linarith only [hu, mul_neg_of_pos_of_neg hp hn]

theorem exists_compact (hA : Convex ℝ A) (hc : IsCompact A) (hn : A.Nonempty) :
    ∃ q, Certified risk riskLoad fee slip μ old A q := by
  obtain ⟨q,hq,hm⟩ := hc.exists_isMinOn hn
    (continuous_objective risk riskLoad fee slip μ old).continuousOn
  exact ⟨q, necessary risk riskLoad fee slip μ old hA hq (fun _ hr ↦ hm hr)⟩

theorem exists_box (lo hi : I → ℝ) (h : lo ≤ hi) :
    ∃ q, Certified risk riskLoad fee slip μ old (Set.Icc lo hi) q :=
  exists_compact risk riskLoad fee slip μ old (convex_Icc _ _) isCompact_Icc
    ⟨lo, le_rfl, h⟩

/-- A fee support vector has magnitude at most the fee and reaches the
appropriate endpoint on every nonzero trade. Any supporting normal of
the feasible set may cancel the remaining marginal cost. -/
theorem support (hq : q ∈ A) (s : I → ℝ)
    (hb : ∀ i, |s i| ≤ fee i)
    (he : ∀ i, s i * (q i - old i) = fee i * |q i - old i|)
    (hn : ∀ r ∈ A, 0 ≤ ∑ i, (gradient risk riskLoad slip μ old q i + s i) * (r i - q i)) :
    Certified risk riskLoad fee slip μ old A q := by
  refine ⟨hq, fun r hr ↦ (hn r hr).trans ?_⟩
  apply sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_right (hb i) (abs_nonneg (r i - old i))
  rw [← abs_mul] at h
  linarith only [he i, (le_abs_self _).trans h]

theorem box_support (lo hi : I → ℝ) (hq : q ∈ Set.Icc lo hi) (s : I → ℝ)
    (hb : ∀ i, |s i| ≤ fee i)
    (he : ∀ i, s i * (q i - old i) = fee i * |q i - old i|)
    (hn : ∀ i, let g := gradient risk riskLoad slip μ old q i + s i
      g = 0 ∨ (q i = lo i ∧ 0 ≤ g) ∨ (q i = hi i ∧ g ≤ 0)) :
    Certified risk riskLoad fee slip μ old (Set.Icc lo hi) q := by
  apply support risk riskLoad fee slip μ old hq s hb he
  intro r hr
  apply sum_nonneg
  intro i _
  rcases hn i with h | ⟨h,hg⟩ | ⟨h,hg⟩
  · rw [h, zero_mul]
  · exact mul_nonneg hg (sub_nonneg.mpr (h.trans_le (hr.1 i)))
  exact mul_nonneg_of_nonpos_of_nonpos hg (sub_nonpos.mpr ((hr.2 i).trans_eq h.symm))

/-- Expected return in excess of the marginal risk of the existing
holdings. Slippage has no first-order effect at zero trade. -/
def edge (i : I) : ℝ :=
  μ i - 2 * (risk i : ℝ) * old i - 2 * riskLoad i * factor riskLoad old

theorem no_trade (ho : old ∈ A) (hb : ∀ i, |edge risk riskLoad μ old i| ≤ fee i) :
    Certified risk riskLoad fee slip μ old A old := by
  apply support risk riskLoad fee slip μ old ho (edge risk riskLoad μ old) hb
  · intro i
    simp
  intro r _
  apply sum_nonneg
  intro i _
  have he : gradient risk riskLoad slip μ old old i + edge risk riskLoad μ old i = 0 := by
    unfold gradient edge
    ring
  rw [he, zero_mul]

theorem variation_axis (i : I) (z : ℝ) :
    ∃ r, variation risk riskLoad fee slip μ old old r =
      -(edge risk riskLoad μ old i) * z + fee i * |z| := by
  classical
  let r := fun j ↦ if j = i then old i + z else old j
  refine ⟨r, ?_⟩
  rw [variation, sum_eq_single i]
  · simp only [r, ↓reduceIte, add_sub_cancel_left, sub_self, abs_zero, sub_zero]
    unfold gradient edge
    ring
  · intro j _ hji
    simp [r, hji]
  intro h
  exact False.elim (h (mem_univ _))

/-- With unrestricted positions the fee band is necessary as well as
sufficient. The weak inequalities include both boundaries. -/
theorem no_trade_iff :
    (∀ r, objective risk riskLoad fee slip μ old old ≤
      objective risk riskLoad fee slip μ old r) ↔
      ∀ i, |edge risk riskLoad μ old i| ≤ fee i := by
  constructor
  · intro hm i
    have hc := necessary risk riskLoad fee slip μ old convex_univ (Set.mem_univ old)
      (fun r _ ↦ hm r)
    have h (z : ℝ) : 0 ≤ -(edge risk riskLoad μ old i)*z + fee i*|z| := by
      obtain ⟨r,hr⟩ := variation_axis risk riskLoad fee slip μ old i z
      exact (hc.2 r (Set.mem_univ r)).trans_eq hr
    have hp := h 1
    have hn := h (-1)
    rw [abs_one] at hp
    rw [abs_neg, abs_one] at hn
    exact abs_le.mpr (by constructor <;> linarith only [hp, hn])
  intro hb r
  exact minimum risk riskLoad fee slip μ old
    (no_trade risk riskLoad fee slip μ old (Set.mem_univ old) hb) r (Set.mem_univ r)

theorem curvature_symm (q r : I → ℝ) :
    curvature risk riskLoad slip (q-r) = curvature risk riskLoad slip (r-q) := by
  have h := curvature_smul risk riskLoad slip (r-q) (-1)
  simpa only [neg_one_smul, neg_sub, neg_sq, one_pow, one_mul] using h

variable (ν : I → ℝ) {r : I → ℝ}
  (G : Certified risk riskLoad fee slip ν old A r)

include G in
/-- A portfolio certified for forecast `ν` is evaluated against any
feasible comparator `q` under the reference forecast `μ`. -/
theorem forecast_gap (hq : q ∈ A) :
    objective risk riskLoad fee slip μ old r - objective risk riskLoad fee slip μ old q +
      curvature risk riskLoad slip (r-q) ≤ ∑ i, (r i - q i) * (ν i - μ i) := by
  have hg := strong_gap risk riskLoad fee slip ν old G q hq
  rw [curvature_symm] at hg
  simp only [objective, sub_mul, mul_sub, sum_sub_distrib] at hg ⊢
  linarith only [hg]

include H G in
theorem comparison :
    2 * curvature risk riskLoad slip (r-q) ≤ ∑ i, (r i - q i) * (ν i - μ i) := by
  linarith only [forecast_gap risk riskLoad fee slip μ old ν G H.1,
    strong_gap risk riskLoad fee slip μ old H r G.1]

theorem quadratic_bound (a d e : ℝ) (ha : 0 < a) : d*e ≤ e^2/(4*a) + a*d^2 := by
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity : 0 < 4*a)]
  linarith only [sq_nonneg (2*a*d-e)]

include G in
/-- The fee and factor terms need no smoothness estimates in this bound.
The denominator uses both diagonal risk and execution slippage. -/
theorem forecast_regret (hp : ∀ i, 0 < (risk i : ℝ) + slip i) (hq : q ∈ A) :
    objective risk riskLoad fee slip μ old r - objective risk riskLoad fee slip μ old q ≤
      ∑ i, (ν i - μ i)^2 / (4*((risk i : ℝ) + slip i)) := by
  have h := (forecast_gap risk riskLoad fee slip μ old ν G hq).trans
    (sum_le_sum (fun i _ ↦ quadratic_bound _ (r i - q i) (ν i - μ i) (hp i)))
  rw [sum_add_distrib, curvature] at h
  simp only [Pi.sub_apply] at h
  linarith only [h, sq_nonneg (factor riskLoad (r-q))]

/-- Positivity of diagonal risk plus slippage suffices even with no
position limits. The proof bounds the objective's sublevels in a box
centered at the current holdings. -/
theorem compact_sublevel (hp : ∀ i, 0 < (risk i : ℝ) + slip i) (c : ℝ) :
    IsCompact {r | objective risk riskLoad fee slip μ old r ≤ c} := by
  let a := fun i ↦ ((risk i : ℝ) + slip i)/2
  have ha (i : I) : 0 < a i := half_pos (hp i)
  let g := gradient risk riskLoad slip μ old old
  let k := fun i ↦ (-g i)^2/(4*a i)
  let M := c - objective risk riskLoad fee slip μ old old + ∑ i, k i
  let R := fun i ↦ Real.sqrt (M / a i)
  refine IsCompact.of_isClosed_subset (s := Set.Icc (old-R) (old+R)) isCompact_Icc
    (isClosed_le (continuous_objective risk riskLoad fee slip μ old) continuous_const) ?_
  intro r hr
  have hb : (∑ i, a i * (r i - old i)^2) ≤ M := by
    have h : (∑ i, a i * (r i - old i)^2) ≤
        (∑ i, ((risk i : ℝ) + slip i) * (r i - old i)^2) +
        variation risk riskLoad fee slip μ old old r + ∑ i, k i := by
      rw [variation, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_le_sum
      intro i _
      have hy := quadratic_bound _ (r i - old i) (-g i) (ha i)
      rw [sub_self, abs_zero, sub_zero]
      unfold k a g at *
      linarith only [hy, mul_nonneg (fee i).coe_nonneg (abs_nonneg (r i - old i))]
    have he := expansion risk riskLoad fee slip μ old old r
    simp only [curvature, Pi.sub_apply] at he
    change objective risk riskLoad fee slip μ old r ≤ c at hr
    unfold M
    linarith only [hr, h, he, sq_nonneg (factor riskLoad (r-old))]
  have bound (i : I) : |r i - old i| ≤ R i := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs, le_div_iff₀ (ha i), mul_comm]
    exact (single_le_sum (fun j _ ↦ mul_nonneg (ha j).le (sq_nonneg (r j - old j))) (mem_univ i)).trans hb
  exact ⟨fun i ↦ by change old i - R i ≤ r i; linarith only [(abs_le.mp (bound i)).1],
    fun i ↦ by change r i ≤ old i + R i; linarith only [(abs_le.mp (bound i)).2]⟩

theorem exists_closed (hp : ∀ i, 0 < (risk i : ℝ) + slip i)
    (hA : Convex ℝ A) (hc : IsClosed A) (hn : A.Nonempty) :
    ∃ q, Certified risk riskLoad fee slip μ old A q := by
  obtain ⟨b,hb⟩ := hn
  let J := objective risk riskLoad fee slip μ old
  have he := (compact_sublevel risk riskLoad fee slip μ old hp (J b)).inter_right hc
  obtain ⟨q,hq,hm⟩ := he.exists_isMinOn ⟨b,show J b ≤ J b from le_rfl,hb⟩
    (continuous_objective risk riskLoad fee slip μ old).continuousOn
  refine ⟨q, necessary risk riskLoad fee slip μ old hA hq.2 (fun r hr ↦ ?_)⟩
  rcases le_total (J r) (J b) with h|h
  · exact hm ⟨h,hr⟩
  exact le_trans (show J q ≤ J b from hq.1) h

theorem exists_unrestricted (hp : ∀ i, 0 < (risk i : ℝ) + slip i) :
    ∃ q, Certified risk riskLoad fee slip μ old Set.univ q :=
  exists_closed risk riskLoad fee slip μ old hp convex_univ isClosed_univ Set.univ_nonempty

end

end FEPComposed.PortfolioChoice
