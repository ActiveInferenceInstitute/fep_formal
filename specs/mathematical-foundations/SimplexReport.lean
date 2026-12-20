import MixtureReport
import Mathlib.Topology.Sion
import Mathlib.Topology.Order.Compact

/-!
# Finite shared uncertainty with a hard report cap

The plan draws a *subset* before learning a common gain vector. The comparator
knows the vector. Evaluate expected regret, with the adversary unable to see the
draw. A saddle point of a finite matrix game supplies matching price certificates.
-/

namespace FEP.SimplexReport

open CapacityReport MixtureReport
noncomputable section

variable {I W J : Type*} [Fintype I] [Fintype W] [Fintype J]

/-- Probability vectors as a subset of the ambient real vector space. -/
def weights (W : Type*) [Fintype W] : Set (W → ℝ) := {z | (∀ w, 0 ≤ z w) ∧ ∑ w, z w = 1}

theorem single_weight [DecidableEq W] (w : W) : Pi.single w 1 ∈ weights W := by
  constructor
  · intro i
    simp [Pi.single_apply]
    split <;> norm_num
  · simp [Pi.single_apply]

private theorem convex_weights (W : Type*) [Fintype W] : Convex ℝ (weights W) := by
  intro x hx y hy a b ha hb hab
  constructor
  · exact fun w => add_nonneg (mul_nonneg ha (hx.1 w)) (mul_nonneg hb (hy.1 w))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]

private theorem compact_weights (W : Type*) [Fintype W] : IsCompact (weights W) := by
  have h : IsClosed (weights W) :=
    (isClosed_le (continuous_const (y := (0 : W → ℝ))) continuous_id).inter
      (isClosed_eq (show Continuous (fun z : W → ℝ => ∑ w, z w) by fun_prop)
        (continuous_const (y := 1)))
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : W → ℝ)) (b := 1)) h
  intro z hz
  exact ⟨hz.1, fun w => (Finset.single_le_sum (f := z) (fun v _ => hz.1 v)
    (Finset.mem_univ w)).trans_eq hz.2⟩

def blend (z : W → ℝ) (A : W → I → ℝ) (i : I) := ∑ w, z w * A w i

variable {k : ℕ} {A u : W → I → ℝ} {q : I → ℝ} {z : W → ℝ} {d r : ℝ}

def Covers (k : ℕ) (A : W → I → ℝ) (q : I → ℝ) (r : ℝ) :=
  ∀ z ∈ weights W, ∀ x, Feasible k x → regret (blend z A) q x ≤ r

theorem mean_le {f : W → ℝ} (hz : z ∈ weights W) (h : ∀ w, f w ≤ r) :
    ∑ w, z w * f w ≤ r := by
  calc
    _ ≤ ∑ w, z w * r := Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) (hz.1 w)
    _ = r := by rw [← Finset.sum_mul, hz.2, one_mul]

theorem payoff_blend (q : I → ℝ) (z : W → ℝ) (A : W → I → ℝ) :
    payoff (blend z A) q = ∑ w, z w * payoff (A w) q := by
  simp only [payoff, blend, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ => by ring

theorem blend_payoff (v : I → ℝ) (z : W → ℝ) (A : W → I → ℝ) :
    payoff v (blend z A) = ∑ w, z w * payoff v (A w) := by
  simp only [payoff, blend, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem feasible_blend (hz : z ∈ weights W) (hu : ∀ w, Feasible k (u w)) :
    Feasible k (blend z u) := by
  constructor
  · exact fun i => Finset.sum_nonneg fun w _ => mul_nonneg (hz.1 w) ((hu w).lo i)
  · exact fun i => mean_le hz fun w => (hu w).hi i
  · unfold blend
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    exact mean_le hz fun w => (hu w).budget

theorem endpoints :
    Covers k A q r ↔ ∀ w x, Feasible k x → regret (A w) q x ≤ r := by
  classical
  constructor
  · intro h w
    have he : blend (Pi.single w 1) A = A w := by
      funext i
      simp [blend, Pi.single_apply]
    simpa only [he] using h _ (single_weight w)
  · intro h z hz x hx
    unfold regret
    rw [payoff_blend, payoff_blend, ← Finset.sum_sub_distrib]
    simp only [← mul_sub]
    exact mean_le hz fun w => h w x hx

theorem upper {t : W → ℝ} (ht : ∀ w, 0 ≤ t w)
    (h : ∀ w, bound (A w) k (t w) - payoff (A w) q ≤ r) : Covers k A q r :=
  endpoints.mpr fun w _ hx => (sub_le_sub_right (weak (A w) hx (ht w)) _).trans (h w)

/-- Price the blended gain only once and the comparator separately in each world. -/
def guarantee (k : ℕ) (A u : W → I → ℝ) (z : W → ℝ) (d : ℝ) :=
  ∑ w, z w * payoff (A w) (u w) - bound (blend z A) k d

theorem lower (hu : ∀ w, Feasible k (u w)) (hz : z ∈ weights W) (hd : 0 ≤ d)
    (hq : Feasible k q) (hc : Covers k A q r) : guarantee k A u z d ≤ r := by
  unfold guarantee
  refine (sub_le_sub_left (weak _ hq hd) _).trans ?_
  rw [payoff_blend, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  exact mean_le hz fun w => endpoints.mp hc w _ (hu w)

/-- The entire certificate gap splits into a pricing error and world-specific slacks. -/
theorem gap (A u : W → I → ℝ) (q : I → ℝ) (k : ℕ) (r d : ℝ) (hz : z ∈ weights W) :
    r - guarantee k A u z d =
      (bound (blend z A) k d - payoff (blend z A) q) +
      ∑ w, z w * (r - regret (A w) q (u w)) := by
  simp only [guarantee, payoff_blend, regret, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hz.2, one_mul]
  ring

/-- Exact agreement forces a tight common price and equality in every world of positive mass. -/
theorem active (hu : ∀ w, Feasible k (u w)) (hz : z ∈ weights W) (hd : 0 ≤ d)
    (hq : Feasible k q) (hc : Covers k A q r) :
    r = guarantee k A u z d ↔
      payoff (blend z A) q = bound (blend z A) k d ∧
      ∀ w, 0 < z w → regret (A w) q (u w) = r := by
  have hm w := sub_nonneg.mpr (endpoints.mp hc w (u w) (hu w))
  have hs := fun w (_ : w ∈ Finset.univ) => mul_nonneg (hz.1 w) (hm w)
  rw [← sub_eq_zero, gap A u q k r d hz,
    add_eq_zero_iff_of_nonneg (sub_nonneg.mpr (weak _ hq hd)) (Finset.sum_nonneg hs),
    sub_eq_zero, Finset.sum_eq_zero_iff_of_nonneg hs]
  constructor
  · rintro ⟨hb, he⟩
    exact ⟨hb.symm, fun w hw =>
      (sub_eq_zero.mp ((mul_eq_zero.mp (he w (Finset.mem_univ _))).resolve_left hw.ne')).symm⟩
  · rintro ⟨hb, he⟩
    refine ⟨hb.symm, fun w _ => ?_⟩
    rcases (hz.1 w).eq_or_lt with hw | hw
    · exact mul_eq_zero_of_left hw.symm _
    · rw [he w hw, sub_self, mul_zero]

abbrev choices (I : Type*) (k : ℕ) := {s : Finset I // s.card ≤ k}

def plan (k : ℕ) (p : choices I k → ℝ) := blend p fun j => choose j.val

theorem feasible_plan {p : choices I k → ℝ} (hp : p ∈ weights (choices I k)) :
    Feasible k (plan k p) :=
  feasible_blend hp fun j => feasible_choose j.property

theorem certified {p : choices I k → ℝ} {t : W → ℝ}
    (hp : p ∈ weights (choices I k)) (hu : ∀ w, Feasible k (u w))
    (hz : z ∈ weights W) (hd : 0 ≤ d) (ht : ∀ w, 0 ≤ t w)
    (h : ∀ w, bound (A w) k (t w) - payoff (A w) (plan k p) ≤ guarantee k A u z d) :
    IsLeast {r | ∃ q, Feasible k q ∧ Covers k A q r} (guarantee k A u z d) := by
  refine ⟨⟨_, feasible_plan hp, upper ht h⟩, ?_⟩
  rintro _ ⟨q, hq, hc⟩
  exact lower hu hz hd hq hc

private def game (L : J → W → ℝ) (p : J → ℝ) (z : W → ℝ) :=
  ∑ j, p j * ∑ w, z w * L j w

private theorem reverse_game (L : J → W → ℝ) (p : J → ℝ) (z : W → ℝ) :
    game L p z = game (fun w j => L j w) z p := by
  simp only [game, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun j _ => by ring

private theorem affine (L : J → W → ℝ) (p q : J → ℝ) (a b : ℝ) (z : W → ℝ) :
    game L (a • p + b • q) z = a • game L p z + b • game L q z := by
  simp only [game, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, mul_assoc]

/-- A single row lottery and a single column lottery give all pure-strategy inequalities. -/
theorem saddle [Nonempty J] [Nonempty W] (L : J → W → ℝ) :
    ∃ p ∈ weights J, ∃ z ∈ weights W,
      ∀ j w, ∑ i, p i * L i w ≤ ∑ v, z v * L j v := by
  classical
  have hp : (weights J).Nonempty := ⟨_, single_weight (Classical.arbitrary J)⟩
  have hz : (weights W).Nonempty := ⟨_, single_weight (Classical.arbitrary W)⟩
  have cs : ∀ z, Continuous (fun p => game L p z) := by intro; unfold game; fun_prop
  have ct : ∀ p, Continuous (game L p) := by intro; unfold game; fun_prop
  obtain ⟨p, h₁, z, h₂, h⟩ := Sion.exists_isSaddlePointOn (f := game L) hp
    (convex_weights J) (compact_weights J)
    (fun z _ => (cs z).continuousOn.lowerSemicontinuousOn)
    (fun z _ => ConvexOn.quasiconvexOn ⟨convex_weights J,
      fun x _ y _ a b _ _ _ => (affine L x y a b z).le⟩)
    (convex_weights W) hz (compact_weights W)
    (fun p _ => (ct p).continuousOn.upperSemicontinuousOn)
    (fun p _ => ConcaveOn.quasiconcaveOn ⟨convex_weights W, by
      intro x _ y _ a b _ _ _
      dsimp only
      rw [reverse_game L, reverse_game L, reverse_game L, affine]⟩)
  refine ⟨p, h₁, z, h₂, fun j w => ?_⟩
  simpa [game, Pi.single_apply] using h _ (single_weight j) _ (single_weight w)

/-- For every nonempty finite family, exact matching witnesses exist, even for signed gains,
an empty offer type, or a cap outside the range of offer counts. -/
theorem attainment [Nonempty W] (A : W → I → ℝ) (k : ℕ) :
    ∃ p ∈ weights (choices I k), ∃ z ∈ weights W, ∃ u : W → choices I k,
    ∃ d : ℝ, 0 ≤ d ∧ ∃ t : W → ℝ, (∀ w, 0 ≤ t w) ∧
      ∀ w, bound (A w) k (t w) - payoff (A w) (plan k p) ≤
        guarantee k A (fun v => choose (u v).val) z d := by
  let : Nonempty (choices I k) := ⟨⟨∅, by simp⟩⟩
  choose u t hu ht he using fun w => CapacityReport.attainment (A w) k
  let L (j : choices I k) (w : W) := regret (A w) (choose j.val) (choose (u w))
  obtain ⟨p, hp, z, hz, hs⟩ := saddle L
  obtain ⟨x, d, hx, hd, ex⟩ := CapacityReport.attainment (blend z A) k
  refine ⟨p, hp, z, hz, fun w => ⟨u w, hu w⟩, d, hd, t, ht, fun w => ?_⟩
  calc
    _ = ∑ j, p j * L j w := by
      rw [← he w]
      simp only [plan, blend_payoff, L, regret, mul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hp.2, one_mul]
    _ ≤ ∑ v, z v * L ⟨x, hx⟩ v := hs ⟨x, hx⟩ w
    _ = _ := by
      rw [guarantee, ← ex, payoff_blend]
      simp only [L, regret, mul_sub, Finset.sum_sub_distrib]

/-- An optimal hard-cap lottery remains optimal against every fractional plan. -/
theorem minimax [Nonempty W] (A : W → I → ℝ) (k : ℕ) :
    ∃ p ∈ weights (choices I k), ∃ r, Covers k A (plan k p) r ∧
      IsLeast {b | ∃ q, Feasible k q ∧ Covers k A q b} r := by
  obtain ⟨p, hp, z, hz, u, d, hd, t, ht, h⟩ := attainment A k
  exact ⟨p, hp, _, upper ht h, certified hp (fun w => feasible_choose (u w).property) hz hd ht h⟩

end
end FEP.SimplexReport
