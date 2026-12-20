import SimplexReport

/-! One slot and m worlds. In world i only the ith report is worthwhile.
Every optimal lottery needs m distinct draws of positive probability. -/

open FEP.CapacityReport FEP.SimplexReport
open FEP.MixtureReport (regret mix)

namespace SimplexReportChecks
noncomputable section

variable {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]

def gain (w i : W) : ℝ := if i = w then 1 else 0

def uniform (W : Type*) [Fintype W] (_ : W) : ℝ := 1 / (Fintype.card W : ℝ)

omit [Nonempty W] in
private theorem unit_payoff (w : W) (q : W → ℝ) : payoff (gain w) q = q w := by
  simp [payoff, gain]

omit [DecidableEq W] in
private theorem mass : uniform W ∈ weights W := by
  have h : 0 < (Fintype.card W : ℝ) := by exact_mod_cast Fintype.card_pos
  constructor
  · intro
    unfold uniform
    positivity
  · simp [uniform, h.ne']

theorem optimal :
    Feasible 1 (uniform W) ∧
    Covers 1 gain (uniform W) (1 - 1 / (Fintype.card W : ℝ)) ∧
    IsLeast {r | ∃ q : W → ℝ, Feasible 1 q ∧ Covers 1 gain q r}
      (1 - 1 / (Fintype.card W : ℝ)) := by
  have h : 0 < (Fintype.card W : ℝ) := by exact_mod_cast Fintype.card_pos
  have hu (w : W) : Feasible 1 (choose {w}) := feasible_choose (by simp)
  have hb : blend (uniform W) (fun w => choose {w}) = uniform W := by
    funext i
    simp [blend, choose, uniform]
  have hf : Feasible 1 (uniform W) := hb ▸ feasible_blend mass hu
  have hc : Covers 1 gain (uniform W) (1 - 1 / (Fintype.card W : ℝ)) := by
    apply endpoints.mpr
    intro w x hx
    simp only [regret, unit_payoff, uniform]
    exact sub_le_sub_right (hx.hi w) _
  refine ⟨hf, hc, ⟨_, hf, hc⟩, ?_⟩
  rintro r ⟨q, hq, hr⟩
  have hl := lower hu mass (d := 1 / (Fintype.card W : ℝ)) (by positivity) hq hr
  simpa [guarantee, unit_payoff, choose, bound, gain, blend, uniform, h.ne'] using hl

omit [Nonempty W] in
theorem necessary {q : W → ℝ} {r : ℝ} (h : Covers 1 gain q r) (w : W) :
    1 - q w ≤ r := by
  have he := endpoints.mp h w _ (feasible_choose (s := {w}) (by simp))
  simpa [regret, unit_payoff, choose] using he

theorem unique {q : W → ℝ} (hq : Feasible 1 q)
    (h : Covers 1 gain q (1 - 1 / (Fintype.card W : ℝ))) : q = uniform W := by
  have hn (w : W) : 0 ≤ q w - uniform W w := by
    unfold uniform
    linarith [necessary h w]
  have he : ∑ w, (q w - uniform W w) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun w _ => hn w)
    rw [Finset.sum_sub_distrib, mass.2]
    simpa using sub_nonpos.mpr hq.budget
  funext w
  exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp
    he w (Finset.mem_univ w))

omit [Nonempty W] in
/-- Even counting only positive mass, a shorter list of feasible draws misses a world. -/
theorem insufficient {J : Type*} [Fintype J] (s : J → Finset W) (hs : ∀ j, (s j).card ≤ 1)
    (p : J → ℝ) (hp : p ∈ weights J) {r : ℝ}
    (h : Covers 1 gain (blend p fun j => choose (s j)) r)
    (hn : (Finset.univ.filter (fun j => 0 < p j)).card < Fintype.card W) : 1 ≤ r := by
  let T := Finset.univ.filter fun j => 0 < p j
  have ht : (T.biUnion s).card < (Finset.univ : Finset W).card := by
    calc
      _ ≤ ∑ j ∈ T, (s j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ T, 1 := Finset.sum_le_sum fun j _ => hs j
      _ < _ := by simpa [T] using hn
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card ht
  have zero : blend p (fun j => choose (s j)) w = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rcases (hp.1 j).eq_or_lt with hj | hj
    · exact mul_eq_zero_of_left hj.symm _
    · have hmiss : w ∉ s j :=
        fun he => hw (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hj⟩, he⟩)
      simp [choose, hmiss]
  simpa [zero] using necessary h w

theorem three :
    IsLeast {r | ∃ q : Fin 3 → ℝ, Feasible 1 q ∧ Covers 1 gain q r} (2 / 3) := by
  convert (optimal (W := Fin 3)).2.2 using 1
  norm_num

theorem two_insufficient {s t : Finset (Fin 3)} {p r : ℝ} (hs : s.card ≤ 1) (ht : t.card ≤ 1)
    (h : Covers 1 gain (mix p (choose s) (choose t)) r) : 1 ≤ r := by
  have hsize := Finset.card_union_le s t
  have hlt : (s ∪ t).card < (Finset.univ : Finset (Fin 3)).card := by
    simp
    omega
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp at hw
  simpa [mix, choose, hw.1, hw.2] using necessary h w

end
end SimplexReportChecks

#print axioms FEP.SimplexReport.single_weight
#print axioms FEP.SimplexReport.mean_le
#print axioms FEP.SimplexReport.payoff_blend
#print axioms FEP.SimplexReport.blend_payoff
#print axioms FEP.SimplexReport.feasible_blend
#print axioms FEP.SimplexReport.endpoints
#print axioms FEP.SimplexReport.upper
#print axioms FEP.SimplexReport.lower
#print axioms FEP.SimplexReport.gap
#print axioms FEP.SimplexReport.active
#print axioms FEP.SimplexReport.feasible_plan
#print axioms FEP.SimplexReport.certified
#print axioms FEP.SimplexReport.saddle
#print axioms FEP.SimplexReport.attainment
#print axioms FEP.SimplexReport.minimax
#print axioms SimplexReportChecks.optimal
#print axioms SimplexReportChecks.necessary
#print axioms SimplexReportChecks.unique
#print axioms SimplexReportChecks.insufficient
#print axioms SimplexReportChecks.three
#print axioms SimplexReportChecks.two_insufficient
