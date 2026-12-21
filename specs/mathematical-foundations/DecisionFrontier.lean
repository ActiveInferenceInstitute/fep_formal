import DecisionCertificates

/-!
# All budgets for binary decision design

Each comparison must clear the requested absolute margin on every row,
even rows outside the pair it is chosen to separate. This is what makes
the pairwise threshold sufficient for a menu of at most m - 1 tests.
-/

namespace FEP.DecisionFrontier
open DecisionCertificates
noncomputable section

variable {X Y I : Type*} [Fintype X] {P Q : Y → X → ℝ} {b c ε : ℝ} {k : ℕ}

/-- Repeated identical tests can be dropped. -/
def AtBudget (P : Y → X → ℝ) (k : ℕ) (b : ℝ) : Prop :=
  ∃ S : Finset (X → ℝ), S.card ≤ k ∧ Achieves P (fun a : ↥S => a.val) b

def PairwiseAt (P : Y → X → ℝ) (b : ℝ) : Prop :=
  ∀ y z, y ≠ z → ∃ a, Box a ∧ (∀ u, b ≤ |score P a u|) ∧
    score P a y * score P a z < 0

theorem of_menu [Fintype I] {A : I → X → ℝ} (ha : Achieves P A b)
    (hi : Fintype.card I ≤ k) : AtBudget P k b := by
  classical
  let S := Finset.univ.image A
  have he (a : ↥S) : ∃ i, A i = a.val := by
    obtain ⟨i, _, ei⟩ := Finset.mem_image.mp a.property
    exact ⟨i, ei⟩
  refine ⟨S, Finset.card_image_le.trans (by simpa using hi), ?_, ?_, ?_⟩
  · intro a
    obtain ⟨i, hi⟩ := he a
    simpa only [hi] using ha.1 i
  · intro y z hne
    obtain ⟨i, hi⟩ := ha.2.1 y z hne
    exact ⟨⟨A i, Finset.mem_image_of_mem A (Finset.mem_univ i)⟩, hi⟩
  · intro a y
    obtain ⟨i, hi⟩ := he a
    simpa only [hi] using ha.2.2 i y

theorem pairwise_necessary (ha : AtBudget P k b) : PairwiseAt P b := by
  obtain ⟨S, _, h⟩ := ha
  intro y z hne
  obtain ⟨a, hi⟩ := h.2.1 y z hne
  exact ⟨a.val, h.1 a, h.2.2 a, hi⟩

/-- Split the current subset, retaining global margin constraints in both
recursive calls. Every positive-margin test makes a strict bipartition. -/
theorem split_at_margin (hb : 0 < b) (hp : PairwiseAt P b) (s : Finset Y) :
    ∃ S : Finset (X → ℝ), S.card ≤ s.card - 1 ∧
      (∀ a ∈ S, Box a ∧ ∀ u, b ≤ |score P a u|) ∧
      ∀ y ∈ s, ∀ z ∈ s, y ≠ z → ∃ a ∈ S, score P a y * score P a z < 0 := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases many : 1 < s.card
    case neg =>
      exact ⟨∅, Nat.zero_le _, by simp, fun y hy z hz h =>
        False.elim (many (Finset.one_lt_card.mpr ⟨y, hy, z, hz, h⟩))⟩
    obtain ⟨y, hy, z, hz, hne⟩ := Finset.one_lt_card.mp many
    obtain ⟨a, ha, hgap, hab⟩ := hp y z hne
    let pos := fun u => 0 < score P a u
    let L := s.filter pos
    let R := s.filter fun u => ¬ pos u
    obtain ⟨l, hl, hpos, r, hr, hneg⟩ :
        ∃ l ∈ s, pos l ∧ ∃ r ∈ s, ¬ pos r := by
      rcases mul_neg_iff.mp hab with h | h
      · exact ⟨y, hy, h.1, z, hz, h.2.not_gt⟩
      · exact ⟨z, hz, h.2, y, hy, h.1.not_gt⟩
    have neg (u : Y) (h : ¬ pos u) : score P a u < 0 :=
      lt_of_le_of_ne (le_of_not_gt h) (abs_pos.mp (hb.trans_le (hgap u)))
    obtain ⟨A, ca, ga, sa⟩ := ih L ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
      ⟨r, hr, fun h => hneg (Finset.mem_filter.mp h).2⟩)
    obtain ⟨B, cb, gb, sb⟩ := ih R ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
      ⟨l, hl, fun h => (Finset.mem_filter.mp h).2 hpos⟩)
    refine ⟨insert a (A ∪ B), ?_, ?_, ?_⟩
    · have lc := Finset.card_pos.mpr (show L.Nonempty from ⟨l, Finset.mem_filter.mpr ⟨hl,hpos⟩⟩)
      have rc := Finset.card_pos.mpr (show R.Nonempty from ⟨r, Finset.mem_filter.mpr ⟨hr,hneg⟩⟩)
      have total : L.card + R.card = s.card := Finset.card_filter_add_card_filter_not pos
      have ci := Finset.card_insert_le a (A ∪ B)
      have cu := Finset.card_union_le A B
      omega
    · intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact ⟨ha, hgap⟩
      exact (Finset.mem_union.mp hd).elim (ga d) (gb d)
    · intro i hi j hj h
      by_cases pi : pos i <;> by_cases pj : pos j
      · obtain ⟨d, hd, cut⟩ := sa i (Finset.mem_filter.mpr ⟨hi,pi⟩)
          j (Finset.mem_filter.mpr ⟨hj,pj⟩) h
        exact ⟨d, Finset.mem_insert_of_mem (Finset.mem_union_left _ hd), cut⟩
      · exact ⟨a, Finset.mem_insert_self _ _, mul_neg_of_pos_of_neg pi (neg j pj)⟩
      · exact ⟨a, Finset.mem_insert_self _ _, mul_neg_of_neg_of_pos (neg i pi) pj⟩
      · obtain ⟨d, hd, cut⟩ := sb i (Finset.mem_filter.mpr ⟨hi,pi⟩)
          j (Finset.mem_filter.mpr ⟨hj,pj⟩) h
        exact ⟨d, Finset.mem_insert_of_mem (Finset.mem_union_right _ hd), cut⟩

/-- Beyond m-1, increasing the budget cannot make any new positive
margin attainable. All comparisons and input rows may be real. -/
theorem saturation [Fintype Y] (hb : 0 < b) (hk : Fintype.card Y - 1 ≤ k) :
    AtBudget P k b ↔ PairwiseAt P b := by
  refine ⟨pairwise_necessary, fun hp => ?_⟩
  obtain ⟨S, hs, good, cuts⟩ := split_at_margin hb hp Finset.univ
  refine ⟨S, hs.trans (by simpa using hk), fun a => (good a.val a.property).1, ?_,
    fun a => (good a.val a.property).2⟩
  intro y z h
  obtain ⟨a, ha, hi⟩ := cuts y (Finset.mem_univ _) z (Finset.mem_univ _) h
  exact ⟨⟨a, ha⟩, hi⟩

/-- Zero represents infeasibility at every positive margin. With fewer
than two rows the empty menu satisfies every threshold, so no such
finite boundary exists. -/
def Boundary (P : Y → X → ℝ) (k : ℕ) (b : ℝ) : Prop :=
  0 ≤ b ∧ (0 < b → AtBudget P k b) ∧ ∀ r, AtBudget P k r → r ≤ b

theorem hard_pair [Fintype Y] (hb : 0 < b) (hp : PairwiseAt P b)
    {y z : Y} (hyz : y ≠ z)
    (ho : ∀ a, Box a → score P a y * score P a z < 0 → ∃ u, |score P a u| ≤ b)
    (hk : Fintype.card Y - 1 ≤ k) : Boundary P k b := by
  refine ⟨hb.le, fun _ => (saturation hb hk).mpr hp, ?_⟩
  intro r hr
  obtain ⟨a, ha, hgap, hcut⟩ := pairwise_necessary hr y z hyz
  obtain ⟨u, hu⟩ := ho a ha hcut
  exact (hgap u).trans hu

theorem transfer (ha : AtBudget P k b) (hε : ε < b)
    (hq : ∀ y, (∑ x, |P y x - Q y x|) ≤ ε) : AtBudget Q k (b - ε) := by
  obtain ⟨S, hs, good⟩ := ha
  refine ⟨S, hs, coverage (fun a y => bit P a.val y) (sub_pos.mpr hε) ?_ ?_⟩
  · intro a
    apply perturb _ hq
    refine ⟨good.1 a, ?_⟩
    intro y
    rw [signed_abs]
    exact good.2.2 a y
  · intro y z h
    by_contra! he
    exact h (codes_injective good.2.1 (funext he))

/-- The entire budget curve, extended by zero on impossible budgets,
is 1-Lipschitz under aligned row perturbations. -/
theorem boundary_lipschitz (hp : Boundary P k b) (hq : Boundary Q k c)
    (he : 0 ≤ ε) (hd : ∀ y, (∑ x, |P y x - Q y x|) ≤ ε) : |b - c| ≤ ε := by
  rw [abs_sub_le_iff]
  constructor
  · by_cases h : ε < b
    · linarith [hq.2.2 _ (transfer (hp.2.1 (he.trans_lt h)) h hd)]
    · linarith [hq.1]
  · by_cases h : ε < c
    · have hd' : ∀ y, (∑ x, |Q y x - P y x|) ≤ ε := by
        simpa only [abs_sub_comm] using hd
      linarith [hp.2.2 _ (transfer (hq.2.1 (he.trans_lt h)) h hd')]
    · linarith [hp.1]

/-- The minimum cardinality and all lower infeasible budgets. -/
theorem minimum_boundary {X Y I : Type} [Fintype X] [Fintype I]
    {P : Y → X → ℝ} {A : I → X → ℝ} (ho : Optimal P A b) (hb : 0 < b)
    (hk : k ≤ Fintype.card I) :
    Boundary P k (if k < Fintype.card I then 0 else b) := by
  split
  next h =>
    refine ⟨le_rfl, fun hp => False.elim (lt_irrefl _ hp), ?_⟩
    rintro r ⟨S, hs, ha⟩
    have hi := (ho.2 (↥S) _ ha.2.1).1
    rw [Fintype.card_coe] at hi
    exact False.elim (h.not_ge (hi.trans hs))
  next h =>
    refine ⟨hb.le, fun _ => of_menu ho.1 (le_of_not_gt h), ?_⟩
    rintro r ⟨S, hs, ha⟩
    obtain ⟨i, y, hy⟩ := (ho.2 (↥S) _ ha.2.1).2 (by simpa using hs.trans hk) ha.1
    exact (ha.2.2 i y).trans hy

/-- A universal upper bound establishes the entire final plateau. -/
theorem plateau {X Y I : Type} [Fintype X] [Fintype I]
    {P : Y → X → ℝ} {A : I → X → ℝ} (ho : BestMargin P A b) (hb : 0 < b)
    (hk : Fintype.card I ≤ k) : Boundary P k b := by
  refine ⟨hb.le, fun _ => of_menu ho.1 hk, ?_⟩
  rintro r ⟨S, _, ha⟩
  obtain ⟨i, y, hy⟩ := ho.2 (↥S) _ ha.2.1 ha.1
  exact (ha.2.2 i y).trans hy

/-- Directly bound every separator of square rows 1 and 3, accounting
for its scores on the other two rows. -/
theorem square_best : BestMargin squarePoints squareMenu (1/6) := by
  apply best_of_pair square_optimal.1 (show (1 : Fin 4) ≠ 3 by decide)
  intro s hs ht a ha
  by_contra! h
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  have ha₀ := abs_le.mp (ha 0)
  have ha₁ := abs_le.mp (ha 1)
  have ha₂ := abs_le.mp (ha 2)
  cases h0 : s 0 <;> cases h2 : s 2 <;>
    norm_num [sign, h0, h2, hs, ht, score, squarePoints, Fin.sum_univ_succ] at h₀ h₁ h₂ h₃ <;>
    linarith only [h₀, h₁, h₂, h₃, ha₀, ha₁, ha₂]

theorem square_curve (n : ℕ) :
    Boundary squarePoints n (if n < 2 then 0 else 1/6) := by
  by_cases h : n < 2
  · simpa only [Fintype.card_fin] using
      minimum_boundary square_optimal (by norm_num) (k := n) (by simpa using h.le)
  · rw [ite_eq_right h]
    exact plateau square_best (by norm_num) (by simpa using le_of_not_gt h)

theorem line_curve (n : ℕ) :
    Boundary linePoints n (if n < 4 then 0 else 1/11) := by
  by_cases h : n < 4
  · simpa only [Fintype.card_fin] using
      minimum_boundary line_optimal (by norm_num) (k := n) (by simpa using h.le)
  · rw [ite_eq_right h]
    exact plateau line_best (by norm_num) (by simpa using le_of_not_gt h)

theorem nearLine_curve (n : ℕ) :
    Boundary nearLinePoints n (if n < 3 then 0 else
      if n < 4 then 1/2999999999995 else 41666666667/458333333333) := by
  by_cases h : n < 4
  · rw [ite_eq_left h]
    simpa only [Fintype.card_fin] using
      minimum_boundary nearLine_optimal (by norm_num) (k := n)
        (by rw [Fintype.card_fin]; omega)
  · rw [ite_eq_right (show ¬ n < 3 by omega), ite_eq_right h]
    exact plateau nearLine_best (by norm_num) (by simpa using le_of_not_gt h)

end
end FEP.DecisionFrontier
