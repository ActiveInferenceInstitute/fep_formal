import BinaryTestCount

open FEP.PosteriorSeparation FEP.DecisionSufficiency FEP.DecisionRisk FEP.JointRiskMargins
namespace FEP.PosteriorDesign
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]

abbrev Price (X : Type*) := X × Set.Ioo (0 : ℝ) 1

def Cuts (q r : FiniteLaw X) (t : Price X) : Prop :=
  Opposite (q t.1 - t.2.val) (r t.1 - t.2.val)

/-- Choose at most m-1 coordinate tests for m distinct beliefs by splitting
into two nonempty sets. Every test can be fixed before receiving any data. -/
theorem split_design (s : Finset (FiniteLaw X)) :
    ∃ tests : Finset (Price X), tests.card ≤ s.card - 1 ∧
      ∀ q ∈ s, ∀ r ∈ s, q ≠ r → ∃ a ∈ tests, Cuts q r a := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases many : 1 < s.card
    case neg =>
      exact ⟨∅, Nat.zero_le _, fun q hq r hr h =>
        False.elim (many (Finset.one_lt_card.mpr ⟨q, hq, r, hr, h⟩))⟩
    obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp many
    have diff : ∃ x, a x ≠ b x := by
      by_contra! H
      exact hne (FiniteLaw.ext_mass (funext H))
    obtain ⟨x, hx⟩ := diff
    obtain ⟨l, hl, u, hu, lt⟩ : ∃ l ∈ s, ∃ u ∈ s, l x < u x := by
      rcases hx.lt_or_gt with h | h
      · exact ⟨a, ha, b, hb, h⟩
      · exact ⟨b, hb, a, ha, h⟩
    obtain ⟨t, ⟨hlow, hhigh⟩, fresh⟩ :=
      (Set.Ioo_infinite lt).exists_notMem_finset (s.image fun q => q x)
    let price : Price X := (x, ⟨t, lt_of_le_of_lt (l.nonneg x) hlow,
      hhigh.trans_le (u.mass_mem_Icc x).2⟩)
    let P := fun q : FiniteLaw X => q x < t
    let L := s.filter P
    let R := s.filter fun q => ¬ P q
    have left : l ∈ L := Finset.mem_filter.mpr ⟨hl, hlow⟩
    have right : u ∈ R := Finset.mem_filter.mpr ⟨hu, not_lt.mpr hhigh.le⟩
    have hi (q : FiniteLaw X) (hq : q ∈ s) (h : ¬ P q) : t < q x :=
      lt_of_le_of_ne (le_of_not_gt h) fun e => fresh (Finset.mem_image.mpr ⟨q, hq, e.symm⟩)
    obtain ⟨A, ca, sa⟩ := ih L ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
      ⟨u, hu, fun h => hhigh.not_gt (Finset.mem_filter.mp h).2⟩)
    obtain ⟨B, cb, sb⟩ := ih R ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
      ⟨l, hl, fun h => (Finset.mem_filter.mp h).2 hlow⟩)
    refine ⟨insert price (A ∪ B), ?_, ?_⟩
    · have lc := Finset.card_pos.mpr (show L.Nonempty from ⟨l, left⟩)
      have rc := Finset.card_pos.mpr (show R.Nonempty from ⟨u, right⟩)
      have total : L.card + R.card = s.card := Finset.card_filter_add_card_filter_not P
      have ci := Finset.card_insert_le price (A ∪ B)
      have cu := Finset.card_union_le A B
      omega
    · intro q hq r hr hn
      by_cases h : P q <;> by_cases k : P r
      · obtain ⟨i, hi', cut⟩ := sa q (Finset.mem_filter.mpr ⟨hq, h⟩)
          r (Finset.mem_filter.mpr ⟨hr, k⟩) hn
        exact ⟨i, Finset.mem_insert_of_mem (Finset.mem_union_left B hi'), cut⟩
      · exact ⟨price, Finset.mem_insert_self _ _, Or.inr ⟨sub_neg.mpr h, sub_pos.mpr (hi r hr k)⟩⟩
      · exact ⟨price, Finset.mem_insert_self _ _, Or.inl ⟨sub_pos.mpr (hi q hq h), sub_neg.mpr k⟩⟩
      · obtain ⟨i, hi', cut⟩ := sb q (Finset.mem_filter.mpr ⟨hq, h⟩)
          r (Finset.mem_filter.mpr ⟨hr, k⟩) hn
        exact ⟨i, Finset.mem_insert_of_mem (Finset.mem_union_right A hi'), cut⟩

open BinaryTestCount

/-- A fixed menu of tickets, independent of the output alphabet and
garbling. The bound counts distinct occupied posteriors only. -/
theorem fixed_tests (p : FiniteLaw X) (K : FiniteKernel X Y) :
    ∃ tests : Finset (Price X), tests.card ≤ (occupied p K).card - 1 ∧
      Separates p K (fun i : ↥tests => ticket i.val.1 i.val.2.val) := by
  obtain ⟨s, size, sep⟩ := split_design (occupied p K)
  refine ⟨s, size, ?_⟩
  rintro y u ⟨hy, hu, ne⟩
  obtain ⟨a, ha, cut⟩ := sep _ ((mem_occupied p K _).mpr ⟨y, hy, rfl⟩)
    _ ((mem_occupied p K _).mpr ⟨u, hu, rfl⟩) ne
  have hgap (v : Y) : gap (ticket a.1 a.2.val) p K v =
      K.predictive p v * (posterior p K v a.1 - a.2.val) := by
    rw [ticket_gap, mul_sub, ← bayesReverse_joint p K (fun _ => p)]
    rfl
  refine ⟨⟨a, ha⟩, ?_⟩
  dsimp only
  rw [hgap, hgap]
  rcases cut with ⟨h, k⟩ | ⟨h, k⟩
  · exact Or.inl ⟨mul_pos hy h, mul_neg_of_pos_of_neg hu k⟩
  · exact Or.inr ⟨mul_neg_of_pos_of_neg hy h, mul_pos hu k⟩

theorem uniform_recovery (p : FiniteLaw X) (K : FiniteKernel X Y) :
    ∃ tests : Finset (Price X), tests.card ≤ (occupied p K).card - 1 ∧
      ∀ (Z : Type*) [Fintype Z] (G : FiniteKernel Y Z),
        Preserved p K G (fun i : ↥tests => ticket i.val.1 i.val.2.val) ↔
          ∃ R, RecoversExperiment p K G R := by
  obtain ⟨s, size, sep⟩ := fixed_tests p K
  exact ⟨s, size, fun _ _ G => preserved_iff_recovery p K G _ sep⟩

end
end FEP.PosteriorDesign
