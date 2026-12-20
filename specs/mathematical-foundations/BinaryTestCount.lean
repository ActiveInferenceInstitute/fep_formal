import PosteriorSeparation
import PosteriorThresholds
import Mathlib.Data.Finset.Sort

/-!
# A sharp lower bound for binary state spaces

Only distinct posteriors of positive-mass reports count. For a hidden bit,
the probability of true orders these laws without ties. The strict affine
crossing bound therefore applies to every family of separating loss tables.
-/

namespace FEP.BinaryTestCount
open FEP.PosteriorSeparation FEP.PosteriorThresholds FEP.JointRiskMargins
noncomputable section

universe u
variable {X I : Type*} {Y : Type u} [Fintype X] [Fintype Y]

/-- Distinct posterior laws of reports with positive predictive probability. -/
def occupied (p : FiniteLaw X) (K : FiniteKernel X Y) : Finset (FiniteLaw X) := by
  classical
  exact (Finset.univ.filter fun y => 0 < K.predictive p y).image (posterior p K)

theorem mem_occupied (p : FiniteLaw X) (K : FiniteKernel X Y) (q : FiniteLaw X) :
    q ∈ occupied p K ↔ ∃ y, 0 < K.predictive p y ∧ posterior p K y = q := by
  classical
  simp only [occupied, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

theorem occupied_nonempty (p : FiniteLaw X) (K : FiniteKernel X Y) :
    (occupied p K).Nonempty := by
  have h : ∃ y, 0 < K.predictive p y := by
    by_contra! hn
    have hz : ∑ y, K.predictive p y = 0 :=
      Finset.sum_eq_zero fun y _ => le_antisymm (hn y) ((K.predictive p).nonneg y)
    exact zero_ne_one (hz.symm.trans (K.predictive p).sum_one)
  obtain ⟨y, hy⟩ := h
  exact ⟨posterior p K y, (mem_occupied p K _).mpr ⟨y, hy, rfl⟩⟩

/-- The mass of one state determines a binary law. -/
theorem true_mass_injective :
    Function.Injective (fun q : FiniteLaw Bool => q true) := by
  intro r s h
  change r true = s true at h
  have hr := r.sum_one
  have hs := s.sum_one
  rw [Fintype.sum_bool] at hr hs
  apply FiniteLaw.ext_mass
  funext x
  cases x
  · linarith
  · exact h

variable (p : FiniteLaw Bool) (K : FiniteKernel Bool Y)

/-- Sorting the occupied masses gives a chain of actual posterior laws.
Duplicating a report adds no point to the chain. -/
theorem ordered_posteriors :
    ∃ q : Fin ((occupied p K).card - 1 + 1) → FiniteLaw Bool,
      StrictMono (fun i => q i true) ∧
      (∀ i, q i ∈ occupied p K) ∧ ∀ r ∈ occupied p K, ∃ i, q i = r := by
  classical
  let values := (occupied p K).image (fun q => q true)
  have hc : values.card = (occupied p K).card - 1 + 1 := by
    have hp := Finset.card_pos.mpr (occupied_nonempty p K)
    unfold values
    rw [Finset.card_image_of_injective _ true_mass_injective]
    omega
  let e := values.orderEmbOfFin hc
  have rep (i) : ∃ q ∈ occupied p K, q true = e i :=
    Finset.mem_image.mp (values.orderEmbOfFin_mem hc i)
  choose q hq he using rep
  refine ⟨q, ?_, hq, ?_⟩
  · intro i j hij
    change q i true < q j true
    rw [he i, he j]
    exact e.strictMono hij
  · intro r hr
    have hrange : r true ∈ Set.range e := by
      rw [show Set.range e = (values : Set ℝ) from values.range_orderEmbOfFin hc]
      exact Finset.mem_image.mpr ⟨r, hr, rfl⟩
    obtain ⟨i, hi⟩ := hrange
    exact ⟨i, true_mass_injective ((he i).trans hi)⟩

/-- At occupied reports the positive normalizers preserve strict separation. -/
theorem opposite_iff (loss : Bool → Bool → ℝ) {y u : Y}
    (hy : 0 < K.predictive p y) (hu : 0 < K.predictive p u) :
    Opposite (gap loss p K y) (gap loss p K u) ↔
      riskGap loss (posterior p K y) * riskGap loss (posterior p K u) < 0 := by
  have scale (v : Y) :
      gap loss p K v = K.predictive p v * riskGap loss (posterior p K v) := by
    rw [gap, jointRisk_eq loss p K (fun _ => p), jointRisk_eq loss p K (fun _ => p),
      riskGap, mul_sub]
    rfl
  rw [Opposite, ← mul_neg_iff, scale y, scale u, mul_mul_mul_comm]
  exact ⟨fun h => lt_of_not_ge fun h' => (mul_nonneg (mul_pos hy hu).le h').not_gt h,
    mul_neg_of_pos_of_neg (mul_pos hy hu)⟩

/-- Every separating family of binary loss tables has at least one test
for each gap between consecutive distinct occupied posterior masses. -/
theorem separating_lower_bound [Fintype I] (L : I → Bool → Bool → ℝ)
    (h : Separates p K L) : (occupied p K).card - 1 ≤ Fintype.card I := by
  obtain ⟨q, hq, hmem, _⟩ := ordered_posteriors p K
  apply binary_lower_bound hq L
  intro i j hij
  obtain ⟨y, hy, he⟩ := (mem_occupied p K _).mp (hmem i)
  obtain ⟨u, hu, hf⟩ := (mem_occupied p K _).mp (hmem j)
  have hd : posterior p K y ≠ posterior p K u := by
    rw [he, hf]
    intro heq
    exact hij (hq.injective (congrArg (fun r : FiniteLaw Bool => r true) heq))
  obtain ⟨l, hl⟩ := h y u ⟨hy, hu, hd⟩
  exact ⟨l, by rw [← he, ← hf]; exact (opposite_iff p K (L l) hy hu).mp hl⟩

/-- One ticket per adjacent gap attains the lower bound, with no dependence
on a later garbling. The singleton case uses the empty test family. -/
theorem separating_midpoints :
    ∃ t : Fin ((occupied p K).card - 1) → ℝ, (∀ k, t k ∈ Set.Ioo (0 : ℝ) 1) ∧
      Separates p K (fun k => DecisionSufficiency.ticket true (t k)) := by
  obtain ⟨q, hq, _, hcover⟩ := ordered_posteriors p K
  obtain ⟨t, ht, hs⟩ := midpoint_tickets hq
  refine ⟨t, ht, ?_⟩
  rintro y u ⟨hy, hu, hd⟩
  obtain ⟨i, hi⟩ := hcover _ ((mem_occupied p K _).mpr ⟨y, hy, rfl⟩)
  obtain ⟨j, hj⟩ := hcover _ ((mem_occupied p K _).mpr ⟨u, hu, rfl⟩)
  obtain ⟨l, hl⟩ := hs i j (fun e => hd (hi.symm.trans ((congrArg q e).trans hj)))
  rw [hi, hj] at hl
  exact ⟨l, (opposite_iff p K _ hy hu).mpr hl⟩

/-- Exact feasibility for an arbitrary finite index type. Extra test slots
may repeat a decision without affecting separation. -/
theorem separating_iff_card (I : Type*) [Fintype I] :
    (∃ L : I → Bool → Bool → ℝ, Separates p K L) ↔
      (occupied p K).card - 1 ≤ Fintype.card I := by
  constructor
  · rintro ⟨L, h⟩
    exact separating_lower_bound p K L h
  · intro h
    obtain ⟨t, _, ht⟩ := separating_midpoints p K
    obtain ⟨e⟩ : Nonempty (Fin ((occupied p K).card - 1) ↪ I) :=
      Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin] using h)
    let L := fun k => DecisionSufficiency.ticket true (t k)
    let extra : I → Bool → Bool → ℝ := fun _ => DecisionSufficiency.ticket true (1 / 2)
    refine ⟨Function.extend e L extra, ?_⟩
    intro y u hd
    obtain ⟨k, hk⟩ := ht y u hd
    exact ⟨e k, by rw [e.injective.extend_apply]; exact hk⟩

/-- The same bound characterizes the existence of tests that detect
loss of recoverability under every self-garbling. -/
theorem recovery_tests_iff_card (I : Type*) [Fintype I] :
    (∃ L : I → Bool → Bool → ℝ, ∀ H : FiniteKernel Y Y,
      Preserved p K H L ↔ ∃ R, DecisionRisk.RecoversExperiment p K H R) ↔
      (occupied p K).card - 1 ≤ Fintype.card I := by
  simp only [← separates_iff, separating_iff_card]

/-- Fixed tests can certify information preservation simultaneously for all
finite output types in the universe of Y exactly at this budget. -/
theorem information_tests_iff_card (I : Type*) [Fintype I] :
    (∃ L : I → Bool → Bool → ℝ, ∀ (Z : Type u) [Fintype Z] (G : FiniteKernel Y Z),
      Preserved p K G L ↔
        FiniteInformation.mutualInformation (K.joint p) =
          FiniteInformation.mutualInformation ((G.comp K).joint p)) ↔
      (occupied p K).card - 1 ≤ Fintype.card I := by
  rw [← separating_iff_card]
  constructor
  · rintro ⟨L, h⟩
    refine ⟨L, (separates_iff p K L).mpr ?_⟩
    intro G
    rw [h Y G, DecisionRisk.mutualInformation_eq_iff_recovery]
  · rintro ⟨L, hs⟩
    exact ⟨L, fun _ _ G => preserved_iff_information p K G L hs⟩

end
end FEP.BinaryTestCount
