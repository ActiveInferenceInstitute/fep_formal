import DecisionSufficiency

/-!
# Binary tests chosen before a garbling

Given a prior and a finite experiment, tests distinguish every garbling
that loses information exactly when they separate each pair of occupied
reports with distinct posteriors. A deterministic merge witnesses any
missing pair. Test losses bound how much separated reports can overlap.
-/

namespace FEP.PosteriorSeparation
open DecisionRisk DecisionSufficiency JointRiskMargins FiniteInformation
noncomputable section

variable {X Y Z I : Type*} [Fintype X] [Fintype Y] [Fintype Z]
variable (p : FiniteLaw X) (K : FiniteKernel X Y)

/-- Strictly opposed decisions. A tie at either report is insufficient. -/
def Opposite (a b : ℝ) : Prop := (0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b)

def posterior (y : Y) : FiniteLaw X := (bayesReverse p K (fun _ => p)).row y

def Distinct (y u : Y) : Prop :=
  0 < K.predictive p y ∧ 0 < K.predictive p u ∧ posterior p K y ≠ posterior p K u

def Separates (L : I → X → Bool → ℝ) : Prop :=
  ∀ y u, Distinct p K y u → ∃ i, Opposite (gap (L i) p K y) (gap (L i) p K u)

variable (G : FiniteKernel Y Z)

def Preserved (L : I → X → Bool → ℝ) : Prop :=
  ∀ i, value (L i) p K = value (L i) p (G.comp K)

theorem preserves_iff (loss : X → Bool → ℝ) :
    value loss p K = value loss p (G.comp K) ↔
      ∀ z y u, 0 < G y z → 0 < G u z →
        ¬ Opposite (gap loss p K y) (gap loss p K u) := by
  rw [garbling_preserves_iff]
  constructor
  · intro h z y u hy hu ho
    rcases h z with hn | hp
    · rcases ho with h1 | h2
      · exact (hn y hy).not_gt h1.1
      · exact (hn u hu).not_gt h2.2
    · rcases ho with h1 | h2
      · exact (hp u hu).not_gt h1.2
      · exact (hp y hy).not_gt h2.1
  · intro h z
    by_cases hn : ∀ y, 0 < G y z → gap loss p K y ≤ 0
    · exact Or.inl hn
    push Not at hn
    obtain ⟨y, hy, hg⟩ := hn
    exact Or.inr fun u hu => le_of_not_gt fun hn => h z y u hy hu (Or.inl ⟨hg, hn⟩)

private theorem gap_scaled (loss : X → Bool → ℝ) (y : Y) :
    gap loss p K y = K.predictive p y *
      ((∑ x, posterior p K y x * loss x true) - ∑ x, posterior p K y x * loss x false) := by
  rw [gap, jointRisk_eq loss p K (fun _ => p), jointRisk_eq loss p K (fun _ => p), mul_sub]
  rfl

theorem distinct_of_opposite (loss : X → Bool → ℝ) (y u : Y)
    (h : Opposite (gap loss p K y) (gap loss p K u)) : Distinct p K y u := by
  rw [gap_scaled, gap_scaled] at h
  have hy := (K.predictive p).nonneg y
  have hu := (K.predictive p).nonneg u
  refine ⟨hy.lt_of_ne ?_, hu.lt_of_ne ?_, ?_⟩
  · intro he
    rw [← he] at h
    simp [Opposite] at h
  · intro he
    rw [← he] at h
    simp [Opposite] at h
  · intro he
    rw [he] at h
    let t := (∑ x, posterior p K u x * loss x true) - ∑ x, posterior p K u x * loss x false
    change Opposite (K.predictive p y * t) (K.predictive p u * t) at h
    rcases le_total 0 t with ht | ht
    · rcases h with h | h
      · exact (mul_nonneg hu ht).not_gt h.2
      · exact (mul_nonneg hy ht).not_gt h.1
    · rcases h with h | h
      · exact (mul_nonpos_of_nonneg_of_nonpos hy ht).not_gt h.1
      · exact (mul_nonpos_of_nonneg_of_nonpos hu ht).not_gt h.2

/-- The midpoint of a differing posterior coordinate supplies a strict test. -/
theorem separating_ticket (y u : Y) (h : Distinct p K y u) :
    ∃ x t, t ∈ Set.Icc (0 : ℝ) 1 ∧
      Opposite (gap (ticket x t) p K y) (gap (ticket x t) p K u) := by
  obtain ⟨hy, hu, hd⟩ := h
  have hex : ∃ x, posterior p K y x ≠ posterior p K u x := by
    by_contra! he
    exact hd (FiniteLaw.ext_mass (funext he))
  obtain ⟨x, hx⟩ := hex
  let t := (posterior p K y x + posterior p K u x) / 2
  have hgap (v : Y) : gap (ticket x t) p K v =
      K.predictive p v * (posterior p K v x - t) := by
    rw [ticket_gap, mul_sub, ← bayesReverse_joint p K (fun _ => p)]
    rfl
  refine ⟨x, t, ?_, ?_⟩
  · obtain ⟨a,b⟩ := (posterior p K y).mass_mem_Icc x
    obtain ⟨c,d⟩ := (posterior p K u).mass_mem_Icc x
    unfold t
    constructor <;> linarith
  · rw [hgap, hgap]
    unfold t
    rcases hx.lt_or_gt with h | h
    · exact Or.inr ⟨mul_neg_of_pos_of_neg hy (by linarith), mul_pos hu (by linarith)⟩
    · exact Or.inl ⟨mul_pos hy (by linarith), mul_neg_of_pos_of_neg hu (by linarith)⟩

/-- Overlap at any one output is forbidden for occupied, unequal posteriors. -/
theorem recovery_iff :
    (∃ R, RecoversExperiment p K G R) ↔
      ∀ z y u, 0 < G y z → 0 < G u z → ¬ Distinct p K y u := by
  constructor
  · rintro ⟨R,hR⟩ z y u hy hu hd
    obtain ⟨x, t, _, h⟩ := separating_ticket p K y u hd
    have he : value (ticket x t) p K = value (ticket x t) p (G.comp K) := by
      rw [← FiniteActions.binary_value_eq, ← FiniteActions.binary_value_eq,
        FiniteActions.value_eq_of_recovery _ p K G R hR]
    exact (preserves_iff p K G _).mp he z y u hy hu h
  · intro h
    rw [← tests_iff_recovery]
    intro x w
    rw [testLoss, sub_eq_zero, preserves_iff]
    intro z y u hy hu ho
    exact h z y u hy hu (distinct_of_opposite p K _ y u ho)

variable (L : I → X → Bool → ℝ)

theorem preserved_iff_recovery (hs : Separates p K L) :
    Preserved p K G L ↔ ∃ R, RecoversExperiment p K G R := by
  rw [recovery_iff]
  constructor
  · intro h z y u hy hu hd
    obtain ⟨i, ho⟩ := hs y u hd
    exact (preserves_iff p K G _).mp (h i) z y u hy hu ho
  · intro h i
    rw [preserves_iff]
    intro z y u hy hu ho
    exact h z y u hy hu (distinct_of_opposite p K _ y u ho)

theorem preserved_iff_information (hs : Separates p K L) :
    Preserved p K G L ↔
      mutualInformation (K.joint p) = mutualInformation ((G.comp K).joint p) := by
  rw [preserved_iff_recovery p K G L hs, mutualInformation_eq_iff_recovery]

/-- Collapse report u into y, keeping every other report fixed. -/
def merge (y u : Y) : FiniteKernel Y Y := by
  classical
  exact FiniteKernel.deterministic (fun v => if v = u then y else v)

theorem merge_preserves_iff (y u : Y) (loss : X → Bool → ℝ) :
    value loss p K = value loss p ((merge y u).comp K) ↔
      ¬ Opposite (gap loss p K y) (gap loss p K u) := by
  classical
  rw [preserves_iff]
  constructor
  · intro h
    exact h y y u (by simp [merge, FiniteKernel.deterministic, apply_ite])
      (by simp [merge, FiniteKernel.deterministic])
  · intro h z v w hv hw
    have route (a : Y) (ha : 0 < merge y u a z) : z = if a = u then y else a := by
      by_contra hn
      simp [merge, FiniteKernel.deterministic, hn] at ha
    have he := (route v hv).symm.trans (route w hw)
    by_cases hvu : v = u <;> by_cases hwu : w = u <;>
      simp [hvu, hwu] at he
    · rw [hvu, hwu]
      exact fun h => h.elim (fun e => e.1.asymm e.2) (fun e => e.1.asymm e.2)
    · rw [hvu, ← he]
      rintro (⟨a,b⟩ | ⟨a,b⟩)
      · exact h (Or.inr ⟨b,a⟩)
      · exact h (Or.inl ⟨b,a⟩)
    · rw [hwu, he]
      exact h
    · rw [he]
      exact fun h => h.elim (fun e => e.1.asymm e.2) (fun e => e.1.asymm e.2)

/-- Deterministic pair merges already suffice to test completeness of the
family. Neither the losses nor the choice of the family depends on G. -/
theorem separates_iff_merges :
    Separates p K L ↔ ∀ y u, Preserved p K (merge y u) L →
      ∃ R, RecoversExperiment p K (merge y u) R := by
  constructor
  · exact fun hs y u => (preserved_iff_recovery p K _ L hs).mp
  · intro h y u hd
    by_contra! hn
    have hp : Preserved p K (merge y u) L :=
      fun i => (merge_preserves_iff p K y u (L i)).mpr (hn i)
    have hr := (recovery_iff p K (merge y u)).mp (h y u hp)
    apply hr y y u _ _ hd
    · classical
      simp [merge, FiniteKernel.deterministic, apply_ite]
    · classical
      simp [merge, FiniteKernel.deterministic]

theorem separates_iff :
    Separates p K L ↔ ∀ H : FiniteKernel Y Y,
      Preserved p K H L ↔ ∃ R, RecoversExperiment p K H R := by
  constructor
  · exact fun hs H => preserved_iff_recovery p K H L hs
  · intro h
    rw [separates_iff_merges]
    exact fun y u => (h (merge y u)).mp

private theorem opposed_pair (d : Y → ℝ) (y u : Y) (hy : 0 ≤ d y) (hu : d u ≤ 0) :
    min |d y| |d u| ≤ opposed d := by
  rw [abs_of_nonneg hy, abs_of_nonpos hu, opposed]
  exact min_le_min
    ((le_max_right _ (d y)).trans (Finset.single_le_sum
      (f := fun v => max 0 (d v)) (fun _ _ => le_max_left _ _) (Finset.mem_univ y)))
    ((le_max_right _ (-d u)).trans (Finset.single_le_sum
      (f := fun v => max 0 (-d v)) (fun _ _ => le_max_left _ _) (Finset.mem_univ u)))

/-- The common mass of the two routed absolute margins is lost, whatever
other reports reach the same outputs. -/
theorem routed_overlap_le (loss : X → Bool → ℝ) (y u : Y)
    (h : Opposite (gap loss p K y) (gap loss p K u)) :
    (∑ z, min (G y z * |gap loss p K y|) (G u z * |gap loss p K u|)) ≤
      value loss p K - value loss p (G.comp K) := by
  rw [garbling_loss_eq]
  apply Finset.sum_le_sum
  intro z _
  let d := fun v => G v z * gap loss p K v
  have hd (v : Y) : G v z * |gap loss p K v| = |d v| := by
    unfold d
    rw [abs_mul, abs_of_nonneg (G.nonneg v z)]
  rw [hd, hd]
  rcases h with ⟨hy, hu⟩ | ⟨hy, hu⟩
  · exact opposed_pair d y u (mul_nonneg (G.nonneg y z) hy.le)
      (mul_nonpos_of_nonneg_of_nonpos (G.nonneg u z) hu.le)
  · rw [min_comm]
    exact opposed_pair d u y (mul_nonneg (G.nonneg u z) hu.le)
      (mul_nonpos_of_nonneg_of_nonpos (G.nonneg y z) hy.le)

/-- The overlap of two channel rows is twice the optimal error when
guessing the original report under equal prior odds. -/
def overlap (y u : Y) : ℝ := ∑ z, min (G y z) (G u z)

theorem overlap_le (loss : X → Bool → ℝ) (y u : Y)
    (h : Opposite (gap loss p K y) (gap loss p K u)) :
    min |gap loss p K y| |gap loss p K u| * overlap G y u ≤
      value loss p K - value loss p (G.comp K) := by
  refine le_trans ?_ (routed_overlap_le p K G loss y u h)
  rw [overlap, mul_comm, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro z _
  have hn : 0 ≤ min |gap loss p K y| |gap loss p K u| :=
    le_min (abs_nonneg _) (abs_nonneg _)
  exact le_min (mul_le_mul (min_le_left _ _) (min_le_left _ _) hn (G.nonneg y z))
    (mul_le_mul (min_le_right _ _) (min_le_right _ _) hn (G.nonneg u z))

end
end FEP.PosteriorSeparation
