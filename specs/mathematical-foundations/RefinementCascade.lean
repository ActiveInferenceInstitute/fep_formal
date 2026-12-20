import ConditionalRefinement

/-!
# A finite cascade of decodable refinements

A cascade stores each intermediate alphabet, channel, and decoder.
Its indices track depth, start law, composite channel, final preference,
and the sum of the stagewise shifts.
-/

open FEP.ActiveInference FEP.ControlledMarkov FEP.DecisionRisk FEP.FiniteInformation
  FEP.PolicyDistortion FEP.PreferenceCorrection FEP.ConditionalRefinement ObservationLoss

namespace FEP.RefinementCascade
noncomputable section

universe u

/-- Positive depth, with arbitrary changes of finite alphabet at every stage. -/
inductive Chain : ∀ {Y Z : Type u} [Fintype Y] [Fintype Z],
    ℕ → FiniteLaw Y → FiniteKernel Y Z → FiniteLaw Z → ℝ → Type (u+1) where
  | single {Y Z : Type u} [Fintype Y] [Fintype Z]
      (q : FiniteLaw Y) (G : FiniteKernel Y Z) (f : Z → Y) (hf : Decodes G f) :
      Chain 1 q G (corrected q G) (logNormalizer q G)
  | step {Y Z W : Type u} [Fintype Y] [Fintype Z] [Fintype W]
      (q : FiniteLaw Y) (G : FiniteKernel Y Z) (f : Z → Y) (hf : Decodes G f)
      {n : ℕ} {H : FiniteKernel Z W} {r : FiniteLaw W} {c : ℝ}
      (tail : Chain n (corrected q G) H r c) :
      Chain (n+1) q (H.comp G) r (logNormalizer q G + c)

variable {Y Z : Type u} [Fintype Y] [Fintype Z]
  {n : ℕ} {q : FiniteLaw Y} {K : FiniteKernel Y Z} {r : FiniteLaw Z} {c : ℝ}
  (s : Chain n q K r c)

def balanced : Prop := by
  induction s with
  | single => exact True
  | @step _ _ _ _ _ _ q G _ _ _ H _ _ _ ih =>
    exact EntropyConstantWithinRows q G H ∧ ih

def penalties : List ℝ := by
  induction s with
  | single => exact []
  | @step _ _ _ _ _ _ q G _ _ _ H _ _ _ ih =>
    exact penalty q G H :: ih

include s

theorem decoder : ∃ f, Decodes K f := by
  induction s with
  | single _ _ f hf => exact ⟨f, hf⟩
  | step _ G f hf _ ih =>
    obtain ⟨g, hg⟩ := ih
    exact ⟨f ∘ g, decodes_comp G _ f g hf hg⟩

theorem stagewise (p : FiniteLaw Y) (hp : Supports p q) :
    Supports (K.predictive p) r ∧ increase q K r p = c := by
  induction s with
  | single q G f hf =>
    exact ⟨corrected_support q G p hp, constant_increase q G f hf p hp⟩
  | step q G f hf _ ih =>
    obtain ⟨hs, he⟩ := ih (G.predictive p) (corrected_support q G p hp)
    refine ⟨by rw [FiniteKernel.predictive_comp]; exact hs, ?_⟩
    rw [← constant_increase q G f hf p hp, ← he]
    simp only [increase, FiniteKernel.predictive_comp]
    ring

/-- The sum of stagewise shifts is policy independent on the original support. -/
theorem stagewise_efe {A X : Type*} [Fintype A] [Fintype X]
    (M : GenerativeModel A X Y) (hq : M.preferences = q) (a : A)
    (ha : Supports (predictedOutcome M a) q) :
    expectedFreeEnergy { report M K with preferences := r } a = expectedFreeEnergy M a + c := by
  obtain ⟨f, hf⟩ := decoder s
  have hi : epistemicValue M a = epistemicValue { report M K with preferences := r } a :=
    sub_eq_zero.mp (refinement_information M K f hf a)
  have hp : predictedOutcome { report M K with preferences := r } a =
      K.predictive (predictedOutcome M a) := FiniteKernel.predictive_comp _ _ _
  have hc := (stagewise s _ ha).2
  rw [expectedFreeEnergy, expectedFreeEnergy, ← hi, pragmaticCost, pragmaticCost, hp, hq]
  change crossEntropy _ r - _ = _
  rw [increase] at hc
  linarith

theorem gap_eq_kl :
    c - logNormalizer q K = finiteKL (corrected q K) r := by
  obtain ⟨f, hf⟩ := decoder s
  obtain ⟨hs, he⟩ := stagewise s _ (tilted_support q K)
  have h := lower_certificate q K f hf r hs
  linarith

theorem gap_nonneg : 0 ≤ c - logNormalizer q K := by
  rw [gap_eq_kl s]
  exact finiteKL_nonneg _ _

theorem gap_eq_sum : c - logNormalizer q K = (penalties s).sum := by
  induction s with
  | single => exact sub_self _
  | @step _ _ _ _ _ _ q G f hf n H r c t ih =>
    change _ = (penalty q G H :: penalties t).sum
    rw [List.sum_cons, ← ih]
    unfold penalty
    ring

theorem length_penalties : (penalties s).length + 1 = n := by
  induction s with
  | single => rfl
  | @step _ _ _ _ _ _ q G f hf n H r c t ih =>
    change (penalty q G H :: penalties t).length + 1 = _
    rw [List.length_cons, ih]

theorem penalties_nonneg (x : ℝ) (hx : x ∈ penalties s) : 0 ≤ x := by
  induction s with
  | single => exact (List.not_mem_nil hx).elim
  | @step _ _ _ _ _ _ q G f hf n H r c t ih =>
    change x ∈ penalty q G H :: penalties t at hx
    rcases List.mem_cons.mp hx with h | h
    · obtain ⟨g, hg⟩ := decoder t
      rw [h]
      exact penalty_nonneg q G H f g hf hg
    · exact ih h

/-- Each second channel in this test is the full remaining composite. -/
theorem gap_zero_iff_balanced : c - logNormalizer q K = 0 ↔ balanced s := by
  induction s with
  | single => exact iff_of_true (sub_self _) trivial
  | @step _ _ _ _ _ _ q G f hf n H r c t ih =>
    change _ ↔ EntropyConstantWithinRows q G H ∧ balanced t
    obtain ⟨g, hg⟩ := decoder t
    rw [← penalty_zero_iff_entropy_constant q G H f g hf hg, ← ih]
    have ha := penalty_nonneg q G H f g hf hg
    have hb := gap_nonneg t
    unfold penalty at *
    constructor
    · intro h
      constructor <;> linarith
    · rintro ⟨h, k⟩
      linarith

theorem corrected_iff_balanced : corrected q K = r ↔ balanced s := by
  rw [← gap_zero_iff_balanced s, gap_eq_kl s, finiteKL_eq_zero_iff]

/-- A row can put mass on at most b labels, even if the alphabet is much larger. -/
def widthAtMost {A B : Type u} [Fintype A] [Fintype B] (G : FiniteKernel A B) (b : ℕ) : Prop :=
  ∀ y, ∃ t : Finset B, t.card ≤ b ∧ ∀ z, G y z ≠ 0 → z ∈ t

def bounded (b : ℕ) : Prop := by
  induction s with
  | single _ G _ _ => exact widthAtMost G b
  | step _ G _ _ _ ih => exact widthAtMost G b ∧ ih

omit s in
theorem entropy_le_width (b : ℕ) (h : widthAtMost K b) (y : Y) :
    entropy (K.row y) ≤ Real.log b := by
  classical
  obtain ⟨t, hb, hs⟩ := h y
  have sum (f : ℝ → ℝ) (h0 : f 0 = 0) :
      ∑ z : t, f (K y z) = ∑ z, f (K y z) := by
    change ∑ z ∈ t.attach, f (K y z) = _
    rw [Finset.sum_attach t (fun z => f (K y z))]
    apply Finset.sum_subset (Finset.subset_univ t)
    intro z _ hz
    rw [not_ne_iff.mp (fun hn => hz (hs z hn)), h0]
  have hu : ∑ z : t, K y z = 1 := (sum id rfl).trans (K.sum_one y)
  have ht : 0 < ∑ z : t, K y z := hu.symm ▸ zero_lt_one
  obtain ⟨z, _, _⟩ := (Finset.sum_pos_iff_of_nonneg (fun (z : t) _ => K.nonneg y z)).mp ht
  let _ : Nonempty t := ⟨z⟩
  let p : FiniteLaw t := ⟨fun w => K y w, fun w => K.nonneg y w, hu⟩
  have he : entropy p = entropy (K.row y) := sum Real.negMulLog (by simp)
  rw [← he]
  refine (entropy_le_log_card p).trans (Real.log_le_log (by positivity) ?_)
  simpa using hb

omit s in
private theorem normalizer_le_width (b : ℕ) (h : widthAtMost K b) :
    logNormalizer q K ≤ Real.log b := by
  apply (Real.log_le_iff_le_exp (boltzmannPartition_pos q _)).mpr
  calc
    _ ≤ ∑ y, q y * Real.exp (Real.log b) := by
      apply Finset.sum_le_sum
      intro y _
      simp only [boltzmannWeight, neg_neg]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (entropy_le_width b h y)) (q.nonneg y)
    _ = _ := by rw [← Finset.sum_mul, q.sum_one, one_mul]

omit s in
private theorem normalizer_le_comp {W : Type u} [Fintype W] (H : FiniteKernel Z W)
    (g : W → Z) (hg : Decodes H g) :
    logNormalizer q K ≤ logNormalizer q (H.comp K) := by
  apply Real.log_le_log (boltzmannPartition_pos q _)
  apply Finset.sum_le_sum
  intro y _
  simp only [boltzmannWeight, neg_neg, entropy_comp K H g hg y]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (le_add_of_nonneg_right (conditionalEntropy_nonneg _ _))) (q.nonneg y)

theorem cost_le_width (b : ℕ) (h : bounded s b) : c ≤ n * Real.log b := by
  induction s with
  | single _ G _ _ =>
    simpa using (normalizer_le_width (K := G) b h)
  | @step _ _ _ _ _ _ q G f hf n H r c t ih =>
    change widthAtMost G b ∧ bounded t b at h
    have ha := normalizer_le_width (q := q) b h.1
    push_cast
    linarith [ih h.2]

theorem gap_le_width (b : ℕ) (h : bounded s b) :
    c - logNormalizer q K ≤ (n - 1 : ℝ) * Real.log b := by
  cases s with
  | single => simp
  | @step _ _ _ _ _ _ q G f hf n H r c t =>
    change widthAtMost G b ∧ bounded t b at h
    obtain ⟨g, hg⟩ := decoder t
    push_cast
    linarith [normalizer_le_comp (q := q) (K := G) H g hg, cost_le_width t b h.2]

end
end FEP.RefinementCascade
