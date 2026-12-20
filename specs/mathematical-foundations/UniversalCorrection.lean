import PreferenceCorrection

/-!
# When can a single preference change preserve every policy contrast?

A two-policy model separates a revealing sensor from a constant one
without changing the outcome distribution. No choice of new preferences
can hide the resulting information loss.
-/

open FEP.ActiveInference FEP.DecisionRisk FEP.PolicyDistortion
  FEP.PreferenceCorrection ObservationLoss

namespace FEP.UniversalCorrection
noncomputable section

universe u
variable {Y : Type u} {Z A X : Type*} [Fintype Y] [Fintype Z] [Fintype A] [Fintype X]
  (q : FiniteLaw Y) (G : FiniteKernel Y Z)

/-- Apply a reporting channel and a specified preference on the new alphabet. -/
def replace (r : FiniteLaw Z) (M : GenerativeModel A X Y) : GenerativeModel A X Z :=
  { report M G with preferences := r }

def contrast (M : GenerativeModel A X Y) (a b : A) : ℝ :=
  expectedFreeEnergy M a - expectedFreeEnergy M b

/-- A correction works simultaneously for all policy pairs for which the
original score has finite preference cost. -/
theorem preserves_contrasts (read : Z → Y) (hd : Decodes G read)
    (M : GenerativeModel A X Y) (a b : A)
    (ha : Supports (predictedOutcome M a) M.preferences)
    (hb : Supports (predictedOutcome M b) M.preferences) :
    contrast (replace G (corrected M.preferences G) M) a b = contrast M a b := by
  change contrast (adjusted G M) a b = _
  rw [contrast, contrast, efe_adjusted G read hd M a ha,
    efe_adjusted G read hd M b hb, add_sub_add_right_eq_sub]

private def constantKernel {S T : Type*} [Fintype S] [Fintype T] (p : FiniteLaw T) :
    FiniteKernel S T where
  mass _ := p.mass
  nonneg _ := p.nonneg
  sum_one _ := p.sum_one

private theorem constant_predictive {S T : Type*} [Fintype S] [Fintype T]
    (a : FiniteLaw S) (p : FiniteLaw T) : (constantKernel p).predictive a = p := by
  apply FiniteLaw.ext_mass
  funext t
  simp only [FiniteKernel.predictive_mass, constantKernel, ← Finset.sum_mul,
    a.sum_one, one_mul]

variable [DecidableEq Y]

private def revealing : FiniteLaw (Option Y) where
  mass x := x.elim 0 q.mass
  nonneg x := by cases x with
    | none => exact le_rfl
    | some y => exact q.nonneg y
  sum_one := by simp [Fintype.sum_option, q.sum_one]

private def sensor : FiniteKernel (Option Y) Y where
  mass x := (x.elim q FiniteLaw.pointMass).mass
  nonneg x := (x.elim q FiniteLaw.pointMass).nonneg
  sum_one x := (x.elim q FiniteLaw.pointMass).sum_one

/-- Policy false selects a single state with noisy output law q.
Policy true selects a state distributed as q and reveals it exactly. -/
def witness : GenerativeModel Bool (Option Y) Y where
  initialState := FiniteLaw.pointMass none
  transition a := constantKernel (if a then revealing q else FiniteLaw.pointMass none)
  likelihood := sensor q
  preferences := q
  policyPrior := fairBoolLaw

private theorem states (a : Bool) :
    predictedState (witness q) a = if a then revealing q else FiniteLaw.pointMass none :=
  constant_predictive _ _

theorem matched_outcomes (a : Bool) : predictedOutcome (witness q) a = q := by
  rw [predictedOutcome, states]
  apply FiniteLaw.ext_mass
  funext y
  cases a <;> simp [witness, FiniteKernel.predictive_mass, Fintype.sum_option,
    sensor, revealing, FiniteLaw.pointMass]

private theorem independent_loss : informationLoss (witness q) G false = 0 := by
  rw [informationLoss_zero_iff, states]
  refine ⟨constantKernel q, fun x hx => ?_⟩
  cases x with
  | none => exact constant_predictive _ _
  | some y => simp [FiniteLaw.pointMass] at hx

/-- The contrast error of the witness does not depend on the new preferences. -/
theorem witness_error (r : FiniteLaw Z) (hr : Supports (G.predictive q) r) :
    (∀ a, Supports (predictedOutcome (replace G r (witness q)) a) r) ∧
      contrast (replace G r (witness q)) true false - contrast (witness q) true false =
      informationLoss (witness q) G true := by
  have hnew (a : Bool) : predictedOutcome (replace G r (witness q)) a = G.predictive q := by
    calc
      _ = G.predictive (predictedOutcome (witness q) a) :=
        FiniteKernel.predictive_comp _ _ _
      _ = _ := by rw [matched_outcomes]
  constructor
  · intro a
    rw [hnew]
    exact hr
  have hep (a : Bool) :
      epistemicValue (replace G r (witness q)) a = epistemicValue (report (witness q) G) a :=
    rfl
  have hi := independent_loss q G
  rw [informationLoss, sub_eq_zero] at hi
  simp only [contrast, expectedFreeEnergy, pragmaticCost, hnew, matched_outcomes, hep,
    informationLoss, hi]
  ring

private theorem decoder_of_zero (hq : ∀ y, 0 < q y)
    (h : informationLoss (witness q) G true = 0) : ∃ read, Decodes G read := by
  rw [informationLoss_zero_iff, states] at h
  obtain ⟨R, hR⟩ := h
  have positive (z : Z) : ∃ y, 0 < R z y := by
    have hs : 0 < ∑ y, R z y := by rw [R.sum_one]; norm_num
    obtain ⟨y, _, hy⟩ := (Finset.sum_pos_iff_of_nonneg (fun y _ => R.nonneg z y)).mp hs
    exact ⟨y, hy⟩
  choose read hread using positive
  refine ⟨read, fun y z hz => ?_⟩
  by_contra hne
  have he := hR (some y) (hq y)
  have hc := congrArg (fun p : FiniteLaw Y => p (read z)) he
  have hcomp : (G.comp (witness q).likelihood) (some y) z = G y z := by
    simp [FiniteKernel.comp, witness, sensor, FiniteLaw.pointMass]
  have hpos :
      0 < R.predictive ((G.comp (witness q).likelihood).row (some y)) (read z) := by
    rw [FiniteKernel.predictive_mass]
    apply (Finset.sum_pos_iff_of_nonneg (fun w _ => mul_nonneg
      ((G.comp (witness q).likelihood).nonneg (some y) w) (R.nonneg w (read z)))).mpr
    exact ⟨z, Finset.mem_univ z, mul_pos
      (hcomp.symm ▸ (G.nonneg y z).lt_of_ne (Ne.symm hz)) (hread z)⟩
  rw [hc] at hpos
  simp [witness, sensor, FiniteKernel.row, FiniteLaw.pointMass, hne] at hpos

theorem witness_exact_iff (hq : ∀ y, 0 < q y) (r : FiniteLaw Z)
    (hr : Supports (G.predictive q) r) :
    contrast (replace G r (witness q)) true false = contrast (witness q) true false ↔
      ∃ read, Decodes G read := by
  rw [← sub_eq_zero, (witness_error q G r hr).2]
  exact ⟨decoder_of_zero q G hq,
    fun ⟨read, hd⟩ => refinement_information (witness q) G read hd true⟩

/-- One fixed preference works for every finite model exactly when G has
a deterministic decoder. The reverse direction only needs the two-policy witness. -/
theorem universal_iff (hq : ∀ y, 0 < q y) :
    (∃ r, Supports (G.predictive q) r ∧
      ∀ (P : Type) (S : Type u) [Fintype P] [Fintype S] (M : GenerativeModel P S Y),
        M.preferences = q → ∀ a b, contrast (replace G r M) a b = contrast M a b) ↔
      ∃ read, Decodes G read := by
  constructor
  · rintro ⟨r, hr, h⟩
    exact (witness_exact_iff q G hq r hr).mp (h Bool (Option Y) (witness q) rfl true false)
  · rintro ⟨read, hd⟩
    refine ⟨corrected q G, corrected_support q G q (fun y _ => hq y), ?_⟩
    intro P S _ _ M he a b
    rw [← he]
    exact preserves_contrasts G read hd M a b (fun y _ => he.symm ▸ hq y)
      (fun y _ => he.symm ▸ hq y)

end
end FEP.UniversalCorrection
