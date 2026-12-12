module
public import FactorAxes
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-!
# Reading a factorized payload
An outcome table may depend on only a subset of the state factors. We can
recover that smaller table uniquely exactly when the full table is constant
on each fiber of restriction. The same test applies to every modality.
-/

namespace FEP.GnnFactorized.Representation

open FEP.GnnDocument FEP.GnnDenotation

variable {F : Type*} {S : F → Type*} {O : Type*}
variable (D : Set F)

/-- Restriction uses labels, including when different factors have different types. -/
def restrictState (s : ∀ f, S f) : (f : D) → S f := fun f => s f

/-- An explicit joint state supplies values on omitted axes. -/
noncomputable def complete (base : ∀ f, S f) (v : (f : D) → S f) : ∀ f, S f := by
  classical
  exact fun f => if h : f ∈ D then v ⟨f, h⟩ else base f

theorem restrict_complete (base : ∀ f, S f) (v : (f : D) → S f) :
    restrictState D (complete D base v) = v := by
  funext f
  simp [restrictState, complete, f.property]

def DependsOnly (a : O → (∀ f, S f) → ℝ) : Prop :=
  ∀ s t, restrictState D s = restrictState D t → ∀ o, a o s = a o t

def expand (b : O → ((f : D) → S f) → ℝ) (o : O) (s : ∀ f, S f) : ℝ :=
  b o (restrictState D s)

variable [Fintype O]

theorem expand_lawful {b : O → ((f : D) → S f) → ℝ} (hb : LikelihoodPayload b) :
    LikelihoodPayload (expand (S := S) D b) :=
  ⟨fun o s => hb.1 o (restrictState D s), fun s => hb.2 (restrictState D s)⟩

theorem unique_restriction (base : ∀ f, S f) (a : O → (∀ f, S f) → ℝ) :
    LikelihoodPayload a ∧ DependsOnly D a ↔
      ∃! b, LikelihoodPayload b ∧ expand (S := S) D b = a := by
  constructor
  · rintro ⟨ha, localTo⟩
    refine ⟨fun o v => a o (complete D base v), ⟨?_, ?_⟩, ?_⟩
    · exact ⟨fun o v => ha.1 o _, fun v => ha.2 _⟩
    · funext o s
      exact localTo _ s (restrict_complete D base _) o
    · rintro b ⟨_, rfl⟩
      funext o v
      simp [expand, restrict_complete]
  · rintro ⟨b, ⟨hb, rfl⟩, _⟩
    exact ⟨expand_lawful D hb, fun _ _ h o => congrArg (b o) h⟩

/-- A lawful deterministic sensor reporting the omitted bit. -/
def sensor (o : Bool) (s : Bool → Bool) : ℝ := if o = s true then 1 else 0

theorem sensor_law : LikelihoodPayload sensor := by
  constructor
  · intro o s
    unfold sensor
    split <;> simp
  · intro s
    simp [sensor]

theorem sensor_needs_axis : ¬ DependsOnly {false} sensor := by
  intro h
  have same : restrictState (S := fun _ => Bool) {false} id =
      restrictState {false} (fun _ => false) := by
    funext f
    exact f.property
  have bad := h id _ same true
  simp [sensor] at bad

/-- With no choice of action the only admissible habit is the unit mass. -/
theorem unit_habit (e : Unit → ℝ) : VectorLaw e ↔ e = fun _ => 1 := by
  constructor
  · intro he
    funext u
    cases u
    simpa using he.2
  · rintro rfl
    simp [VectorLaw]

/-- Finite log scores are converted explicitly before entering a payload. -/
noncomputable def preferences (c : O → ℝ) (o : O) : ℝ :=
  Real.exp (c o) / ∑ x, Real.exp (c x)

theorem preferences_law [Nonempty O] (c : O → ℝ) : VectorLaw (preferences c) := by
  have hz : 0 < ∑ x, Real.exp (c x) :=
    Finset.sum_pos (fun x _ => Real.exp_pos _) Finset.univ_nonempty
  refine ⟨fun x => (div_pos (Real.exp_pos _) hz).le, ?_⟩
  simp only [preferences, ← Finset.sum_div, div_self hz.ne']

theorem add_constant (c : O → ℝ) (k : ℝ) :
    preferences (fun x => c x + k) = preferences c := by
  funext o
  simp only [preferences, Real.exp_add, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (Real.exp_pos k).ne'

/-- A caller selects the exact bindings for this document's vocabulary. -/
def Matches (doc : GnnDocument) (required : List (String × String)) : Prop :=
  ∀ v t, (v, t) ∈ required → bindsTerm doc v t = true

theorem matches_single (doc : GnnDocument) (v t : String) :
    Matches doc [(v, t)] ↔ bindsTerm doc v t = true := by
  simp [Matches]

end FEP.GnnFactorized.Representation
