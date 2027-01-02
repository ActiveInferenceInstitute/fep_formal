module
public import FepSketches.gnn_denotation_factorized

@[expose] public section

/-!
# Full factor axes for a factorized likelihood

A full order permits every dependent state tuple to be read and reconstructed.
Binary probes also detect every failure of the index bijection. This is an
opt-in refinement of factorized conformance. The underlying document format
and its representation of parameter strings are unchanged.
-/

namespace FEP.GnnFactorized

open FEP.GnnDocument FEP.GnnDenotation

variable {F M : Type*}

namespace Naming

/-- Every factor occurs and none occurs twice. No preferred order is imposed. -/
def HasFullFactorOrder (names : Naming F M) : Prop :=
  names.factorOrder.Nodup ∧ ∀ f, f ∈ names.factorOrder

/-- Executable for finite factor labels with decidable equality. -/
def checkFullOrder [Fintype F] [DecidableEq F] (names : Naming F M) : Bool :=
  decide (names.factorOrder.Nodup ∧ ∀ f, f ∈ names.factorOrder)

theorem checkFullOrder_eq_true [Fintype F] [DecidableEq F] (names : Naming F M) :
    names.checkFullOrder = true ↔ names.HasFullFactorOrder := by
  simp [checkFullOrder, HasFullFactorOrder]

theorem full_iff_bijective (names : Naming F M) :
    names.HasFullFactorOrder ↔ Function.Bijective names.factorOrder.get := by
  simp only [HasFullFactorOrder, List.nodup_iff_injective_get, List.mem_iff_get,
    Function.Bijective, Function.Surjective]

theorem full_iff_unique_position (names : Naming F M) :
    names.HasFullFactorOrder ↔ ∀ f, ∃! i, names.factorOrder.get i = f :=
  (full_iff_bijective names).trans (Function.bijective_iff_existsUnique _)

theorem full_iff_nodup_length [Fintype F] (names : Naming F M) :
    names.HasFullFactorOrder ↔
      names.factorOrder.Nodup ∧ names.factorOrder.length = Fintype.card F := by
  rw [full_iff_bijective, Fintype.bijective_iff_injective_and_card,
    List.nodup_iff_injective_get, Fintype.card_fin]

variable {source target : Naming F M}

theorem HasFullFactorOrder.iff_perm (h : source.HasFullFactorOrder) :
    target.HasFullFactorOrder ↔ source.factorOrder.Perm target.factorOrder := by
  constructor
  · intro k
    exact (List.perm_ext_iff_of_nodup h.1 k.1).2 fun f =>
      ⟨fun _ => k.2 f, fun _ => h.2 f⟩
  · intro p
    exact ⟨p.nodup_iff.mp h.1, fun f => p.mem_iff.mp (h.2 f)⟩

/-- A positional tuple retains the actual carrier of each factor. -/
abbrev Coordinates (names : Naming F M) (State : F → Type*) :=
  (i : Fin names.factorOrder.length) → State (names.factorOrder.get i)

def read (names : Naming F M) (State : F → Type*) (s : ∀ f, State f) :
    names.Coordinates State := fun i => s (names.factorOrder.get i)

/-- An inverse is *derived* from coverage and uniqueness. -/
noncomputable def HasFullFactorOrder.decode (h : source.HasFullFactorOrder)
    (State : F → Type*) : source.Coordinates State ≃ ((f : F) → State f) :=
  Equiv.piCongrLeft State (Equiv.ofBijective _ ((full_iff_bijective source).mp h))

theorem HasFullFactorOrder.decode_read (h : source.HasFullFactorOrder)
    (State : F → Type*) (s : ∀ f, State f) : h.decode State (source.read State s) = s :=
  (h.decode State).apply_symm_apply s

theorem HasFullFactorOrder.read_decode (h : source.HasFullFactorOrder)
    (State : F → Type*) (x : source.Coordinates State) :
    source.read State (h.decode State x) = x :=
  (h.decode State).symm_apply_apply x

/-- Boolean state labels suffice to detect any omission or repetition, even
when every state dimension would be identical. -/
theorem full_iff_lossless_bool (names : Naming F M) :
    names.HasFullFactorOrder ↔ Function.Bijective (names.read (fun _ => Bool)) := by
  classical
  constructor
  · intro h
    exact (h.decode (fun _ => Bool)).symm.bijective
  · intro h
    rw [full_iff_bijective]
    constructor
    · intro i j hij
      obtain ⟨s, hs⟩ := h.2 (fun k => decide (i = k))
      have he : names.read (fun _ => Bool) s i = names.read (fun _ => Bool) s j :=
        congrArg s hij
      rw [hs] at he
      simpa using he
    · intro f
      by_contra hmiss
      have he : names.read (fun _ => Bool) (fun g => decide (g = f)) =
          names.read (fun _ => Bool) (fun _ => false) := by
        funext i
        have hne : names.factorOrder.get i ≠ f := fun hi => hmiss ⟨i, hi⟩
        exact decide_eq_false hne
      have := congrFun (h.1 he) f
      simp at this

/-- Reindex a tuple by its factor labels, allowing unequal or dependent carriers. -/
noncomputable def reorder (h : source.HasFullFactorOrder) (k : target.HasFullFactorOrder)
    (State : F → Type*) : source.Coordinates State ≃ target.Coordinates State :=
  (h.decode State).trans (k.decode State).symm

theorem reorder_read (h : source.HasFullFactorOrder) (k : target.HasFullFactorOrder)
    (State : F → Type*) (s : ∀ f, State f) :
    reorder h k State (source.read State s) = target.read State s := by
  change target.read State (h.decode State (source.read State s)) = _
  rw [h.decode_read]

theorem decode_reorder (h : source.HasFullFactorOrder) (k : target.HasFullFactorOrder)
    (State : F → Type*) (x : source.Coordinates State) :
    k.decode State (reorder h k State x) = h.decode State x :=
  (k.decode State).apply_symm_apply (h.decode State x)

end Naming

section Conformance

variable {State : F → Type*} {Outcome : M → Type*} {Policy : F → Type*}
  [∀ f, Fintype (State f)] [∀ m, Fintype (Outcome m)] [∀ f, Fintype (Policy f)]
  {doc : GnnDocument} {names : Naming F M} {p : FactorizedPayload State Outcome Policy}

/-- Opt in without changing any existing conformance constructor. -/
structure FactorizedConforms.WithFullFactorOrder (doc : GnnDocument) (names : Naming F M)
    (p : FactorizedPayload State Outcome Policy) : Prop where
  base : FactorizedConforms doc names p
  full : names.HasFullFactorOrder

/-- The new check is executable given the original conformance proof. -/
theorem FactorizedConforms.withFull_iff_check (h : FactorizedConforms doc names p)
    [Fintype F] [DecidableEq F] :
    FactorizedConforms.WithFullFactorOrder doc names p ↔ names.checkFullOrder = true := by
  rw [Naming.checkFullOrder_eq_true]
  exact ⟨fun k => k.full, fun k => ⟨h, k⟩⟩

/-- Changing only the axis order leaves the old conformance test unchanged
exactly when it preserves the dimension list, provided there is a modality. -/
theorem FactorizedConforms.changeOrder_iff (h : FactorizedConforms doc names p)
    (m : M) (order : List F) :
    FactorizedConforms doc { names with factorOrder := order } p ↔
      names.factorOrder.map (fun f => Fintype.card (State f)) =
        order.map (fun f => Fintype.card (State f)) := by
  constructor
  · intro k
    exact (List.cons.inj (Option.some.inj ((h.declA m).symm.trans (k.declA m)))).2
  · intro he
    refine ⟨h.docWellFormed, ?_, h.declB, h.declC, h.declD, h.declE,
      h.paramA, h.paramB, h.paramC, h.paramD, h.paramE, h.lawful⟩
    intro i
    exact (h.declA i).trans (congrArg (fun xs => some (Fintype.card (Outcome i) :: xs)) he)

/-- A swap of unequal dimensions requires changing the declaration too.
A valid permutation alone cannot repair a stale shape. -/
theorem FactorizedConforms.reject_stale_swap (h : FactorizedConforms doc names p)
    (m : M) {f g : F} (order : names.factorOrder = [f, g])
    (hne : Fintype.card (State f) ≠ Fintype.card (State g)) :
    ¬FactorizedConforms doc { names with factorOrder := [g, f] } p := by
  intro k
  have he := (h.changeOrder_iff m [g, f]).mp k
  rw [order] at he
  exact hne (List.cons.inj he).1

/-- A full order guarantees a likelihood declaration with one state axis per
factor, independently of repeated cardinalities. -/
theorem FactorizedConforms.WithFullFactorOrder.rank [Fintype F]
    (h : FactorizedConforms.WithFullFactorOrder doc names p) (m : M) :
    (declDims doc (names.nameA m)).map List.length = some (Fintype.card F + 1) := by
  have len := ((Naming.full_iff_nodup_length names).mp h.full).2
  simp [h.base.declA, len]

variable [Fintype F] [DecidableEq F] [Fintype M] [DecidableEq M]

theorem FactorizedConforms.WithFullFactorOrder.joint
    (h : FactorizedConforms.WithFullFactorOrder doc names p) :
    LikelihoodPayload p.joint.aLikelihood ∧ KernelPayload p.joint.bTransition ∧
      VectorLaw p.joint.cPreferences ∧ VectorLaw p.joint.dInitialState ∧
      VectorLaw p.joint.eHabit :=
  h.base.joint

/-- Express a joint table in positional state coordinates. Policies remain
factor-indexed and outcomes remain modality-indexed. -/
noncomputable def FactorizedPayload.inOrder (p : FactorizedPayload State Outcome Policy)
    (h : names.HasFullFactorOrder) :
    DiscretePayload (names.Coordinates State) ((m : M) → Outcome m) ((f : F) → Policy f) where
  aLikelihood y x := p.joint.aLikelihood y (h.decode State x)
  bTransition x z u := p.joint.bTransition (h.decode State x) (h.decode State z) u
  cPreferences := p.joint.cPreferences
  dInitialState x := p.joint.dInitialState (h.decode State x)
  eHabit := p.joint.eHabit

/-- All five laws also hold on the positional state space. The proof uses the
derived bijection twice, for the next-state sum and the initial law. -/
theorem FactorizedConforms.WithFullFactorOrder.inOrder_lawful
    (h : FactorizedConforms.WithFullFactorOrder doc names p) :
    LikelihoodPayload (p.inOrder h.full).aLikelihood ∧
    KernelPayload (p.inOrder h.full).bTransition ∧
    VectorLaw (p.inOrder h.full).cPreferences ∧
    VectorLaw (p.inOrder h.full).dInitialState ∧ VectorLaw (p.inOrder h.full).eHabit := by
  obtain ⟨ha, hb, hc, hd, he⟩ := h.joint
  let e := h.full.decode State
  refine ⟨⟨fun y x => ha.1 y (e x), fun x => ha.2 (e x)⟩,
    ⟨fun x z u => hb.1 (e x) (e z) u, ?_⟩, hc, ⟨fun x => hd.1 (e x), ?_⟩, he⟩
  · intro u z
    exact (e.sum_comp (fun x => p.joint.bTransition x (e z) u)).trans (hb.2 u (e z))
  · exact (e.sum_comp p.joint.dInitialState).trans hd.2

omit [∀ f, Fintype (State f)] [∀ m, Fintype (Outcome m)] [∀ f, Fintype (Policy f)]
  [DecidableEq F] [DecidableEq M] in
/-- Transporting both state slots preserves transition entries. The same
coordinate change preserves the likelihood and initial mass pointwise. -/
theorem FactorizedPayload.reorder_entries {target : Naming F M}
    (p : FactorizedPayload State Outcome Policy)
    (h : names.HasFullFactorOrder) (k : target.HasFullFactorOrder)
    (x z : names.Coordinates State) (u : ∀ f, Policy f) (y : ∀ m, Outcome m) :
    let σ := Naming.reorder h k State
    (p.inOrder k).aLikelihood y (σ x) = (p.inOrder h).aLikelihood y x ∧
    (p.inOrder k).bTransition (σ x) (σ z) u = (p.inOrder h).bTransition x z u ∧
    (p.inOrder k).dInitialState (σ x) = (p.inOrder h).dInitialState x := by
  simp only [FactorizedPayload.inOrder, Naming.decode_reorder, and_self]

omit [∀ m, Fintype (Outcome m)] [∀ f, Fintype (Policy f)] [DecidableEq M] in
/-- Marginalizing the positional prior through the likelihood is invariant
under any full order, including permutations of equal-sized state carriers. -/
theorem FactorizedPayload.predict_inOrder
    (p : FactorizedPayload State Outcome Policy)
    (h : names.HasFullFactorOrder) (y : ∀ m, Outcome m) :
    (∑ x, (p.inOrder h).aLikelihood y x * (p.inOrder h).dInitialState x) =
      ∑ s, p.joint.aLikelihood y s * p.joint.dInitialState s :=
  (h.decode State).sum_comp fun s => p.joint.aLikelihood y s * p.joint.dInitialState s

end Conformance

namespace AxisExamples

def swapped : Naming Bool Unit := { twoFactorNaming with factorOrder := [true, false] }
def collision : Naming Bool Unit := { twoFactorNaming with factorOrder := [false, false] }
def duplicate : Naming Bool Unit := { twoFactorNaming with factorOrder := [false, true, true] }
def missingAxis : Naming Bool Unit := { twoFactorNaming with factorOrder := [false] }

theorem forward_valid :
    FactorizedConforms.WithFullFactorOrder twoFactorDoc twoFactorNaming twoFactorPayload :=
  (twoFactorConforms.withFull_iff_check).2 (by decide)

theorem swapped_valid :
    FactorizedConforms.WithFullFactorOrder twoFactorDoc swapped twoFactorPayload := by
  have base : FactorizedConforms twoFactorDoc swapped twoFactorPayload :=
    (twoFactorConforms.changeOrder_iff () [true, false]).2 rfl
  exact base.withFull_iff_check.mpr (by decide)

/-- This list contains every factor. Only uniqueness fails. -/
theorem duplicate_rejected :
    (∀ f, f ∈ duplicate.factorOrder) ∧ ¬duplicate.HasFullFactorOrder := by
  rw [← Naming.checkFullOrder_eq_true]
  decide

/-- This list contains no repetition. Only coverage fails. -/
theorem missing_rejected :
    missingAxis.factorOrder.Nodup ∧ ¬missingAxis.HasFullFactorOrder := by
  rw [← Naming.checkFullOrder_eq_true]
  decide

/-- The document, parameter strings and actual joint payload are unchanged.
Existing conformance succeeds on the wrong labels. The refinement rejects them. -/
theorem equal_cardinality_collision :
    FactorizedConforms twoFactorDoc collision twoFactorPayload ∧
    ¬FactorizedConforms.WithFullFactorOrder twoFactorDoc collision twoFactorPayload := by
  have base : FactorizedConforms twoFactorDoc collision twoFactorPayload :=
    (twoFactorConforms.changeOrder_iff () [false, false]).2 rfl
  exact ⟨base, fun h => (by decide : collision.checkFullOrder ≠ true)
    (base.withFull_iff_check.mp h)⟩

/-- Two different states collapse to one positional tuple on the bad order. -/
theorem collision_loses_state :
    let x : Bool → Bool := id
    let z : Bool → Bool := fun _ => false
    x ≠ z ∧ collision.read (fun _ => Bool) x = collision.read (fun _ => Bool) z := by
  constructor
  · intro he
    exact (by decide : true ≠ false) (congrFun he true)
  · funext i
    change Fin 2 at i
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> rfl

/-- A second lawful table for sensitivity tests. Its outcome reads only f0.
No claim is made about a numeric interpretation of document strings. -/
noncomputable def sensitive :
    FactorizedPayload (fun _ : Bool => Bool) (fun _ : Unit => Bool) (fun _ : Bool => Unit) :=
  { twoFactorPayload with aLikelihood := fun _ y x => if y = x false then 1 else 0 }

theorem sensitive_lawful : sensitive.Lawful := by
  refine ⟨fun _ => ⟨?_, ?_⟩, twoFactorPayload_lawful.bPayload,
    twoFactorPayload_lawful.cPayload, twoFactorPayload_lawful.dPayload,
    twoFactorPayload_lawful.ePayload⟩
  · intro y x
    simp only [sensitive]
    split <;> norm_num
  · intro x
    rw [Fintype.sum_bool]
    cases h : x false <;> simp [sensitive, h]

/-- The tuple [false,true] means different named states in the two orders. -/
theorem same_tuple :
    twoFactorNaming.read (fun _ => Bool) id = swapped.read (fun _ => Bool) Bool.not := by
  funext i
  change Fin 2 at i
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl <;> rfl

/-- At the same unpermuted pair [false,true], the mass from the actual
asymmetric prior changes. The sensitive table also flips its chosen outcome.
Permuting both coordinates restores the original likelihood. -/
theorem raw_swap_changes_entries :
    let x := twoFactorNaming.read (fun _ => Bool) id
    let σ := Naming.reorder forward_valid.full swapped_valid.full (fun _ => Bool)
    let y : Unit → Bool := fun _ => false
    (twoFactorPayload.inOrder forward_valid.full).dInitialState x = 3 / 8 ∧
    (twoFactorPayload.inOrder swapped_valid.full).dInitialState x = 1 / 8 ∧
    (sensitive.inOrder forward_valid.full).aLikelihood y x = 1 ∧
    (sensitive.inOrder swapped_valid.full).aLikelihood y x = 0 ∧
    (sensitive.inOrder swapped_valid.full).aLikelihood y (σ x) = 1 := by
  dsimp only
  rw [Naming.reorder_read]
  simp only [FactorizedPayload.inOrder, Naming.HasFullFactorOrder.decode_read]
  rw [same_tuple]
  simp only [Naming.HasFullFactorOrder.decode_read]
  norm_num [FactorizedPayload.joint, twoFactorPayload, sensitive, Fintype.prod_bool,
    Fintype.prod_unique]

end AxisExamples

end FEP.GnnFactorized
