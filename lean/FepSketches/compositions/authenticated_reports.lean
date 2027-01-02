module
public import FepSketches.compositions.belief_pomdp

@[expose] public section

/-!
# A sequence gate for verified observations

A caller supplies a verification key, a stream identifier, and the next
expected sequence number. A rejected packet changes neither the cursor
nor the posterior. Processing another batch requires carrying both forward.

The verifier takes a complete typed message. Key provisioning, byte
encoding, the implementation of verification, and durable state are
external. The origin result assumes a per-message acceptance contract.
-/

namespace FEPComposed.AuthenticatedReports

open FEPComposed.BeliefPOMDP

structure Message (Y : Type*) where
  domain : ℕ
  seq : ℕ
  payload : Y

structure Packet (Y : Type*) (Sig : Type*) where
  message : Message Y
  signature : Sig

abbrev Verifier (Key : Type*) (Y : Type*) (Sig : Type*) :=
  Key → Message Y → Sig → Bool

variable {Key Y Sig Secret : Type*} (verify : Verifier Key Y Sig) (key : Key)

def eligible (domain start : ℕ) (p : Packet Y Sig) : Bool :=
  p.message.domain == domain && p.message.seq == start && verify key p.message p.signature

theorem eligible_iff (domain start : ℕ) (p : Packet Y Sig) :
    eligible verify key domain start p = true ↔
      p.message.domain = domain ∧ p.message.seq = start ∧ verify key p.message p.signature = true := by
  simp [eligible, and_assoc]

/-- Retain the input packets that actually advanced the stream. -/
def trace (domain : ℕ) : ℕ → List (Packet Y Sig) → List (Packet Y Sig)
  | _, [] => []
  | start, p :: ps =>
    if eligible verify key domain start p then p :: trace domain (start+1) ps
    else trace domain start ps

def accepted (domain start : ℕ) (ps : List (Packet Y Sig)) : List Y :=
  (trace verify key domain start ps).map (fun p ↦ p.message.payload)

/-- The next sequence number can be advanced without retaining a trace. -/
def cursor (domain start : ℕ) (ps : List (Packet Y Sig)) : ℕ :=
  ps.foldl (fun n p ↦ if eligible verify key domain n p then n+1 else n) start

theorem cursor_cons (domain start : ℕ) (p : Packet Y Sig) (ps : List (Packet Y Sig)) :
    cursor verify key domain start (p :: ps) =
      cursor verify key domain (if eligible verify key domain start p then start+1 else start) ps :=
  rfl

theorem accepted_cons (domain start : ℕ) (p : Packet Y Sig) (ps : List (Packet Y Sig))
    (h : eligible verify key domain start p = true) :
    accepted verify key domain start (p :: ps) =
      p.message.payload :: accepted verify key domain (start+1) ps := by
  simp [accepted, trace, h]

theorem rejected (domain start : ℕ) (p : Packet Y Sig) (ps : List (Packet Y Sig))
    (h : eligible verify key domain start p = false) :
    accepted verify key domain start (p :: ps) = accepted verify key domain start ps ∧
      cursor verify key domain start (p :: ps) = cursor verify key domain start ps := by
  simp [accepted, trace, cursor_cons, h]

theorem rejected_iff (domain start : ℕ) (p : Packet Y Sig) :
    eligible verify key domain start p = false ↔
      p.message.domain ≠ domain ∨ p.message.seq ≠ start ∨ verify key p.message p.signature = false := by
  simp only [eligible, Bool.and_eq_false_iff, beq_eq_false_iff_ne, or_assoc]

theorem trace_sublist (domain start : ℕ) (ps : List (Packet Y Sig)) :
    (trace verify key domain start ps).Sublist ps := by
  induction ps generalizing start with
  | nil => exact List.Sublist.refl []
  | cons p ps ih =>
    rw [trace]
    split
    · exact (ih (start+1)).cons_cons _
    exact (ih start).cons _

theorem length_le (domain start : ℕ) (ps : List (Packet Y Sig)) :
    (accepted verify key domain start ps).length ≤ ps.length := by
  rw [accepted, List.length_map]
  exact (trace_sublist verify key domain start ps).length_le

theorem cursor_eq (domain start : ℕ) (ps : List (Packet Y Sig)) :
    cursor verify key domain start ps = start + (accepted verify key domain start ps).length := by
  induction ps generalizing start with
  | nil => rfl
  | cons p ps ih =>
    rw [cursor_cons]
    cases h : eligible verify key domain start p
    · rw [ite_eq_right (by decide), (rejected verify key domain start p ps h).1, ih]
    rw [ite_eq_left rfl, accepted_cons verify key domain start p ps h, List.length_cons, ih]
    exact Nat.succ_add _ _

theorem cursor_bounds (domain start : ℕ) (ps : List (Packet Y Sig)) :
    start ≤ cursor verify key domain start ps ∧ cursor verify key domain start ps ≤ start + ps.length := by
  rw [cursor_eq]
  exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left (length_le verify key domain start ps) _⟩

theorem cursor_append (domain start : ℕ) (xs ys : List (Packet Y Sig)) :
    cursor verify key domain start (xs ++ ys) =
      cursor verify key domain (cursor verify key domain start xs) ys := by
  simp only [cursor, List.foldl_append]

theorem cursor_mono (domain start : ℕ) (xs ys : List (Packet Y Sig)) :
    cursor verify key domain start xs ≤ cursor verify key domain start (xs ++ ys) := by
  rw [cursor_append]
  exact (cursor_bounds verify key domain _ ys).1

theorem trace_append (domain start : ℕ) (xs ys : List (Packet Y Sig)) :
    trace verify key domain start (xs ++ ys) =
      trace verify key domain start xs ++
        trace verify key domain (cursor verify key domain start xs) ys := by
  induction xs generalizing start with
  | nil => rfl
  | cons p xs ih =>
    rw [List.cons_append, trace, trace, cursor_cons]
    split <;> simp only [List.cons_append, ih]

theorem accepted_append (domain start : ℕ) (xs ys : List (Packet Y Sig)) :
    accepted verify key domain start (xs ++ ys) =
      accepted verify key domain start xs ++
        accepted verify key domain (cursor verify key domain start xs) ys := by
  rw [accepted, trace_append, List.map_append]
  rfl

theorem ticks (domain start : ℕ) (ps : List (Packet Y Sig)) :
    (trace verify key domain start ps).map (fun p ↦ p.message.seq) =
      List.range' start (accepted verify key domain start ps).length := by
  induction ps generalizing start with
  | nil => rfl
  | cons p ps ih =>
    cases h : eligible verify key domain start p
    · rw [(rejected verify key domain start p ps h).1, trace, ite_eq_right (by simp [h]), ih]
    rw [accepted_cons verify key domain start p ps h, trace, ite_eq_left h, List.map_cons,
      List.length_cons, List.range'_succ, ih, ((eligible_iff verify key _ _ _).mp h).2.1]

theorem distinct_ticks (domain start : ℕ) (ps : List (Packet Y Sig)) :
    ((trace verify key domain start ps).map (fun p ↦ p.message.seq)).Nodup := by
  rw [ticks]
  generalize (accepted verify key domain start ps).length = n
  induction n generalizing start with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [List.range'_succ, List.nodup_cons]
    refine ⟨?_, ih _⟩
    intro hin
    obtain ⟨i, _, he⟩ := List.mem_range'.mp hin
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)) he

theorem cursor_order (domain a b : ℕ) (ps : List (Packet Y Sig)) (hab : a ≤ b) :
    cursor verify key domain a ps ≤ cursor verify key domain b ps := by
  induction ps generalizing a b with
  | nil => exact hab
  | cons p ps ih =>
    rw [cursor_cons, cursor_cons]
    apply ih
    rcases Nat.eq_or_lt_of_le hab with h|h
    · rw [h]
    split <;> split
    · exact Nat.succ_le_succ hab
    · exact h
    · exact Nat.le_succ_of_le hab
    · exact hab

theorem verified (domain start : ℕ) (ps : List (Packet Y Sig)) (p : Packet Y Sig)
    (hp : p ∈ trace verify key domain start ps) :
    p.message.domain = domain ∧ verify key p.message p.signature = true := by
  induction ps generalizing start with
  | nil => simp [trace] at hp
  | cons q ps ih =>
    rw [trace] at hp
    split at hp
    · rename_i hq
      rcases List.mem_cons.mp hp with h|h
      · subst p
        obtain ⟨hd, _, hv⟩ := (eligible_iff verify key _ _ _).mp hq
        exact ⟨hd, hv⟩
      exact ih _ h
    exact ih _ hp

theorem consumed_tick (domain start : ℕ) (ps : List (Packet Y Sig)) (p : Packet Y Sig)
    (hp : p ∈ trace verify key domain start ps) :
    start ≤ p.message.seq ∧ p.message.seq < cursor verify key domain start ps := by
  have ht := List.mem_map_of_mem (f := fun q : Packet Y Sig ↦ q.message.seq) hp
  rw [ticks] at ht
  obtain ⟨i, hi, he⟩ := List.mem_range'.mp ht
  rw [cursor_eq, he, Nat.one_mul]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi _⟩

/-- Any later packet with an already consumed sequence number is
discarded, even after intervening batches have advanced the cursor. -/
theorem duplicate_discarded (domain start : ℕ) (xs ys zs : List (Packet Y Sig))
    (p q : Packet Y Sig) (hp : p ∈ trace verify key domain start xs)
    (hq : q.message.seq = p.message.seq) :
    let next := cursor verify key domain start (xs ++ ys)
    accepted verify key domain next (q :: zs) = accepted verify key domain next zs ∧
      cursor verify key domain next (q :: zs) = cursor verify key domain next zs := by
  apply rejected
  apply (rejected_iff verify key _ _ _).mpr
  have hl := (consumed_tick verify key _ _ _ _ hp).2
  exact Or.inr (Or.inl (hq ▸ (hl.trans_le (cursor_mono verify key domain start xs ys)).ne))

variable (sign : Secret → Message Y → Sig) (sk : Secret)

/-- Form the complete typed messages for consecutive reports and
delegate the signature on each message to the supplied signer. -/
def signed (domain : ℕ) : ℕ → List Y → List (Packet Y Sig)
  | _, [] => []
  | start, y :: ys =>
    let m : Message Y := ⟨domain, start, y⟩
    ⟨m, sign sk m⟩ :: signed domain (start+1) ys

theorem signed_append (domain start : ℕ) (ys zs : List Y) :
    signed sign sk domain start (ys ++ zs) =
      signed sign sk domain start ys ++ signed sign sk domain (start + ys.length) zs := by
  induction ys generalizing start with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.cons_append, signed, List.length_cons, ih]
    rw [show start+1+ys.length = start+(ys.length+1) from Nat.succ_add _ _]

theorem signed_trace (complete : ∀ m, verify key m (sign sk m) = true)
    (domain start : ℕ) (ys : List Y) :
    trace verify key domain start (signed sign sk domain start ys) = signed sign sk domain start ys := by
  induction ys generalizing start with
  | nil => rfl
  | cons y ys ih =>
    rw [signed, trace, ite_eq_left, ih]
    exact (eligible_iff verify key _ _ _).mpr ⟨rfl, rfl, complete _⟩

theorem accepted_signed (complete : ∀ m, verify key m (sign sk m) = true)
    (domain start : ℕ) (ys : List Y) :
    accepted verify key domain start (signed sign sk domain start ys) = ys := by
  rw [accepted, signed_trace verify key sign sk complete]
  induction ys generalizing start with
  | nil => rfl
  | cons y ys ih =>
    rw [signed, List.map_cons, ih]

theorem cursor_signed (complete : ∀ m, verify key m (sign sk m) = true)
    (domain start : ℕ) (ys : List Y) :
    cursor verify key domain start (signed sign sk domain start ys) = start + ys.length := by
  rw [cursor_eq, accepted_signed verify key sign sk complete]

/-- A local assumption at the supplied verification key. This property
is independent of packet order, the initial cursor, and message delivery. -/
def IssuedOnly (issued : Message Y → Prop) :=
  ∀ (m : Message Y) (σ : Sig), verify key m σ = true → issued m

theorem origin_trace (issued : Message Y → Prop) (ha : IssuedOnly verify key issued)
    (domain start : ℕ) (ps : List (Packet Y Sig)) :
    ∀ p ∈ trace verify key domain start ps, issued p.message := by
  intro p hp
  exact ha _ _ (verified verify key domain start ps p hp).2

/-- The lookup may be partial. Only issued messages must agree with it. -/
theorem origin_payloads (issued : Message Y → Prop) (ha : IssuedOnly verify key issued)
    (source : ℕ → ℕ → Option Y)
    (hr : ∀ m, issued m → source m.domain m.seq = some m.payload)
    (domain start : ℕ) (ps : List (Packet Y Sig)) :
    (accepted verify key domain start ps).map some =
      (List.range' start (accepted verify key domain start ps).length).map (source domain) := by
  rw [← ticks verify key domain start ps, accepted, List.map_map, List.map_map]
  apply List.map_congr_left
  intro p hp
  have hv := (verified verify key domain start ps p hp).1
  have hs := hr _ (origin_trace verify key issued ha domain start ps p hp)
  rw [hv] at hs
  exact hs.symm

theorem origin_prefix (issued : Message Y → Prop) (ha : IssuedOnly verify key issued)
    (stream : ℕ → List Y)
    (hr : ∀ m, issued m → (stream m.domain)[m.seq]? = some m.payload)
    (domain start : ℕ) (ps : List (Packet Y Sig)) :
    (accepted verify key domain start ps).IsPrefix ((stream domain).drop start) := by
  rw [List.prefix_iff_getElem?]
  intro i hi
  have he := origin_payloads verify key issued ha (fun d n ↦ (stream d)[n]?) hr domain start ps
  have hv := congrArg (fun xs ↦ xs[i]?) he
  simp only [List.getElem?_map, List.getElem?_range' hi, List.getElem?_eq_getElem hi, Nat.one_mul,
    Option.map_some, Option.some.injEq] at hv
  rw [List.getElem?_drop]
  exact hv.symm

theorem origin_slice (issued : Message Y → Prop) (ha : IssuedOnly verify key issued)
    (stream : ℕ → List Y)
    (hr : ∀ m, issued m → (stream m.domain)[m.seq]? = some m.payload)
    (domain start : ℕ) (ps : List (Packet Y Sig)) :
    accepted verify key domain start ps =
      ((stream domain).drop start).take (cursor verify key domain start ps - start) := by
  rw [cursor_eq, Nat.add_sub_cancel_left]
  exact List.prefix_iff_eq_take.mp (origin_prefix verify key issued ha stream hr domain start ps)

/-- A full retransmission can start before the current cursor. Already
consumed positions do not advance the receiving stream again. -/
theorem stale_batch (domain start next : ℕ) (ys : List Y) (h : start + ys.length ≤ next) :
    accepted verify key domain next (signed sign sk domain start ys) = [] := by
  induction ys generalizing start with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.length_cons] at h
    let m : Message Y := ⟨domain, start, y⟩
    have hr : eligible verify key domain next ⟨m, sign sk m⟩ = false := by
      apply (rejected_iff verify key _ _ _).mpr
      have hlt : start < next := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right _ _)) h
      exact Or.inr (Or.inl (Nat.ne_of_lt hlt))
    rw [signed]
    rw [Nat.add_succ, ← Nat.succ_add] at h
    exact (rejected verify key domain next _ _ hr).1.trans (ih (start+1) h)

/-- After an arbitrary transmission whose accepted payloads form a prefix,
a complete consecutive redelivery fills in exactly the missing suffix.
The prefix condition follows from origin_prefix for a recorded stream. -/
theorem accepted_recovery (complete : ∀ m, verify key m (sign sk m) = true)
    (domain start : ℕ) (ps : List (Packet Y Sig)) (ys : List Y)
    (hp : (accepted verify key domain start ps).IsPrefix ys) :
    accepted verify key domain start (ps ++ signed sign sk domain start ys) = ys := by
  obtain ⟨zs, rfl⟩ := hp
  rw [accepted_append, signed_append, accepted_append, cursor_eq, cursor_eq,
    stale_batch verify key sign sk _ _ _ _ le_rfl, List.length_nil, Nat.add_zero,
    List.nil_append, accepted_signed verify key sign sk complete]

variable {S U : Type*} [Fintype S] [TopologicalSpace U] [Fintype Y]
  (D : System S U Y) (act : Belief S → U) (b : Belief S)

/-- Choose the action on the current belief and assimilate one report
per accepted tick. The action can change after every observation. -/
noncomputable def observe (ys : List Y) : Belief S :=
  ys.foldl (fun x y ↦ posterior D x (act x) y) b

theorem observe_cons (y : Y) (ys : List Y) :
    observe D act b (y :: ys) = observe D act (posterior D b (act b) y) ys := rfl

theorem observe_append (ys zs : List Y) :
    observe D act b (ys ++ zs) = observe D act (observe D act b ys) zs := by
  simp only [observe, List.foldl_append]

theorem observe_batches (domain start : ℕ) (xs ys : List (Packet Y Sig)) :
    observe D act b (accepted verify key domain start (xs ++ ys)) =
      observe D act (observe D act b (accepted verify key domain start xs))
        (accepted verify key domain (cursor verify key domain start xs) ys) := by
  rw [accepted_append, observe_append]

theorem observe_signed (complete : ∀ m, verify key m (sign sk m) = true)
    (domain start : ℕ) (ys : List Y) :
    observe D act b (accepted verify key domain start (signed sign sk domain start ys)) =
      observe D act b ys := by
  rw [accepted_signed verify key sign sk complete]

theorem observe_origin (issued : Message Y → Prop) (ha : IssuedOnly verify key issued)
    (stream : ℕ → List Y)
    (hr : ∀ m, issued m → (stream m.domain)[m.seq]? = some m.payload)
    (domain start : ℕ) (ps : List (Packet Y Sig)) :
    observe D act b (accepted verify key domain start ps) =
      observe D act b (((stream domain).drop start).take (cursor verify key domain start ps - start)) := by
  rw [origin_slice verify key issued ha stream hr]

/-- A single pass needs just a cursor and a posterior. The input packet
is checked before making a choice or updating the belief. -/
noncomputable def advance (domain : ℕ) (state : ℕ × Belief S) (p : Packet Y Sig) :
    ℕ × Belief S :=
  if eligible verify key domain state.1 p then
    (state.1 + 1, posterior D state.2 (act state.2) p.message.payload)
  else state

noncomputable def consume (domain start : ℕ) (ps : List (Packet Y Sig)) : ℕ × Belief S :=
  ps.foldl (advance verify key D act domain) (start, b)

theorem advance_rejected (domain start : ℕ) (p : Packet Y Sig)
    (h : eligible verify key domain start p = false) :
    advance verify key D act domain (start,b) p = (start,b) := by
  simp only [advance, h, Bool.false_eq_true, ↓reduceIte]

theorem consume_append (domain start : ℕ) (xs ys : List (Packet Y Sig)) :
    let state := consume verify key D act b domain start xs
    consume verify key D act b domain start (xs ++ ys) =
      consume verify key D act state.2 domain state.1 ys := by
  simp only [consume, List.foldl_append]

theorem consume_eq (domain start : ℕ) (ps : List (Packet Y Sig)) :
    consume verify key D act b domain start ps =
      (cursor verify key domain start ps, observe D act b (accepted verify key domain start ps)) := by
  induction ps generalizing start b with
  | nil => rfl
  | cons p ps ih =>
    have he : consume verify key D act b domain start (p :: ps) =
        let state := advance verify key D act domain (start,b) p
        consume verify key D act state.2 domain state.1 ps := rfl
    rw [he]
    cases h : eligible verify key domain start p
    · obtain ⟨hy,hc⟩ := rejected verify key domain start p ps h
      rw [hy, hc, advance_rejected verify key D act b domain start p h]
      exact ih _ _
    rw [accepted_cons verify key domain start p ps h, cursor_cons, ite_eq_left h, observe_cons]
    simp only [advance, h, ↓reduceIte]
    exact ih _ _

theorem consume_signed (complete : ∀ m, verify key m (sign sk m) = true)
    (domain start : ℕ) (ys : List Y) :
    consume verify key D act b domain start (signed sign sk domain start ys) =
      (start + ys.length, observe D act b ys) := by
  rw [consume_eq, cursor_signed verify key sign sk complete,
    accepted_signed verify key sign sk complete]

theorem consume_duplicate (domain start : ℕ) (xs ys zs : List (Packet Y Sig))
    (p q : Packet Y Sig) (hp : p ∈ trace verify key domain start xs)
    (hq : q.message.seq = p.message.seq) :
    consume verify key D act b domain start ((xs ++ ys) ++ q :: zs) =
      consume verify key D act b domain start ((xs ++ ys) ++ zs) := by
  obtain ⟨hy,hc⟩ := duplicate_discarded verify key domain start xs ys zs p q hp hq
  rw [consume_eq, consume_eq, cursor_append, cursor_append verify key domain start (xs ++ ys) zs,
    accepted_append, accepted_append verify key domain start (xs ++ ys) zs, hy, hc]

theorem consume_recovery (complete : ∀ m, verify key m (sign sk m) = true)
    (domain start : ℕ) (ps : List (Packet Y Sig)) (ys : List Y)
    (hp : (accepted verify key domain start ps).IsPrefix ys) :
    consume verify key D act b domain start (ps ++ signed sign sk domain start ys) =
      (start + ys.length, observe D act b ys) := by
  rw [consume_eq, cursor_eq, accepted_recovery verify key sign sk complete domain start ps ys hp]

end FEPComposed.AuthenticatedReports
