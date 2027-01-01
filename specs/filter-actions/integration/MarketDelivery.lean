import MarketPackets

/-!
# Recovery with a finite sequence field

Completeness is required only for valid domain and sequence fields. The
cursor may advance to 2^64 after the final valid tick. The proof allows
arbitrary initial byte strings whose accepted payloads form a prefix of
the intended list. Delivering the entire signed list once then suffices.
-/

namespace FilterActions.MarketDelivery

open FEPComposed FEPComposed.SignedMarket FEPComposed.MarketSensor
open FEPComposed.ReportCodec FEPComposed.AuthenticatedReports FEPComposed.ContinuousGate

noncomputable section

variable {Key Secret : Type*} (check : Key → Bytes → Bytes → Bool) (key : Key)
    (sign : Secret → Bytes → Bytes) (sk : Secret)

def typed (s : Secret) (m : Message Bool) := sign s (body m)

def transmit (d s : ℕ) (ys : List Bool) : List Bytes :=
  (signed (typed sign) sk d s ys).map fun p ↦ body p.message ++ p.signature

theorem tail_bound (s : ℕ) (x : Bool) (xs : List Bool)
    (h : s + (x :: xs).length ≤ 2^64) :
    s < 2^64 ∧ s + 1 + xs.length ≤ 2^64 := by
  rw [List.length_cons] at h
  omega

theorem suffix_bound (s : ℕ) (xs ys : List Bool)
    (h : s + (xs ++ ys).length ≤ 2^64) :
    s + xs.length + ys.length ≤ 2^64 := by
  simp only [List.length_append] at h
  omega

variable (width : ∀ m, valid m → (typed sign sk m).length = 64)
    (complete : ∀ m, valid m → check key (body m) (typed sign sk m) = true)
    (d : ℕ) (hd : d < 2^64) (s : ℕ)

include width hd in
theorem parse_transmit (ys : List Bool) (h : s + ys.length ≤ 2^64) :
    (transmit sign sk d s ys).filterMap packet = signed (typed sign) sk d s ys := by
  unfold transmit
  induction ys generalizing s with
  | nil => rfl
  | cons y ys ih =>
    have ht := tail_bound s y ys h
    let m : Message Bool := ⟨d,s,y⟩
    have hv : valid m := ⟨hd,ht.1⟩
    have hp : packet (body m ++ typed sign sk m) = some ⟨m,typed sign sk m⟩ :=
      (packet_iff _ _ _).mpr ⟨hv,width m hv,rfl⟩
    simp only [signed,List.map_cons,List.filterMap_cons,ih _ ht.2]
    rw [hp]

include complete hd in
theorem typed_delivery (ys : List Bool) (h : s + ys.length ≤ 2^64) :
    accepted (verifier check) key d s (signed (typed sign) sk d s ys) = ys := by
  induction ys generalizing s with
  | nil => rfl
  | cons y ys ih =>
    have ht := tail_bound s y ys h
    let m : Message Bool := ⟨d,s,y⟩
    have hv : valid m := ⟨hd,ht.1⟩
    have he : eligible (verifier check) key d s ⟨m,typed sign sk m⟩ = true :=
      (eligible_iff _ _ _ _ _).mpr ⟨rfl,rfl,
        (ReportCodec.verified _ _ _ _).mpr ⟨hv,complete m hv⟩⟩
    rw [signed, accepted_cons _ _ _ _ _ _ he, ih _ ht.2]

include width complete hd

theorem redelivery (ps : List Bytes) (ys : List Bool) (h : s + ys.length ≤ 2^64)
    (hp : (reports check key d s ps).IsPrefix ys) :
    reports check key d s (ps ++ transmit sign sk d s ys) = ys := by
  obtain ⟨zs,rfl⟩ := hp
  rw [reports,List.filterMap_append,parse_transmit sign sk width d hd s _ h]
  unfold reports at *
  rw [accepted_append,signed_append,accepted_append,cursor_eq,cursor_eq,
    stale_batch _ _ _ _ _ _ _ _ le_rfl,List.length_nil,Nat.add_zero,List.nil_append,
    typed_delivery check key sign sk complete d hd _ _ (suffix_bound s _ _ h)]

theorem recovery (ps : List Bytes) (ys : List Bool) (h : s + ys.length ≤ 2^64)
    (hp : (reports check key d s ps).IsPrefix ys) (k : State → Intensity) (b : State) :
    receive check key d s (ps ++ transmit sign sk d s ys) k b =
      (s+ys.length, observe SignedMarket.sensor k b ys) := by
  have hr := redelivery check key sign sk width complete d hd s ps ys h hp
  rw [received,hr,nextTick,cursor_eq]
  unfold reports at hr
  rw [hr]

omit width complete hd in
theorem no_progress (ps : List Bytes) (k : State → Intensity) (b : State) :
    receive check key d (2^64) ps k b = (2^64,b) := by
  induction ps with
  | nil => rfl
  | cons raw ps ih =>
    cases he : packet raw with
    | none => exact (malformed check key d _ ps raw he k b).trans ih
    | some p =>
      exact (rejected_packet check key d _ ps raw p he
        (exhausted check key _ _ le_rfl p) k b).trans ih

end

end FilterActions.MarketDelivery
