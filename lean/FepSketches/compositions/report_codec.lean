module
public import FepSketches.compositions.authenticated_reports

@[expose] public section

/-!
# Signed report body and the verifier interface

The wire format uses the ASCII domain separator `fep_formal/report/bool/v1`
followed by NUL, two unsigned 64-bit big-endian integers, then byte 0 or 1.
The signature is supplied separately. The verifier implementation is an
external parameter. No natural number is silently truncated on admission.
-/

namespace FEPComposed.ReportCodec

open FEPComposed.AuthenticatedReports

abbrev Octet := Fin 256
abbrev Bytes := List Octet

def tag : Bytes :=
  [102,101,112,95,102,111,114,109,97,108,47,114,101,112,111,114,116,47,98,111,111,108,47,118,49,0]

def little : ℕ → ℕ → Bytes
  | 0, _ => []
  | k+1, n => ⟨n % 256, Nat.mod_lt n (by decide)⟩ :: little k (n / 256)

def number : Bytes → ℕ
  | [] => 0
  | b :: bs => b.val + 256 * number bs

theorem byte_tail (n k : ℕ) (hn : n < 256^(k+1)) : n / 256 < 256^k := by
  rw [pow_succ] at hn
  exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr hn

theorem decode_little (k n : ℕ) (hn : n < 256^k) : number (little k n) = n := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at hn
    exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hn)).symm
  | succ k ih =>
    rw [little, number, ih _ (byte_tail n k hn)]
    exact Nat.mod_add_div n 256

theorem little_length (k n : ℕ) : (little k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [little, List.length_cons, ih]

def word (n : ℕ) := (little 8 n).reverse

theorem word_length (n : ℕ) : (word n).length = 8 := by
  rw [word, List.length_reverse, little_length]

theorem read_word (n : ℕ) (h : n < 2^64) : number (word n).reverse = n := by
  rw [word,List.reverse_reverse]
  exact decode_little 8 n h

def valid (m : Message Bool) : Prop := m.domain < 2^64 ∧ m.seq < 2^64

instance (m : Message Bool) : Decidable (valid m) := by unfold valid; infer_instance

def body (m : Message Bool) : Bytes :=
  tag ++ (word m.domain ++ (word m.seq ++ [if m.payload then 1 else 0]))

def encode (m : Message Bool) := if valid m then some (body m) else none

def fields (bs : Bytes) : Message Bool :=
  let ds := bs.drop 26
  let ns := ds.drop 8
  ⟨number (ds.take 8).reverse, number (ns.take 8).reverse, ns.drop 8 == [1]⟩

def decode (bs : Bytes) :=
  if encode (fields bs) = some bs then some (fields bs) else none

theorem body_length (m : Message Bool) : (body m).length = 43 := by
  simp only [body, List.length_append, word_length]
  rfl

theorem split_word (n : ℕ) (ys : Bytes) :
    (word n ++ ys).take 8 = word n ∧ (word n ++ ys).drop 8 = ys := by
  rw [← word_length n]
  exact ⟨List.take_left, List.drop_left⟩

theorem fields_body (m : Message Bool) (h : valid m) : fields (body m) = m := by
  have ht (xs : Bytes) : (tag ++ xs).drop 26 = xs := by
    change (tag ++ xs).drop tag.length = xs
    exact List.drop_left
  unfold fields body
  simp only [ht, (split_word _ _).1, (split_word _ _).2, read_word m.domain h.1,
    read_word m.seq h.2]
  cases m with
  | mk d s y => cases y <;> rfl

theorem roundtrip (m : Message Bool) (h : valid m) : decode (body m) = some m := by
  simp only [decode, fields_body m h, encode, h, ↓reduceIte]

theorem canonical (bs : Bytes) (m : Message Bool) :
    decode bs = some m ↔ valid m ∧ bs = body m := by
  constructor
  · unfold decode
    split
    · rename_i h
      intro he
      cases Option.some.inj he
      unfold encode at h
      split at h
      · exact ⟨by assumption,(Option.some.inj h).symm⟩
      contradiction
    simp
  rintro ⟨h,rfl⟩
  exact roundtrip m h

theorem body_injective (m n : Message Bool) (hm : valid m) (hn : valid n)
    (h : body m = body n) : m = n := by
  -- Compare the two fixed-width words, then the final payload byte.
  have word_inj (a b : ℕ) (ha : a < 2^64) (hb : b < 2^64)
      (xs ys : Bytes) (he : word a ++ xs = word b ++ ys) : a = b ∧ xs = ys := by
    have hw := congrArg (List.take 8) he
    rw [(split_word _ _).1, (split_word _ _).1] at hw
    rw [hw] at he
    exact ⟨(read_word a ha).symm.trans ((congrArg (fun w => number w.reverse) hw).trans
      (read_word b hb)), List.append_cancel_left he⟩
  have he := List.append_cancel_left (show tag ++ _ = tag ++ _ from h)
  obtain ⟨hd, hs⟩ := word_inj _ _ hm.1 hn.1 _ _ he
  obtain ⟨ht, hp⟩ := word_inj _ _ hm.2 hn.2 _ _ hs
  cases m with
  | mk d s y =>
    cases n with
    | mk d' s' y' =>
      change d = d' at hd
      change s = s' at ht
      subst d' s'
      have hb := congrArg Fin.val (List.cons.inj hp).1
      cases y <;> cases y' <;> first | rfl | exact (Nat.zero_ne_one hb).elim |
        exact (Nat.zero_ne_one hb.symm).elim

/-- Exactly 43 bytes of signed content and a 64-byte signature. -/
def packet (bs : Bytes) : Option (Packet Bool Bytes) :=
  if bs.length = 107 then (decode (bs.take 43)).map fun m ↦ ⟨m,bs.drop 43⟩ else none

theorem packet_iff (bs : Bytes) (m : Message Bool) (sig : Bytes) :
    packet bs = some ⟨m,sig⟩ ↔ valid m ∧ sig.length = 64 ∧ bs = body m ++ sig := by
  constructor
  · unfold packet
    split
    · rename_i h
      cases he : decode (bs.take 43) with
      | none => simp
      | some v =>
        simp only [Option.map_some, Option.some.injEq, Packet.mk.injEq]
        rintro ⟨rfl,rfl⟩
        obtain ⟨hv,ht⟩ := (canonical _ _).mp he
        exact ⟨hv,by rw [List.length_drop,h],by rw [← ht,List.take_append_drop]⟩
    simp
  rintro ⟨hv,hs,rfl⟩
  have ht : (body m ++ sig).take 43 = body m := by
    rw [← body_length m]
    exact List.take_left
  have hd : (body m ++ sig).drop 43 = sig := by
    rw [← body_length m]
    exact List.drop_left
  simp only [packet,List.length_append,body_length,hs,ht,hd,roundtrip m hv]
  rfl

variable {Key Sig : Type*} (check : Key → Bytes → Sig → Bool) (key : Key)

def verifier : Verifier Key Bool Sig :=
  fun k m sig ↦ if valid m then check k (body m) sig else false

theorem verified (m : Message Bool) (sig : Sig) :
    verifier check key m sig = true ↔ valid m ∧ check key (body m) sig = true := by
  by_cases h : valid m <;> simp [verifier,h]

theorem exhausted (d s : ℕ) (h : 2^64 ≤ s) (p : Packet Bool Sig) :
    eligible (verifier check) key d s p = false := by
  rw [Bool.eq_false_iff, ne_eq, eligible_iff, verified]
  rintro ⟨_,he,⟨_,hs⟩,_⟩
  exact (not_lt_of_ge h) (he ▸ hs)

theorem cursor_bound (d s : ℕ) (hs : s ≤ 2^64) (ps : List (Packet Bool Sig)) :
    cursor (verifier check) key d s ps ≤ 2^64 := by
  induction ps generalizing s with
  | nil => exact hs
  | cons p ps ih =>
    rw [cursor_cons]
    apply ih
    split
    · rename_i h
      obtain ⟨_, he, hv⟩ := (eligible_iff _ _ _ _ _).mp h
      have hseq := ((verified check key _ _).mp hv).1.2
      exact Nat.succ_le_of_lt (he ▸ hseq)
    exact hs

/-- An external contract about issued bytes lifts to the typed verifier. -/
theorem only_issued (issued : Message Bool → Prop)
    (hc : ∀ bs sig, check key bs sig = true → ∃ m, valid m ∧ issued m ∧ bs = body m) :
    IssuedOnly (verifier check) key issued := by
  intro m sig h
  obtain ⟨hm,hs⟩ := (verified check key m sig).mp h
  obtain ⟨n,hn,hi,he⟩ := hc _ _ hs
  rwa [body_injective m n hm hn he]

end FEPComposed.ReportCodec
