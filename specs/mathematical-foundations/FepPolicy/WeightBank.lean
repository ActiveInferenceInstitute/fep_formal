import Std

/-!
Closed integer intervals of allowed weights. A finite list of points is a shared
bank. Each greedy step emits both a point and the interval which requires it.
This is the finite interval packing and piercing theorem (Gallai).
-/
namespace FEP.WeightBank

structure Span where
  lo : Nat
  hi : Nat
  valid : lo ≤ hi

def Inside (x : Nat) (s : Span) := s.lo ≤ x ∧ x ≤ s.hi

def Hits (xs : List Nat) (s : Span) := ∃ x, x ∈ xs ∧ Inside x s

def Covers (xs : List Nat) (ss : List Span) := ∀ s ∈ ss, Hits xs s

def Sub (ss ts : List Span) := ∀ s ∈ ss, s ∈ ts

def Apart : List Span → Prop
  | [] => True
  | p :: ps => (∀ s ∈ ps, p.hi < s.lo) ∧ Apart ps

def above {α : Type} (f : α → Nat) (k : Nat) : List α → List α
  | [] => []
  | x :: xs => if k < f x then x :: above f k xs else above f k xs

private theorem parts {α : Type} {x y : α} {ys : List α} (h : x ∈ y :: ys) :
    x = y ∨ x ∈ ys := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ t => exact Or.inr t

variable {α : Type} {f : α → Nat} {k : Nat} {xs : List α} {x : α}

theorem above_iff : x ∈ above f k xs ↔ x ∈ xs ∧ k < f x := by
  induction xs with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; cases h.1
  | cons y ys ih =>
    by_cases e : k < f y
    · rw [above,ite_eq_left e]
      constructor
      · intro h
        rcases parts h with rfl | t
        · exact ⟨.head _,e⟩
        · exact ⟨.tail _ (ih.mp t).1,(ih.mp t).2⟩
      · rintro ⟨h,a⟩
        rcases parts h with rfl | t
        · exact .head _
        · exact .tail _ (ih.mpr ⟨t,a⟩)
    · rw [above,ite_eq_right e]
      constructor
      · exact fun h => ⟨.tail _ (ih.mp h).1,(ih.mp h).2⟩
      · rintro ⟨h,a⟩
        rcases parts h with rfl | t
        · exact False.elim (e a)
        · exact ih.mpr ⟨t,a⟩

theorem size_le (f : α → Nat) (k : Nat) (xs : List α) :
    (above f k xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    rw [above]
    split
    · exact Nat.succ_le_succ ih
    · exact Nat.le_trans ih (Nat.le_succ _)

theorem size_lt (mem : x ∈ xs) (small : f x ≤ k) :
    (above f k xs).length < xs.length := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    rw [above]
    by_cases h : k < f y
    · rw [ite_eq_left h]
      rcases parts mem with e | t
      · exact False.elim (Nat.not_lt_of_ge (e ▸ small) h)
      · exact Nat.succ_lt_succ (ih t)
    · rw [ite_eq_right h]
      exact Nat.lt_succ_of_le (size_le f k ys)

private def least (d : Span) : List Span → Span
  | [] => d
  | x :: xs =>
    let a := least d xs
    if x.hi ≤ a.hi then x else a

private theorem least_spec (d : Span) (ss : List Span) :
    least d ss ∈ d :: ss ∧ ∀ s ∈ d :: ss, (least d ss).hi ≤ s.hi := by
  induction ss with
  | nil =>
    refine ⟨.head _,fun s h => ?_⟩
    cases h with
    | head => exact Nat.le_refl _
    | tail _ t => cases t
  | cons x xs ih =>
    have old : least d xs ∈ d :: x :: xs := by
      rcases parts ih.1 with e | t
      · exact e.symm ▸ List.Mem.head _
      · exact .tail _ (.tail _ t)
    have all (s : Span) (h : s ∈ d :: x :: xs) :
        s = x ∨ (least d xs).hi ≤ s.hi := by
      rcases parts h with rfl | t
      · exact Or.inr (ih.2 _ (.head _))
      rcases parts t with rfl | tt
      · exact Or.inl rfl
      · exact Or.inr (ih.2 _ (.tail _ tt))
    rw [least]
    by_cases h : x.hi ≤ (least d xs).hi
    · rw [ite_eq_left h]
      refine ⟨.tail _ (.head _),fun s t => ?_⟩
      rcases all s t with rfl | a
      · exact Nat.le_refl _
      · exact Nat.le_trans h a
    · rw [ite_eq_right h]
      refine ⟨old,fun s t => ?_⟩
      rcases all s t with rfl | a
      · exact Nat.le_of_not_ge h
      · exact a

def select : Nat → List Span → List Span
  | 0, _ => []
  | _+1, [] => []
  | n+1, s :: ss =>
    let a := least s ss
    a :: select n (above Span.lo a.hi (s::ss))

def pack (ss : List Span) := select ss.length ss

def keys : List Span → List Nat
  | [] => []
  | s :: ss => s.hi :: keys ss

theorem key_count (ss : List Span) : (keys ss).length = ss.length := by
  induction ss with
  | nil => rfl
  | cons s ss ih => exact congrArg Nat.succ ih

private theorem correct (n : Nat) (ss : List Span) (h : ss.length ≤ n) :
    Sub (select n ss) ss ∧ Apart (select n ss) ∧ Covers (keys (select n ss)) ss := by
  induction n generalizing ss with
  | zero =>
    cases ss with
    | nil => exact ⟨fun s t => t,True.intro,fun _ t => by cases t⟩
    | cons x xs => exact False.elim (Nat.not_succ_le_zero _ h)
  | succ n ih =>
    cases ss with
    | nil => exact ⟨fun s t => t,True.intro,fun _ t => by cases t⟩
    | cons d ds =>
      let a := least d ds
      let rest := above Span.lo a.hi (d::ds)
      have p := least_spec d ds
      have short : rest.length < (d::ds).length := size_lt p.1 a.valid
      obtain ⟨sub,sep,cover⟩ := ih rest (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le short h))
      change Sub (a :: select n rest) (d::ds) ∧
        Apart (a :: select n rest) ∧ Covers (a.hi :: keys (select n rest)) (d::ds)
      refine ⟨?_,⟨fun s t => (above_iff.mp (sub s t)).2,sep⟩,?_⟩
      · intro s t
        rcases parts t with rfl | e
        · exact p.1
        · exact (above_iff.mp (sub s e)).1
      · intro s t
        by_cases e : a.hi < s.lo
        · obtain ⟨x,mem,valid⟩ := cover s (above_iff.mpr ⟨t,e⟩)
          exact ⟨x,.tail _ mem,valid⟩
        · exact ⟨a.hi,.head _,Nat.le_of_not_lt e,p.2 _ t⟩

theorem pack_spec (ss : List Span) :
    Sub (pack ss) ss ∧ Apart (pack ss) ∧ Covers (keys (pack ss)) ss :=
  correct _ _ (Nat.le_refl _)

theorem lower {ps : List Span} {bank : List Nat} (sep : Apart ps) (cover : Covers bank ps) :
    ps.length ≤ bank.length := by
  induction ps generalizing bank with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    obtain ⟨x,hx,inside⟩ := cover p (.head _)
    have lt : (above id p.hi bank).length < bank.length := size_lt hx inside.2
    have tail : Covers (above id p.hi bank) ps := by
      intro s mem
      obtain ⟨y,hy,ok⟩ := cover s (.tail _ mem)
      exact ⟨y,above_iff.mpr ⟨hy,Nat.lt_of_lt_of_le (sep.1 _ mem) ok.1⟩,ok⟩
    exact Nat.le_trans (Nat.succ_le_succ (ih sep.2 tail)) lt

theorem optimal {ss : List Span} {bank : List Nat} (cover : Covers bank ss) :
    (pack ss).length ≤ bank.length :=
  lower (pack_spec ss).2.1 (fun s h => cover s ((pack_spec ss).1 s h))

theorem duality {ps ss : List Span} (sub : Sub ps ss) (sep : Apart ps) :
    ps.length ≤ (pack ss).length :=
  Nat.le_trans (lower sep (fun s h => (pack_spec ss).2.2 s (sub s h)))
    (Nat.le_of_eq (key_count _))

/-- Constructively recover one hit from the bank. -/
def route (s : Span) : List Nat → Nat
  | [] => 0
  | x :: xs => if s.lo ≤ x ∧ x ≤ s.hi then x else route s xs

theorem route_spec {s : Span} {bank : List Nat} (h : Hits bank s) :
    route s bank ∈ bank ∧ Inside (route s bank) s := by
  induction bank with
  | nil => obtain ⟨_,mem,_⟩ := h; cases mem
  | cons x xs ih =>
    rw [route]
    by_cases e : s.lo ≤ x ∧ x ≤ s.hi
    · rw [ite_eq_left e]; exact ⟨.head _,e⟩
    · rw [ite_eq_right e]
      obtain ⟨y,mem,ok⟩ := h
      rcases parts mem with rfl | t
      · exact False.elim (e ok)
      · have r := ih ⟨y,t,ok⟩; exact ⟨.tail _ r.1,r.2⟩

/-- Validate a proposed nonempty interval against an arbitrary finite Boolean
table. No assumption on monotonicity or contiguity is trusted. -/
def agree (accept : Nat → Bool) (s : Span) : Nat → Bool
  | 0 => accept 0 == decide (s.lo ≤ 0 ∧ 0 ≤ s.hi)
  | n+1 => agree accept s n && (accept (n+1) == decide (s.lo ≤ n+1 ∧ n+1 ≤ s.hi))

private theorem match_bit {s : Span} {r : Nat} {b : Bool}
    (h : (b == decide (s.lo ≤ r ∧ r ≤ s.hi)) = true) :
    b = true ↔ Inside r s := by
  unfold Inside
  have e := eq_of_beq h
  exact ⟨fun hb => of_decide_eq_true (e.symm.trans hb),
    fun hr => e.trans (decide_eq_true hr)⟩

private theorem and_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b
  · contradiction
  · contradiction
  · contradiction
  · exact ⟨rfl,rfl⟩

theorem agree_spec {accept : Nat → Bool} {s : Span} {n r : Nat}
    (h : agree accept s n = true) (hr : r ≤ n) : accept r = true ↔ Inside r s := by
  induction n with
  | zero =>
    cases Nat.eq_zero_of_le_zero hr
    exact match_bit h
  | succ n ih =>
    have b := and_true h
    rcases Nat.eq_or_lt_of_le hr with e | t
    · cases e
      exact match_bit b.2
    · exact ih b.1 (Nat.le_of_lt_succ t)

/-- A bank preserving zero can always use one extra entry. -/
def positive (ss : List Span) := above Span.lo 0 ss

def rank (ss : List Span) := (pack ss).length

theorem positive_le (ss : List Span) : rank (positive ss) ≤ rank ss :=
  duality (fun s h => (above_iff.mp ((pack_spec (positive ss)).1 s h)).1)
    (pack_spec _).2.1

theorem reserve (ss : List Span) :
    Covers (0 :: keys (pack (positive ss))) ss := by
  intro s h
  by_cases e : 0 < s.lo
  · obtain ⟨x,t,v⟩ := (pack_spec (positive ss)).2.2 s (above_iff.mpr ⟨h,e⟩)
    exact ⟨x,.tail _ t,v⟩
  · exact ⟨0,.head _,Nat.le_of_not_lt e,Nat.zero_le _⟩

theorem reserve_le (ss : List Span) : rank ss ≤ rank (positive ss) + 1 :=
  Nat.le_trans (optimal (reserve ss)) (Nat.succ_le_succ (Nat.le_of_eq (key_count _)))

theorem reserve_min {bank : List Nat} {ss : List Span} (h : Covers bank ss)
    (zero : 0 ∈ bank) : rank (positive ss) + 1 ≤ bank.length := by
  have smaller : Covers (above id 0 bank) (positive ss) := by
    intro s p
    have e := above_iff.mp p
    obtain ⟨x,t,v⟩ := h s e.1
    exact ⟨x,above_iff.mpr ⟨t,Nat.lt_of_lt_of_le e.2 v.1⟩,v⟩
  exact Nat.le_trans (Nat.succ_le_succ (optimal smaller)) (size_lt zero (Nat.le_refl _))

end FEP.WeightBank
