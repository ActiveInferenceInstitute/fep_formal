import FepPolicy.RealGate
import FepPolicy.WeightBank

/-! Compile a list of real constraints to an optimal common finite grid bank.
None denotes infeasibility on this grid. The empty family returns some []. -/
namespace FEP.GridBank
open FEP.RealGate FEP.WeightBank

def bit (w : Window) (n r : Nat) : Bool :=
  if h : 0 < n ∧ r ≤ n then accept w ⟨r,n,h.1,h.2⟩ else false

theorem real_test (w : Window) (n r : Nat) : bit w n r = true ↔
    ∃ h : 0 < n ∧ r ≤ n, Safe w (point ⟨r,n,h.1,h.2⟩) := by
  unfold bit
  split
  · rename_i h
    exact ⟨fun t => ⟨h,(RealGate.refine _ _).mp t⟩,fun ⟨_,ok⟩ => (RealGate.refine _ _).mpr ok⟩
  · rename_i e
    exact ⟨fun t => by contradiction,fun ⟨h,_⟩ => False.elim (e h)⟩

def Between (f : Nat → Bool) :=
  ∀ i j k, i ≤ j → j ≤ k → f i = true → f k = true → f j = true

theorem contiguous (w : Window) (n : Nat) : Between (bit w n) := by
  intro i j k ij jk left right
  obtain ⟨hi,l⟩ := (real_test _ _ _).mp left
  obtain ⟨hk,r⟩ := (real_test _ _ _).mp right
  let hj := Nat.le_trans jk hk.2
  let x : Tick := ⟨i,n,hi.1,hi.2⟩
  let y : Tick := ⟨j,n,hi.1,hj⟩
  let z : Tick := ⟨k,n,hk.1,hk.2⟩
  have b := accepted.mp ((RealGate.refine w x).mpr l)
  have d := accepted.mp ((RealGate.refine w z).mpr r)
  have xy : Le x y := Nat.mul_le_mul_right n ij
  have yz : Le y z := Nat.mul_le_mul_right n jk
  exact (real_test _ _ _).mpr ⟨⟨hi.1,hj⟩,(RealGate.refine w y).mp
    (accepted.mpr ⟨w.lower.mono xy b.1,high_mono yz d.2⟩)⟩

def member (a : Option Span) (r : Nat) : Prop :=
  match a with
  | none => False
  | some s => Inside r s

def add (k : Nat) : Option Span → Option Span
  | none => some ⟨k,k,Nat.le_refl _⟩
  | some s => some ⟨min s.lo k,k,Nat.min_le_right _ _⟩

def scan (f : Nat → Bool) : Nat → Option Span
  | 0 => if f 0 then add 0 none else none
  | k+1 => if f (k+1) then add (k+1) (scan f k) else scan f k

private theorem inserted {f : Nat → Bool} (linear : Between f) (a : Option Span)
    (k : Nat) (yes : f k = true) (old : ∀ i, member a i ↔ i < k ∧ f i = true) (r : Nat) :
    member (add k a) r ↔ r ≤ k ∧ f r = true := by
  cases a with
  | none =>
    constructor
    · intro h
      have e : k = r := Nat.le_antisymm h.1 h.2
      exact ⟨h.2,e ▸ yes⟩
    · rintro ⟨le,hit⟩
      exact ⟨Nat.le_of_not_lt (fun lt => (old _).mpr ⟨lt,hit⟩),le⟩
  | some s =>
    have l := (old s.lo).mp ⟨Nat.le_refl _,s.valid⟩
    change (min s.lo k ≤ r ∧ r ≤ k) ↔ _
    rw [Nat.min_eq_left (Nat.le_of_lt l.1)]
    constructor
    · exact fun h => ⟨h.2,linear _ _ _ h.1 h.2 l.2 yes⟩
    · rintro ⟨le,hit⟩
      rcases Nat.eq_or_lt_of_le le with e | lt
      · cases e; exact ⟨Nat.le_of_lt l.1,le⟩
      · exact ⟨((old r).mpr ⟨lt,hit⟩).1,le⟩

theorem scanned {f : Nat → Bool} (linear : Between f) (n r : Nat) :
    member (scan f n) r ↔ r ≤ n ∧ f r = true := by
  induction n generalizing r with
  | zero =>
    rw [scan]
    split
    · rename_i h
      exact inserted linear none 0 h (fun i =>
        ⟨fun e => False.elim e,fun t => Nat.not_lt_zero i t.1⟩) r
    · rename_i no
      refine ⟨fun e => False.elim e,fun h => ?_⟩
      have z := Nat.eq_zero_of_le_zero h.1
      exact no (z ▸ h.2)
  | succ k ih =>
    rw [scan]
    split
    · rename_i h
      exact inserted linear _ _ h (fun i => (ih i).trans
        (and_congr ⟨Nat.lt_succ_of_le,Nat.le_of_lt_succ⟩ Iff.rfl)) r
    · rename_i no
      refine (ih r).trans ⟨fun h => ⟨Nat.le_succ_of_le h.1,h.2⟩,fun h => ?_⟩
      rcases Nat.eq_or_lt_of_le h.1 with e | t
      · exact False.elim (no (e ▸ h.2))
      · exact ⟨Nat.le_of_lt_succ t,h.2⟩

def tile (w : Window) (n : Nat) := scan (bit w n) n

theorem tile_iff (w : Window) (n r : Nat) :
    member (tile w n) r ↔ bit w n r = true := by
  refine (scanned (contiguous w n) n r).trans ⟨fun h => h.2,fun h => ?_⟩
  obtain ⟨t,_⟩ := (real_test _ _ _).mp h
  exact ⟨t.2,h⟩

def compile (n : Nat) : List Window → Option (List Span)
  | [] => some []
  | w :: ws =>
    match tile w n, compile n ws with
    | some s, some ss => some (s :: ss)
    | some _, none => none
    | none, _ => none

def Feasible (n : Nat) (ws : List Window) (b : List Nat) :=
  ∀ w ∈ ws, ∃ r ∈ b, ∃ h : 0 < n ∧ r ≤ n, Safe w (point ⟨r,n,h.1,h.2⟩)

def coversResult (a : Option (List Span)) (b : List Nat) : Prop :=
  match a with
  | none => False
  | some ss => Covers b ss

private theorem splitList {X : Type} (P : X → Prop) (x : X) (xs : List X) :
    (∀ y ∈ x :: xs, P y) ↔ P x ∧ ∀ y ∈ xs, P y := by
  constructor
  · exact fun h => ⟨h _ (.head _),fun y p => h y (.tail _ p)⟩
  · rintro ⟨h,t⟩ y m
    cases m with
    | head => exact h
    | tail _ q => exact t y q

theorem compile_iff (n : Nat) (ws : List Window) (b : List Nat) :
    Feasible n ws b ↔ coversResult (compile n ws) b := by
  induction ws with
  | nil =>
    exact ⟨(fun _ _ h => by cases h),fun _ _ h => by cases h⟩
  | cons w ws ih =>
    let P := fun v => ∃ r ∈ b, ∃ h : 0 < n ∧ r ≤ n, Safe v (point ⟨r,n,h.1,h.2⟩)
    have first : P w ↔ ∃ r ∈ b, member (tile w n) r :=
      ⟨fun ⟨r,m,h⟩ => ⟨r,m,(tile_iff w n r).mpr ((real_test w n r).mpr h)⟩,
       fun ⟨r,m,h⟩ => ⟨r,m,(real_test w n r).mp ((tile_iff w n r).mp h)⟩⟩
    refine (splitList P w ws).trans ((and_congr first ih).trans ?_)
    rw [compile]
    cases tile w n with
    | none => exact ⟨fun ⟨⟨_,_,h⟩,_⟩ => h,fun h => False.elim h⟩
    | some s =>
      cases compile n ws with
      | none => exact ⟨fun h => h.2,fun h => False.elim h⟩
      | some ss => exact (splitList (Hits b) s ss).symm

def solve (n : Nat) (ws : List Window) :=
  (compile n ws).map fun ss => keys (pack ss)

theorem optimal_bank (n : Nat) (ws : List Window) :
    match solve n ws with
    | none => ∀ b, ¬ Feasible n ws b
    | some b => Feasible n ws b ∧ ∀ c, Feasible n ws c → b.length ≤ c.length := by
  have eq := compile_iff n ws
  unfold solve
  cases h : compile n ws with
  | none =>
    intro b t
    have e := (eq b).mp t
    rw [h] at e
    exact e
  | some ss =>
    constructor
    · apply (eq _).mpr
      rw [h]
      exact (pack_spec ss).2.2
    · intro c t
      have e := (eq c).mp t
      rw [h] at e
      exact Nat.le_trans (Nat.le_of_eq (key_count _)) (optimal e)

end FEP.GridBank
