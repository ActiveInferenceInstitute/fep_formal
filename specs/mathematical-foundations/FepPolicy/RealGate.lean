import Std

/-!
Closed-unit rationals and located cuts. Coordinates are never quotiented:
all judgments respect cross multiplication. Strict sides of a cut are
relative to the unit interval, so one side may be empty at an endpoint.
-/
namespace FEP.RealGate

structure Tick where
  r : Nat
  n : Nat
  pos : 0 < n
  valid : r ≤ n

def Le (x y : Tick) := x.r * y.n ≤ y.r * x.n
def Lt (x y : Tick) := x.r * y.n < y.r * x.n
def flip (x : Tick) : Tick := ⟨x.n - x.r,x.n,x.pos,Nat.sub_le _ _⟩
def med (x y : Tick) : Tick :=
  ⟨x.r+y.r,x.n+y.n,Nat.lt_of_lt_of_le x.pos (Nat.le_add_right _ _),Nat.add_le_add x.valid y.valid⟩

variable {x y z : Tick}

theorem refl (x : Tick) : Le x x := Nat.le_refl _

theorem reverse (h : ¬ Le x y) : Lt y x := Nat.lt_of_not_ge h

theorem noLt (h : Le x y) : ¬ Lt y x := Nat.not_lt_of_le h

theorem trans (xy : Le x y) (yz : Le y z) : Le x z := by
  apply Nat.le_of_mul_le_mul_right _ y.pos
  rw [Nat.mul_right_comm x.r, Nat.mul_right_comm z.r]
  have a := Nat.mul_le_mul_right z.n xy
  have b := Nat.mul_le_mul_right x.n yz
  rw [Nat.mul_right_comm y.r] at a
  exact Nat.le_trans a b

private theorem cancelStrict {a b c : Nat} (h : b * a < c * a) : b < c :=
  Nat.lt_of_not_ge (fun e => Nat.not_le_of_lt h (Nat.mul_le_mul_right a e))

theorem leftLt (xy : Le x y) (yz : Lt y z) : Lt x z := by
  apply cancelStrict (a := y.n)
  have a := Nat.mul_le_mul_right z.n xy
  have b := Nat.mul_lt_mul_of_pos_right yz x.pos
  rw [Nat.mul_right_comm y.r] at a
  rw [Nat.mul_right_comm x.r z.n y.n, Nat.mul_right_comm z.r x.n y.n]
  exact Nat.lt_of_le_of_lt a b

theorem rightLt (xy : Lt x y) (yz : Le y z) : Lt x z := by
  apply cancelStrict (a := y.n)
  have a := Nat.mul_lt_mul_of_pos_right xy z.pos
  have b := Nat.mul_le_mul_right x.n yz
  rw [Nat.mul_right_comm y.r] at a
  rw [Nat.mul_right_comm x.r z.n y.n, Nat.mul_right_comm z.r x.n y.n]
  exact Nat.lt_of_lt_of_le a b

theorem thin (xy : Lt x y) : Lt x (med x y) ∧ Lt (med x y) y := by
  unfold Lt med
  dsimp only
  rw [Nat.mul_add,Nat.add_mul,Nat.add_mul,Nat.mul_add]
  exact ⟨Nat.add_lt_add_left xy _,Nat.add_lt_add_right xy _⟩

theorem unflip (x : Tick) : flip (flip x) = x := by
  cases x with
  | mk r n hp h => simp only [flip,Nat.sub_sub_self h]

theorem flip_le (xy : Le x y) : Le (flip y) (flip x) := by
  unfold Le flip
  dsimp only
  rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm y.n x.n]
  exact Nat.sub_le_sub_left xy _

theorem flip_lt (xy : Lt x y) : Lt (flip y) (flip x) := by
  apply reverse
  intro bad
  have a := flip_le bad
  rw [unflip,unflip] at a
  exact noLt a xy

structure Point where
  below : Tick → Prop
  above : Tick → Prop
  down : ∀ {x y}, Le x y → below y → below x
  up : ∀ {x y}, Le x y → above x → above y
  apart : ∀ {x y}, below x → above y → Lt x y
  located : ∀ {x y}, Lt x y → below x ∨ above y
  roundedL : ∀ {x}, below x → ∃ y, Lt x y ∧ below y
  roundedR : ∀ {y}, above y → ∃ x, Lt x y ∧ above x

def point (t : Tick) : Point where
  below x := Lt x t
  above x := Lt t x
  down := leftLt
  up := fun a b => rightLt b a
  apart := fun a b => leftLt (Nat.le_of_lt a) b
  located := by
    intro x y h
    rcases Nat.lt_or_ge (x.r*t.n) (t.r*x.n) with p | p
    · exact Or.inl p
    · exact Or.inr (leftLt p h)
  roundedL := fun h => ⟨_,thin h⟩
  roundedR := fun h => ⟨_,(thin h).2,(thin h).1⟩

/-- A closed upper interval specified by an exact rational test. -/
structure Rise where
  test : Tick → Bool
  mono : ∀ {x y}, Le x y → test x = true → test y = true
  openFail : ∀ {x}, test x = false → ∃ y, Lt x y ∧ test y = false

def edge (a : Rise) : Point where
  below x := a.test x = false
  above y := ∃ x, Lt x y ∧ a.test x = true
  down := by
    intro x y le hy
    cases e : a.test x with
    | false => rfl
    | true => exact False.elim (Bool.false_ne_true (hy.symm.trans (a.mono le e)))
  up := by
    rintro x y e ⟨z,h,t⟩
    exact ⟨z,rightLt h e,t⟩
  apart := by
    rintro x y hx ⟨z,h,t⟩
    have less : Lt x z := reverse (fun e => Bool.false_ne_true (hx.symm.trans (a.mono e t)))
    exact leftLt (Nat.le_of_lt less) h
  located := by
    intro x y h
    cases e : a.test x with
    | true => exact Or.inr ⟨x,h,e⟩
    | false => exact Or.inl rfl
  roundedL := a.openFail
  roundedR := by
    rintro y ⟨z,h,t⟩
    exact ⟨_,(thin h).2,z,(thin h).1,t⟩

/-- A pass to the left of p imposes no constraint. Every failed
rational test must be strictly on the appropriate side of p. -/
structure Window where
  lower : Rise
  complement : Rise

def low (w : Window) (x : Tick) := w.lower.test x
def high (w : Window) (x : Tick) := w.complement.test (flip x)
def accept (w : Window) (x : Tick) := low w x && high w x

def Safe (w : Window) (p : Point) :=
  (∀ x, low w x = false → p.below x) ∧
  (∀ x, high w x = false → p.above x)

def Blocks (w : Window) (x : Tick) := low w x = false ∧ high w x = false

variable {w : Window}

theorem accepted : accept w x = true ↔ (low w x = true ∧ high w x = true) := by
  unfold accept
  cases low w x <;> cases high w x <;> decide

theorem high_mono (e : Le x y) (h : high w y = true) : high w x = true :=
  w.complement.mono (flip_le e) h

theorem refine (w : Window) (x : Tick) : accept w x = true ↔ Safe w (point x) := by
  constructor
  · intro t
    have ok := accepted.mp t
    exact ⟨fun y fail => reverse (fun e => Bool.false_ne_true (fail.symm.trans (w.lower.mono e ok.1))),
      fun y fail => reverse (fun e => Bool.false_ne_true (fail.symm.trans (high_mono e ok.2)))⟩
  · intro ok
    apply accepted.mpr
    constructor
    · cases e : low w x with
      | true => rfl
      | false => exact False.elim (noLt (refl x) (ok.1 x e))
    · cases e : high w x with
      | true => rfl
      | false => exact False.elim (noLt (refl x) (ok.2 x e))

theorem excludes (h : Blocks w x) (p : Point) : ¬ Safe w p := by
  intro ok
  exact noLt (refl x) (p.apart (ok.1 x h.1) (ok.2 x h.2))

/-- Negative information alone supplies the canonical left endpoint.
No margin, rational feasible weight or decidable real comparison is needed. -/
theorem complete (h : ∀ x, ¬ Blocks w x) : Safe w (edge w.lower) := by
  refine ⟨fun _ t => t,?_⟩
  intro x t
  obtain ⟨y,e,b⟩ := w.complement.openFail t
  have lt := flip_lt e
  rw [unflip] at lt
  refine ⟨flip y,lt,?_⟩
  cases q : w.lower.test (flip y) with
  | true => rfl
  | false =>
    have k : high w (flip y) = false := by unfold high; rw [unflip]; exact b
    exact False.elim (h (flip y) ⟨q,k⟩)

theorem real_iff (w : Window) :
    (∃ p, Safe w p) ↔ (∀ x, ¬ Blocks w x) :=
  ⟨fun ⟨p,t⟩ _ b => excludes b p t,fun h => ⟨_,complete h⟩⟩

/-- Conjunction preserves the local strict failure witness. -/
def join (a b : Rise) : Rise where
  test t := a.test t && b.test t
  mono := by
    intro x y le h
    have m := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨a.mono le m.1,b.mono le m.2⟩
  openFail := by
    intro x h
    cases e : a.test x with
    | false =>
      obtain ⟨y,lt,hy⟩ := a.openFail e
      exact ⟨y,lt,by rw [hy]; rfl⟩
    | true =>
      rw [e] at h
      obtain ⟨y,lt,hy⟩ := b.openFail h
      exact ⟨y,lt,by rw [hy]; exact Bool.and_false _⟩

def meet (a b : Window) : Window :=
  ⟨join a.lower b.lower,join a.complement b.complement⟩

private theorem allFailures (a b : Tick → Bool) (P : Tick → Prop) :
    (∀ x, (a x && b x) = false → P x) ↔
    (∀ x, a x = false → P x) ∧ (∀ x, b x = false → P x) := by
  constructor
  · intro h
    exact ⟨fun x t => h x (by rw [t]; rfl),fun x t => h x (by rw [t]; exact Bool.and_false _)⟩
  · rintro ⟨h,g⟩ x t
    cases e : a x with
    | false => exact h x e
    | true => rw [e] at t; exact g x t

theorem meet_iff (a b : Window) (p : Point) :
    Safe (meet a b) p ↔ Safe a p ∧ Safe b p := by
  have l := allFailures (low a) (low b) p.below
  have r := allFailures (high a) (high b) p.above
  constructor
  · rintro ⟨u,v⟩
    have s := l.mp u
    have t := r.mp v
    exact ⟨⟨s.1,t.1⟩,s.2,t.2⟩
  · rintro ⟨⟨i,j⟩,k,m⟩
    exact ⟨l.mpr ⟨i,k⟩,r.mpr ⟨j,m⟩⟩

def zero : Tick := ⟨0,1,Nat.zero_lt_succ _,Nat.zero_le _⟩
def one : Tick := flip zero

theorem end_ok (a : Rise) : a.test one = true := by
  cases t : a.test one with
  | true => rfl
  | false =>
    obtain ⟨x,h,_⟩ := a.openFail t
    have le : Le x one := by
      change x.r * 1 ≤ 1 * x.n
      rw [Nat.mul_one,Nat.one_mul]
      exact x.valid
    exact False.elim (noLt le h)

theorem at_zero (w : Window) : Safe w (point zero) ↔ low w zero = true := by
  exact ⟨fun h => (accepted.mp ((refine w zero).mpr h)).1,
    fun h => (refine w zero).mp (accepted.mpr ⟨h,end_ok _⟩)⟩

/-- The lower envelope alone must be searchable. No search over the
upper constraints and no finiteness assumption on the index type. -/
def Envelope {I : Sort u} (W : I → Window) (a : Rise) :=
  ∀ t, a.test t = false ↔ ∃ i, low (W i) t = false

theorem shared {I : Sort u} {W : I → Window} {a : Rise} (h : Envelope W a) :
    (∃ p, ∀ i, Safe (W i) p) ↔ ∀ i j t, ¬ (low (W i) t = false ∧ high (W j) t = false) := by
  constructor
  · rintro ⟨p,f⟩ i j t ⟨l,r⟩
    exact noLt (refl t) (p.apart ((f i).1 t l) ((f j).2 t r))
  · intro ok
    refine ⟨edge a,fun j => ⟨fun t l => (h t).mpr ⟨j,l⟩,?_⟩⟩
    have g : ∀ t, ¬ Blocks ⟨a,(W j).complement⟩ t := by
      rintro t ⟨l,r⟩
      obtain ⟨i,d⟩ := (h t).mp l
      exact ok i j t ⟨d,r⟩
    exact (complete g).2

theorem pairwise {I : Sort u} {W : I → Window} {a : Rise} (h : Envelope W a) :
    (∃ p, ∀ i, Safe (W i) p) ↔ ∀ i j, ∃ p, Safe (W i) p ∧ Safe (W j) p := by
  constructor
  · rintro ⟨p,f⟩ i j
    exact ⟨p,f i,f j⟩
  · intro f
    apply (shared h).mpr
    rintro i j t ⟨l,r⟩
    obtain ⟨p,b,c⟩ := f i j
    exact noLt (refl t) (p.apart (b.1 t l) (c.2 t r))

def trivialRise : Rise :=
  ⟨fun _ => true,fun _ _ => rfl,fun h => False.elim (Bool.false_ne_true h.symm)⟩

def fold : List Window → Window
  | [] => ⟨trivialRise,trivialRise⟩
  | w :: ws => meet w (fold ws)

theorem fold_iff (ws : List Window) (p : Point) :
    Safe (fold ws) p ↔ ∀ w ∈ ws, Safe w p := by
  induction ws with
  | nil =>
    exact ⟨(fun _ _ h => by cases h),fun _ =>
      ⟨fun _ t => False.elim (Bool.false_ne_true t.symm),
       fun _ t => False.elim (Bool.false_ne_true t.symm)⟩⟩
  | cons w ws ih =>
    rw [fold,meet_iff,ih]
    constructor
    · rintro ⟨i,j⟩ x h
      cases h with
      | head => exact i
      | tail _ t => exact j _ t
    · exact fun h => ⟨h _ (.head _),fun x e => h x (.tail _ e)⟩

theorem finite_envelope (ws : List Window) :
    Envelope (fun i : {w // w ∈ ws} => i.val) (fold ws).lower := by
  intro t
  induction ws with
  | nil =>
    exact ⟨fun h => False.elim (Bool.false_ne_true h.symm),fun ⟨i,_⟩ => by cases i.property⟩
  | cons w ws ih =>
    change (low w t && low (fold ws) t) = false ↔ _
    constructor
    · intro d
      cases e : low w t with
      | false => exact ⟨⟨w,.head _⟩,e⟩
      | true =>
        rw [e] at d
        obtain ⟨i,b⟩ := ih.mp d
        exact ⟨⟨i.val,.tail _ i.property⟩,b⟩
    · rintro ⟨⟨x,h⟩,f⟩
      change low x t = false at f
      cases h with
      | head => rw [f]; rfl
      | tail _ e =>
        have r : low (fold ws) t = false := ih.mpr ⟨⟨x,e⟩,f⟩
        rw [r]
        exact Bool.and_false _

/-- The union of the strict lower failures need only be located across
a positive gap. Deciding membership at a single tick is stronger. -/
def Failed {I : Sort u} (W : I → Window) (x : Tick) := ∃ i, low (W i) x = false

def Located {I : Sort u} (W : I → Window) :=
  ∀ x y, Lt x y → Failed W x ∨ ¬ Failed W y

def limit {I : Sort u} (W : I → Window) (h : Located W) : Point where
  below := Failed W
  above y := ∃ x, Lt x y ∧ ¬ Failed W x
  down := by
    rintro x y e ⟨i,f⟩
    exact ⟨i,(edge (W i).lower).down e f⟩
  up := by
    rintro x y e ⟨t,l,b⟩
    exact ⟨t,rightLt l e,b⟩
  apart := by
    rintro x y ⟨i,f⟩ ⟨t,l,b⟩
    have a : Lt x t := reverse fun g => b ⟨i,(edge (W i).lower).down g f⟩
    exact leftLt (Nat.le_of_lt a) l
  located := by
    intro x y e
    rcases h _ _ (thin e).1 with b | b
    · exact Or.inl b
    · exact Or.inr ⟨_,(thin e).2,b⟩
  roundedL := by
    rintro x ⟨i,f⟩
    obtain ⟨t,l,b⟩ := (W i).lower.openFail f
    exact ⟨t,l,i,b⟩
  roundedR := by
    rintro y ⟨x,l,b⟩
    exact ⟨_,(thin l).2,x,(thin l).1,b⟩

/-- Characterize attainment of the exact lower union, not merely of
some common real weight. The right side has no quantifier over reals. -/
theorem tight_iff {I : Sort u} (W : I → Window) :
    (∃ p : Point, (∀ i, Safe (W i) p) ∧ (∀ t, p.below t → Failed W t)) ↔
    Located W ∧ ∀ i j t, ¬ (low (W i) t = false ∧ high (W j) t = false) := by
  constructor
  · rintro ⟨p,f,b⟩
    constructor
    · intro x y e
      rcases p.located e with g | g
      · exact Or.inl (b _ g)
      · exact Or.inr fun ⟨i,d⟩ => noLt (refl _) (p.apart ((f i).1 y d) g)
    · rintro i j t ⟨l,r⟩
      exact noLt (refl _) (p.apart ((f i).1 t l) ((f j).2 t r))
  · rintro ⟨h,f⟩
    refine ⟨limit W h,fun i => ⟨fun _ e => ⟨i,e⟩,?_⟩,fun _ e => e⟩
    intro y r
    obtain ⟨z,e,b⟩ := (W i).complement.openFail r
    have l := flip_lt e
    rw [unflip] at l
    refine ⟨flip z,l,?_⟩
    rintro ⟨j,d⟩
    exact f j i _ ⟨d,by unfold high; rw [unflip]; exact b⟩

theorem located_pairwise {I : Sort u} {W : I → Window} (h : Located W) :
    (∃ p, ∀ i, Safe (W i) p) ↔ ∀ i j, ∃ p, Safe (W i) p ∧ Safe (W j) p := by
  constructor
  · rintro ⟨p,f⟩ i j
    exact ⟨p,f i,f j⟩
  · intro f
    have free : ∀ i j t, ¬ (low (W i) t = false ∧ high (W j) t = false) := by
      rintro i j t ⟨l,r⟩
      obtain ⟨p,b,c⟩ := f i j
      exact noLt (refl t) (p.apart (b.1 t l) (c.2 t r))
    obtain ⟨p,g,_⟩ := (tight_iff W).mpr ⟨h,free⟩
    exact ⟨p,g⟩

theorem envelope_located {I : Sort u} {W : I → Window} {a : Rise} (h : Envelope W a) :
    Located W := by
  intro x y e
  cases t : a.test x with
  | false => exact Or.inl ((h _).mp t)
  | true =>
    exact Or.inr fun f => Bool.false_ne_true (((h _).mpr f).symm.trans (a.mono (Nat.le_of_lt e) t))

end FEP.RealGate
