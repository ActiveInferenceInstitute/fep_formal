import Counts

/-!
# A lower bound for arbitrary randomized recorders

Even when two marked histories have identical weights, their positions in
the tape are distinct. A test may use any real acceptance probability on
each marked history, provided it is constant across histories of each
unselected word. The probabilities in this file are scaled by 20160.
-/
namespace FEP.FourReports
abbrev Atom := Word × Row × Nat

def batch (w : Word) : List Atom :=
  (entries w).zipIdx.map fun e => (w,e.1,e.2)
def tape := words.flatMap batch

def P (h : Atom) := h.2.1.1
def Q (h : Atom) := h.2.1.2.1
def refVote (h : Atom) := rate left h.1 (tag left h.1 h.2.1)
def fourVote (h : Atom) : Nat :=
  if h.1 ∈ mandatory then (if 1000 < h.2.1.2.2 then 20160 else 0)
  else if above h.1 then 20160 else 0

def integerMass (r u : Atom → Nat) := (tape.map fun x => r x * u x).sum

def cert (h : Atom) : Bool :=
  (refVote h ≤ 20160) &&
  (1000 ≥ h.2.1.2.2 || (8 * Q h < 5 * P h && refVote h == 20160)) &&
  (1000 ≤ h.2.1.2.2 || (5 * P h < 8 * Q h && refVote h == 0)) &&
  (h.2.1.2.2 != 1000 || (5 * P h == 8 * Q h))

set_option maxRecDepth 16384 in
theorem arithmetic :
    tape.length = 192 ∧ tape.all cert = true ∧
    integerMass P refVote = 77794859520 ∧ integerMass Q refVote = 41287680000 ∧
    integerMass Q fourVote = 2378125 * 20160 := by
  decide +kernel

def total (r : Atom → Nat) (u : Atom → ℝ) : ℝ :=
  (tape.map fun x => (r x : ℝ) * u x).sum

theorem integer_total (r v : Atom → Nat) :
    total r (fun x => v x) = (integerMass r v : ℝ) := by
  unfold integerMass total
  generalize tape = l
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons,List.sum_cons, Nat.cast_add,Nat.cast_mul,ih]

theorem equality_on_list {A : Type*} (l : List A) (f g : A → ℝ)
    (h : ∀ x ∈ l, f x ≤ g x) (hs : (l.map g).sum ≤ (l.map f).sum) :
    ∀ x ∈ l, f x = g x := by
  induction l with
  | nil => simp
  | cons y l ih =>
    have hy := h y (by simp)
    have hl : ∀ x ∈ l, f x ≤ g x := fun x hx => h x (by simp [hx])
    have a := List.sum_le_sum hl
    simp only [List.map_cons,List.sum_cons] at hs
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · linarith
    · exact ih hl (by linarith) x hx

def benefit (u : Atom → ℝ) (x : Atom) : ℝ :=
  (5 * P x - 8 * (Q x : ℝ)) * u x

theorem benefit_sum (u : Atom → ℝ) :
    (tape.map (benefit u)).sum = 5 * total P u - 8 * total Q u := by
  unfold total
  generalize tape = l
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    unfold benefit
    ring

def Optimal (u : Atom → ℝ) : Prop :=
  (∀ x ∈ tape, 0 ≤ u x ∧ u x ≤ 20160) ∧
    total Q u ≤ 41287680000 ∧ 77794859520 ≤ total P u

theorem point (u : Atom → ℝ) (hu : ∀ x ∈ tape, 0 ≤ u x ∧ u x ≤ 20160) (x : Atom) (hx : x ∈ tape) :
    benefit u x ≤ benefit (fun y => refVote y) x ∧
    (benefit u x = benefit (fun y => refVote y) x →
      (1000 < x.2.1.2.2 → u x = 20160) ∧ (x.2.1.2.2 < 1000 → u x = 0)) := by
  have a := List.all_eq_true.mp arithmetic.2.1 x hx
  simp only [cert,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    beq_iff_eq,bne_iff_ne] at a
  obtain ⟨⟨⟨_,b⟩,c⟩,d⟩ := a
  obtain ⟨lo,hi⟩ := hu x hx
  dsimp only [benefit]
  rcases lt_trichotomy 1000 x.2.1.2.2 with h|h|h
  · obtain ⟨hp,hv⟩ := b.resolve_left h.not_ge
    have hh : 0 < 5 * (P x : ℝ) - 8 * (Q x : ℝ) := sub_pos.mpr (by exact_mod_cast hp)
    rw [hv]
    push_cast
    refine ⟨mul_le_mul_of_nonneg_left hi hh.le, fun e => ⟨fun _ => ?_, fun t => ?_⟩⟩
    · exact mul_left_cancel₀ hh.ne' e
    · exact (h.not_ge t.le).elim
  · have hp := d.resolve_left (not_not.mpr h.symm)
    have hh : 5 * (P x : ℝ) = 8 * (Q x : ℝ) := by exact_mod_cast hp
    simp [hh,h]
  · obtain ⟨hp,hv⟩ := c.resolve_left h.not_ge
    have hh : 5 * (P x : ℝ) - 8 * (Q x : ℝ) < 0 := sub_neg.mpr (by exact_mod_cast hp)
    rw [hv,Nat.cast_zero,mul_zero]
    exact ⟨mul_nonpos_of_nonpos_of_nonneg hh.le lo, fun e =>
      ⟨fun t => (h.not_ge t.le).elim,fun _ => (mul_eq_zero.mp e).resolve_left hh.ne⟩⟩

theorem strict_votes (u : Atom → ℝ) (hu : Optimal u) (x : Atom) (hx : x ∈ tape) :
    (1000 < x.2.1.2.2 → u x = 20160) ∧ (x.2.1.2.2 < 1000 → u x = 0) := by
  apply (point u hu.1 x hx).2
  refine equality_on_list tape _ _ (fun y hy => (point u hu.1 y hy).1) ?_ x hx
  rw [benefit_sum,benefit_sum,integer_total,integer_total,
    arithmetic.2.2.1,arithmetic.2.2.2.1]
  push_cast
  linarith [hu.2.1,hu.2.2]

/-- Arbitrary metadata is allowed on the selected words. -/
def usesOnly (s : Finset Word) (u : Atom → ℝ) : Prop :=
  ∀ x ∈ tape, ∀ y ∈ tape, x.1 = y.1 → x.1 ∉ s → u x = u y

theorem mark (w : Word) (hw : w ∈ words) (r : Row) (hr : r ∈ entries w) :
    ∃ i, (w,r,i) ∈ tape := by
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hr
  refine ⟨i,List.mem_flatMap.mpr ⟨w,hw,?_⟩⟩
  exact List.mem_map.mpr ⟨(r,i),List.mk_mem_zipIdx_iff_getElem?.mpr
    (by rw [List.getElem?_eq_getElem hi,e]),rfl⟩

theorem on_tape (x : Atom) (hx : x ∈ tape) : x.1 ∈ words := by
  obtain ⟨w,hw,hb⟩ := List.mem_flatMap.mp hx
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
  exact hw

theorem forced_accept (s : Finset Word) (u : Atom → ℝ) (hu : Optimal u)
    (hd : usesOnly s u) (x : Atom) (hx : x ∈ tape) (hs : x.1 ∉ s)
    (ha : above x.1 = true) : u x = 20160 := by
  obtain ⟨r,hr,ht⟩ := List.any_eq_true.mp ha
  obtain ⟨i,hi⟩ := mark x.1 (on_tape x hx) r hr
  exact (hd x hx _ hi rfl hs).trans ((strict_votes u hu _ hi).1 (of_decide_eq_true ht))

theorem mandatory_subset (s : Finset Word) (u : Atom → ℝ) (hu : Optimal u)
    (hd : usesOnly s u) : mandatory ⊆ s := by
  intro w hw
  by_contra hs
  obtain ⟨h,hc⟩ := List.mem_filter.mp (List.mem_toFinset.mp hw)
  simp only [conflicts,Bool.and_eq_true] at hc
  obtain ⟨ha,hb⟩ := hc
  obtain ⟨r,hr,ht⟩ := List.any_eq_true.mp hb
  obtain ⟨i,hi⟩ := mark w h r hr
  have high := forced_accept s u hu hd _ hi hs ha
  have low := (strict_votes u hu _ hi).2 (of_decide_eq_true ht)
  linarith

theorem impossible_four (u : Atom → ℝ) (hu : Optimal u)
    (hd : usesOnly mandatory u) : False := by
  have pointwise (x : Atom) (hx : x ∈ tape) : (fourVote x : ℝ) ≤ u x := by
    unfold fourVote
    split
    · split
      · rename_i h
        rw [(strict_votes u hu x hx).1 h]
        norm_num
      · simpa using (hu.1 x hx).1
    · rename_i hs
      split
      · rename_i h
        rw [forced_accept _ _ hu hd _ hx hs h]
        norm_num
      · simpa using (hu.1 x hx).1
  have a : total Q (fun x => fourVote x) ≤ total Q u :=
    List.sum_le_sum (fun x hx =>
      mul_le_mul_of_nonneg_left (pointwise x hx) (Nat.cast_nonneg (Q x)))
  rw [integer_total,arithmetic.2.2.2.2] at a
  push_cast at a
  linarith [hu.2.1]

theorem sharp_lower (s : Finset Word) (u : Atom → ℝ) (hu : Optimal u)
    (hd : usesOnly s u) : 5 ≤ s.card := by
  by_contra! h
  have le : s.card ≤ mandatory.card := by rw [four.1]; omega
  have e := Finset.eq_of_subset_of_card_le (mandatory_subset s u hu hd) le
  exact impossible_four u hu (e.symm ▸ hd)

/-- The matching witness uses a single Boolean message on each selected
word. The tag is always false elsewhere, so it need not be transmitted. -/
theorem sharp_upper :
    (chosen left).card = 5 ∧ Optimal (fun x => refVote x) ∧
    usesOnly (chosen left) (fun x => refVote x) := by
  refine ⟨construction.1.1,⟨?_,?_,?_⟩,?_⟩
  · intro x hx
    have a := List.all_eq_true.mp arithmetic.2.1 x hx
    simp only [cert,Bool.and_eq_true,decide_eq_true_eq] at a
    have b := a.1.1.1
    exact ⟨Nat.cast_nonneg _, by dsimp only; exact_mod_cast b⟩
  · rw [integer_total,arithmetic.2.2.2.1]; norm_num
  · rw [integer_total,arithmetic.2.2.1]; norm_num
  · intro x _ y _ he hs
    simp [refVote,tag,← he,hs]


theorem best (u : Atom → ℝ) (hu : ∀ x ∈ tape, 0 ≤ u x ∧ u x ≤ 20160)
    (budget : total Q u ≤ 41287680000) : total P u ≤ 77794859520 := by
  have b := List.sum_le_sum (fun x hx => (point u hu x hx).1)
  rw [benefit_sum,benefit_sum,integer_total,integer_total,
    arithmetic.2.2.1,arithmetic.2.2.2.1] at b
  push_cast at b
  linarith

/-- The least number of public words for which auxiliary information is
required. Outside these words the action can depend only on the word. -/
theorem five_is_minimum :
    IsLeast {n : ℕ | ∃ (s : Finset Word) (u : Atom → ℝ),
      s.card = n ∧ Optimal u ∧ usesOnly s u} 5 := by
  refine ⟨⟨chosen left, _, sharp_upper⟩, ?_⟩
  rintro n ⟨s,u,rfl,h,d⟩
  exact sharp_lower s u h d

end FEP.FourReports
