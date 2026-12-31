import FepPolicy.LogPower

/-!
A total, three-outcome search. The input k denotes denominator k+1.
A gap is a strict one-cell localization, never evidence of infeasibility.
-/
namespace FEP.RealSearch
open FEP.RealGate

def atGrid (k j : Nat) : Tick :=
  ⟨min j (k+1),k+1,Nat.zero_lt_succ _,Nat.min_le_right ..⟩

private theorem order (k : Nat) {i j : Nat} (h : i ≤ j) : Le (atGrid k i) (atGrid k j) :=
  Nat.mul_le_mul_right _ (Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left ..) h,Nat.min_le_right ..⟩)

def seek (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if f n then seek f n else n+1

private theorem found (f : Nat → Bool) (n : Nat) (h : f n = true) :
    let j := seek f n
    j ≤ n ∧ f j = true ∧ (j = 0 ∨ f (j-1) = false) := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,h,Or.inl rfl⟩
  | succ n ih =>
    cases e : f n with
    | true =>
      simp only [seek,e,ite_true]
      exact ⟨Nat.le_succ_of_le (ih e).1,(ih e).2⟩
    | false =>
      simp only [seek,e,Bool.false_eq_true,ite_false]
      exact ⟨Nat.le_refl _,h,Or.inr e⟩

inductive Answer where
  | hit (j : Nat)
  | reject (i : Nat)
  | gap (i : Nat)

def answer (w : Window) (k : Nat) : Answer :=
  let j := seek (fun i => low w (atGrid k i)) (k+1)
  if high w (atGrid k j) then .hit j
  else if high w (atGrid k (j-1)) then .gap (j-1)
  else .reject (j-1)

def Spec (w : Window) (k : Nat) : Answer → Prop
  | .hit j => j ≤ k+1 ∧ Safe w (point (atGrid k j))
  | .reject i => i ≤ k ∧ Blocks w (atGrid k i) ∧ ∀ p, ¬ Safe w p
  | .gap i => i ≤ k ∧
    (∀ p, Safe w p → p.below (atGrid k i) ∧ p.above (atGrid k (i+1))) ∧
    (∀ j, ¬ Blocks w (atGrid k j)) ∧ (∀ j, ¬ Safe w (point (atGrid k j)))

private theorem start (w : Window) (k : Nat) : high w (atGrid k 0) = true := by
  apply w.complement.mono _ (end_ok _)
  change 1 * (k+1) ≤ (k+1 - min 0 (k+1)) * 1
  simp only [Nat.zero_min,Nat.sub_zero,Nat.one_mul,Nat.mul_one,Nat.le_refl]

private theorem finish (w : Window) (k : Nat) : low w (atGrid k (k+1)) = true := by
  apply w.lower.mono _ (end_ok _)
  change 1 * (k+1) ≤ min (k+1) (k+1) * 1
  simp only [Nat.min_self,Nat.one_mul,Nat.mul_one,Nat.le_refl]

theorem correct (w : Window) (k : Nat) : Spec w k (answer w k) := by
  have ok := found (fun i => low w (atGrid k i)) (k+1) (finish w k)
  unfold answer
  generalize seek _ _ = j at ok ⊢
  obtain ⟨hj,h,prev⟩ := ok
  dsimp only
  split
  · next t => exact ⟨hj,(refine _ _).mp (accepted.mpr ⟨h,t⟩)⟩
  · next bad =>
    cases j with
    | zero => exact False.elim (bad (start w k))
    | succ i =>
      have a : low w (atGrid k i) = false :=
        prev.elim (fun e => False.elim (Nat.succ_ne_zero _ e)) id
      have b := Bool.eq_false_iff.mpr bad
      split
      · next t =>
        refine ⟨Nat.le_of_succ_le_succ hj,fun _ s => ⟨s.1 _ a,s.2 _ b⟩,?_,?_⟩
        · intro j block
          cases (Nat.lt_or_ge i j).symm with
          | inl e => exact Bool.false_ne_true (block.2.symm.trans (high_mono (order k e) t))
          | inr e => exact Bool.false_ne_true (block.1.symm.trans (w.lower.mono (order k e) h))
        · intro j s
          cases (Nat.lt_or_ge i j).symm with
          | inl e => exact noLt (order k e) (s.1 _ a)
          | inr e => exact noLt (order k e) (s.2 _ b)
      · next t =>
        have r : Blocks w (atGrid k i) := ⟨a,Bool.eq_false_iff.mpr t⟩
        exact ⟨Nat.le_of_succ_le_succ hj,r,excludes r⟩

def clear : Answer → Bool
  | .hit _ => true
  | .reject _ => false
  | .gap _ => true

theorem no_rejection (w : Window) (k : Nat) :
    clear (answer w k) = true ↔ ∀ j, ¬ Blocks w (atGrid k j) := by
  have a := correct w k
  cases h : answer w k with
  | hit j =>
    rw [h] at a
    exact ⟨fun _ _ b => excludes b _ a.2,fun _ => rfl⟩
  | reject j =>
    rw [h] at a
    exact ⟨fun t => False.elim (Bool.false_ne_true t),fun f => False.elim (f j a.2.1)⟩
  | gap j =>
    rw [h] at a
    exact ⟨fun _ => a.2.2.1,fun _ => rfl⟩

theorem all_scales (w : Window) :
    (∃ p, Safe w p) ↔ ∀ k, clear (answer w k) = true := by
  rw [real_iff]
  constructor
  · exact fun f k => (no_rejection w k).mpr (fun _ => f _)
  · intro f x
    cases x with
    | mk r n pos valid =>
      cases n with
      | zero => exact False.elim (Nat.not_lt_zero _ pos)
      | succ k =>
        have t := (no_rejection w k).mp (f k) r
        have e : atGrid k r = ⟨r,k+1,pos,valid⟩ := by
          unfold atGrid
          congr 1
          exact Nat.min_eq_left valid
        rw [e] at t
        exact t

/-- Probe mediants in the open cell. The undecided result is explicit. -/
def narrow (w : Window) : Nat → Tick → Tick → Option (Tick × Bool)
  | 0, _, _ => none
  | n+1, l, r =>
    let t := med l r
    if low w t then
      if high w t then some (t,true) else narrow w n l t
    else if high w t then narrow w n t r else some (t,false)

def Verdict (w : Window) (t : Tick) (b : Bool) :=
  if b then Safe w (point t) else Blocks w t ∧ ∀ p, ¬ Safe w p

/-- Any returned certificate is sound even with arbitrary initial bounds. -/
theorem narrow_spec {w : Window} {n : Nat} {l r t : Tick} {b : Bool}
    (e : narrow w n l r = some (t,b)) : Verdict w t b := by
  induction n generalizing l r with
  | zero => cases e
  | succ n ih =>
    rw [narrow] at e
    dsimp only at e
    split at e
    · next a =>
      split at e
      · next c =>
        cases e
        exact (refine _ _).mp (accepted.mpr ⟨a,c⟩)
      · exact ih e
    · next a =>
      split at e
      · exact ih e
      · next c =>
        cases e
        have f : Blocks w (med l r) := ⟨Bool.eq_false_iff.mpr a,Bool.eq_false_iff.mpr c⟩
        exact ⟨f,excludes f⟩

/-- Strict containment within the original cell, independent of fuel. -/
theorem interior {w : Window} {n : Nat} {l r t : Tick} {b : Bool}
    (lt : Lt l r) (e : narrow w n l r = some (t,b)) : Lt l t ∧ Lt t r := by
  induction n generalizing l r with
  | zero => cases e
  | succ n ih =>
    have a := thin lt
    rw [narrow] at e
    dsimp only at e
    split at e
    · split at e
      · cases e; exact a
      · have f := ih a.1 e
        exact ⟨f.1,leftLt (Nat.le_of_lt f.2) a.2⟩
    · split at e
      · have f := ih a.2 e
        exact ⟨leftLt (Nat.le_of_lt a.1) f.1,f.2⟩
      · cases e; exact a

/-- The intersection at log_3(2). A concrete power window where every
grid search is unresolved, despite constructive real feasibility. -/
def singletonLog : Window :=
  ⟨LogPower.rise ⟨3,1,3,2,by decide,by decide,by decide,by decide⟩,
   LogPower.rise ⟨3,1,2,1,by decide,by decide,by decide,by decide⟩⟩

private theorem log_tests (x : Tick) :
    (low singletonLog x = true ↔ 2^x.n ≤ 3^x.r) ∧
    (high singletonLog x = true ↔ 3^x.r ≤ 2^x.n) := by
  unfold low high singletonLog LogPower.rise
  dsimp only
  rw [unflip,LogPower.checked,LogPower.checked]
  unfold LogPower.holds RealGate.flip
  dsimp only
  rw [Nat.one_pow,Nat.one_mul,Nat.one_pow,Nat.mul_one,Nat.one_pow,Nat.one_mul]
  have e : 3^x.n = 3^(x.n-x.r) * 3^x.r := by
    rw [← Nat.pow_add,Nat.sub_add_cancel x.valid]
  rw [e]
  exact ⟨⟨fun g => Nat.le_of_mul_le_mul_left g (Nat.pow_pos (by decide : 0 < 3)),Nat.mul_le_mul_left _⟩,Iff.rfl⟩

theorem log_feasible : Safe singletonLog (edge singletonLog.lower) := by
  apply complete
  rintro x ⟨l,r⟩
  cases Nat.le_total (2^x.n) (3^x.r) with
  | inl a => exact Bool.false_ne_true (l.symm.trans ((log_tests x).1.mpr a))
  | inr b => exact Bool.false_ne_true (r.symm.trans ((log_tests x).2.mpr b))

theorem log_nonrational (x : Tick) : ¬ Safe singletonLog (point x) := by
  intro h
  obtain ⟨l,r⟩ := accepted.mp ((refine _ _).mpr h)
  have e := Nat.le_antisymm ((log_tests x).1.mp l) ((log_tests x).2.mp r)
  have odd : 3^x.r % 2 = 1 := by
    rw [Nat.pow_mod]
    change 1^x.r % 2 = 1
    rw [Nat.one_pow]
  have even : 2^x.n % 2 = 0 := by
    rw [Nat.pow_mod]
    change 0^x.n % 2 = 0
    rw [Nat.zero_pow x.pos]
  rw [e,odd] at even
  exact Nat.succ_ne_zero _ even

theorem permanent_gap (k : Nat) : ∃ i, answer singletonLog k = .gap i := by
  have a := correct singletonLog k
  cases e : answer singletonLog k with
  | hit j =>
    rw [e] at a
    exact False.elim (log_nonrational _ a.2)
  | reject j =>
    rw [e] at a
    exact False.elim (a.2.2 _ log_feasible)
  | gap i => exact ⟨i,rfl⟩

end FEP.RealSearch
