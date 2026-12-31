import FepPolicy.RealGate

/-!
Exact non-strict tests for t log(a/b) ≤ log(u/v) on the closed unit
interval. Strict failure at a rational has an explicit smaller failure.
All exponents are natural numbers. No logarithm library or field type.
-/
namespace FEP.LogPower
open RealGate

structure Cost where
  a : Nat
  b : Nat
  u : Nat
  v : Nat
  pa : 0 < a
  pb : 0 < b
  pv : 0 < v
  tol : v ≤ u

def holds (c : Cost) (t : Tick) :=
  c.a^t.r * c.v^t.n ≤ c.b^t.r * c.u^t.n

def test (c : Cost) (t : Tick) := decide (c.a^t.r * c.v^t.n ≤ c.b^t.r * c.u^t.n)

variable {c : Cost} {x y : Tick}

theorem checked : test c x = true ↔ holds c x := by
  unfold holds test
  exact ⟨fun h => of_decide_eq_true h,fun h => decide_eq_true h⟩

private theorem shrink {a b u v i j : Nat} (pb : 0 < b) (tol : v ≤ u)
    (le : i ≤ j) (h : a^j * v ≤ b^j * u) : a^i * v ≤ b^i * u := by
  rcases Nat.le_total a b with e | e
  · exact Nat.mul_le_mul (Nat.pow_le_pow_left e _) tol
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := j-i) pb)
  have q := Nat.mul_le_mul_left (a^i*v) (Nat.pow_le_pow_left e (j-i))
  rw [Nat.mul_right_comm,Nat.mul_right_comm (a^i) v (a^(j-i)),← Nat.pow_add,Nat.add_sub_of_le le] at q
  rw [Nat.mul_right_comm, Nat.mul_right_comm (b^i) u,← Nat.pow_add,Nat.add_sub_of_le le]
  exact Nat.le_trans q h

theorem monotone (le : Le x y) (ok : holds c y) : holds c x := by
  apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt y.pos)).mp
  have h := Nat.pow_le_pow_left ok x.n
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul] at h
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,
    Nat.mul_comm x.n y.n]
  exact shrink c.pb (Nat.pow_le_pow_left c.tol _) le h

private theorem growth {x y : Nat} (e : x < y) (k : Nat) : k * x^k ≤ x * y^k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have step : x^n * x ≤ x * y^n := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left x (Nat.pow_le_pow_left (Nat.le_of_lt e) n)
    rw [Nat.pow_succ,Nat.pow_succ,Nat.succ_mul,← Nat.mul_assoc,← Nat.mul_assoc x]
    have a := Nat.add_le_add (Nat.mul_le_mul_right x ih) step
    rw [← Nat.mul_succ] at a
    exact Nat.le_trans a (Nat.mul_le_mul_left _ e)

theorem amplify {x y : Nat} (px : 0 < x) (e : x < y) (a : Nat) :
    a * x^(x*a+1) < y^(x*a+1) := by
  have t := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (x*a)) (Nat.pow_pos (n := x*a+1) px)
  have s := Nat.lt_of_lt_of_le t (growth e (x*a+1))
  rw [Nat.mul_assoc x a] at s
  exact Nat.lt_of_not_ge (fun q => Nat.not_le_of_lt s (Nat.mul_le_mul_left x q))

private theorem dropExponent {a b u v r n k : Nat} (pk : 0 < k) (pr : 0 < r)
    (pb : 0 < b)
    (h : a * (b^r*u^n)^k < (a^r*v^n)^k) :
    b^(r*k-1)*u^(n*k) < a^(r*k-1)*v^(n*k) := by
  have e : (r*k-1).succ = r*k := Nat.sub_add_cancel (Nat.mul_pos pr pk)
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul] at h
  have small : b^(r*k-1) ≤ b^(r*k) := by
    calc
      _ ≤ b^(r*k-1)*b := Nat.le_mul_of_pos_right _ pb
      _ = _ := by rw [← Nat.pow_succ,e]
  have t := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.mul_le_mul_right (u^(n*k)) small)) h
  have split : a^(r*k) = a*a^(r*k-1) := by rw [Nat.mul_comm a (a^(r*k-1)),← Nat.pow_succ,e]
  rw [split,Nat.mul_assoc] at t
  exact Nat.lt_of_not_ge (fun q => Nat.not_le_of_lt t (Nat.mul_le_mul_left a q))

theorem open_failure (h : test c x = false) : ∃ y, Lt y x ∧ test c y = false := by
  have bad : c.b^x.r * c.u^x.n < c.a^x.r * c.v^x.n :=
    Nat.lt_of_not_ge (fun t => Bool.false_ne_true (h.symm.trans (checked.mpr t)))
  have pr : 0 < x.r := by
    apply Nat.pos_of_ne_zero
    intro e
    rw [e,Nat.pow_zero,Nat.pow_zero,Nat.one_mul,Nat.one_mul] at bad
    exact Nat.not_le_of_lt bad (Nat.pow_le_pow_left c.tol _)
  let k := (c.b^x.r*c.u^x.n)*c.a+1
  have pk : 0 < k := Nat.zero_lt_succ _
  let t : Tick := ⟨x.r*k-1,x.n*k,Nat.mul_pos x.pos pk,
    Nat.le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_right k x.valid)⟩
  refine ⟨t,?_,?_⟩
  · have lt : x.r*k-1 < x.r*k := Nat.sub_lt (Nat.mul_pos pr pk) (Nat.zero_lt_succ _)
    have a := Nat.mul_lt_mul_of_pos_right lt x.pos
    rw [Nat.mul_assoc x.r k x.n,Nat.mul_comm k x.n] at a
    exact a
  · have pu := Nat.lt_of_lt_of_le c.pv c.tol
    have pos : 0 < c.b^x.r*c.u^x.n := Nat.mul_pos (Nat.pow_pos c.pb) (Nat.pow_pos pu)
    have fail := dropExponent pk pr c.pb (amplify pos bad c.a)
    exact decide_eq_false (Nat.not_le_of_lt fail)

def rise (c : Cost) : Rise where
  test t := test c (flip t)
  mono := fun le h => checked.mpr (monotone (flip_le le) (checked.mp h))
  openFail := by
    intro x h
    obtain ⟨y,lt,bad⟩ := open_failure h
    have t := flip_lt lt
    rw [unflip] at t
    exact ⟨flip y,t,by rw [unflip]; exact bad⟩

end FEP.LogPower
