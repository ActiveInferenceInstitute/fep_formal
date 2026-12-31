import Init

/-!
Exact integer kernel of binary-mixture certification.

Pass the projected optimum p/q, and H/K = delta² / (4 t (1-t) epsilon)
for an interior target. Pass H/K = 0/1 for a clipped endpoint. If n is
the interval count and i the chosen index, then g = |q i - n p|.
The conclusion (2g)² H ≤ q² K n² is the denominator-cleared inequality
delta² (i/n - p/q)² ≤ t (1-t) epsilon in the interior case.
This is a proof about exact integer arithmetic. The analytic KL inequality
and the conversion from probability inputs are separate obligations.
-/

namespace FEP.BinaryMixture

/-- The fuel is a proof device. Starting with fuel H and n = 1 never
    leaves an unsatisfied stopping condition, even on the zero branch. -/
def grow (H K : Nat) : Nat → Nat → Nat
  | 0, n => n
  | fuel + 1, n =>
    if H ≤ K * n * n then n else grow H K fuel (2 * n)

def mesh (H K : Nat) : Nat := grow H K H 1

theorem grow_spec (H K : Nat) (hk : 0 < K) (fuel n : Nat)
    (hn : 0 < n) (hf : H ≤ n + fuel) :
    let m := grow H K fuel n
    0 < m ∧ H ≤ K * m * m ∧ ∃ j : Nat, m = n * 2^j := by
  induction fuel generalizing n with
  | zero =>
    have hkn : 0 < K*n := Nat.mul_pos hk hn
    have h : n ≤ K*n*n := Nat.le_mul_of_pos_left n hkn
    exact ⟨hn, Nat.le_trans (by simpa using hf) h, 0, by simp [grow]⟩
  | succ fuel ih =>
    by_cases done : H ≤ K * n * n
    · have step : grow H K (fuel+1) n = n := by rw [grow, ite_eq_left done]
      rw [step]
      exact ⟨hn, done, 0, by simp⟩
    · have step : grow H K (fuel+1) n = grow H K fuel (2*n) := by
        rw [grow, ite_eq_right done]
      rw [step]
      obtain ⟨hp, hb, j, hj⟩ := ih (2*n) (Nat.mul_pos (by decide) hn) (by
        apply Nat.le_trans hf
        rw [Nat.two_mul, Nat.add_assoc, Nat.add_comm fuel 1]
        exact Nat.add_le_add_left (Nat.add_le_add_right hn fuel) n)
      refine ⟨hp, hb, j+1, ?_⟩
      rw [hj, Nat.pow_succ]
      rw [Nat.mul_comm 2, Nat.mul_assoc, Nat.mul_comm 2]

/-- Nearest mesh index, taking the lower one exactly at half ties. -/
def nearest (p q n : Nat) : Nat :=
  let a := p*n
  a / q + if 2 * (a % q) > q then 1 else 0

def gap (p q n : Nat) : Nat :=
  let b := q * nearest p q n
  (p*n - b) + (b - p*n)

theorem nearest_spec (p q n : Nat) (hq : 0 < q) (hp : p ≤ q) :
    nearest p q n ≤ n ∧ 2 * gap p q n ≤ q := by
  have hprod := Nat.mul_le_mul_right n hp
  have hdiv := Nat.mod_add_div (p*n) q
  have hmod := Nat.mod_lt (p*n) hq
  let r := p*n % q
  let d := p*n / q
  have hd : r + q*d = p*n := hdiv
  have hdle : q*d ≤ p*n := hd ▸ Nat.le_add_left (q*d) r
  simp only [gap, nearest]
  split
  · rename_i hr
    have pos : 0 < r := Nat.pos_of_ne_zero (fun h => by
      change q < 2*r at hr
      rw [h, Nat.mul_zero] at hr
      exact Nat.not_lt_zero q hr)
    have smaller : q*d < q*n := by
      apply Nat.lt_of_lt_of_le _ hprod
      rw [← hd]
      exact Nat.lt_add_of_pos_left pos
    have lt : d < n := Nat.lt_of_not_le (fun h =>
      Nat.not_le_of_gt smaller (Nat.mul_le_mul_left q h))
    refine ⟨Nat.succ_le_of_lt lt, ?_⟩
    change 2 * ((p*n - q*(d+1)) + (q*(d+1) - p*n)) ≤ q
    rw [Nat.mul_succ, Nat.add_comm (q*d) q, ← hd,
        Nat.add_sub_add_right, Nat.add_sub_add_right,
        Nat.sub_eq_zero_of_le (Nat.le_of_lt hmod), Nat.zero_add]
    have hcomp := Nat.sub_add_cancel (Nat.le_of_lt hmod)
    have hc : q - r ≤ r := by
      apply Nat.le_of_add_le_add_right (b := r)
      rw [hcomp, ← Nat.two_mul]
      exact Nat.le_of_lt hr
    rw [Nat.two_mul]
    exact Nat.le_trans (Nat.add_le_add_left hc (q-r)) (Nat.le_of_eq hcomp)
  · rename_i hr
    simp only [Nat.add_zero]
    refine ⟨Nat.le_of_mul_le_mul_left (Nat.le_trans hdle hprod) hq, ?_⟩
    change 2 * ((p*n - q*d) + (q*d - p*n)) ≤ q
    rw [Nat.sub_eq_zero_of_le hdle, Nat.add_zero, ← hd, Nat.add_sub_cancel]
    exact Nat.le_of_not_gt hr

def solve (p q H K : Nat) : Nat × Nat :=
  let n := mesh H K
  (nearest p q n, n)

theorem solve_spec (p q H K : Nat) (hq : 0 < q) (hp : p ≤ q) (hk : 0 < K) :
    let (i,n) := solve p q H K
    0 < n ∧ i ≤ n ∧ (∃ j : Nat, n = 2^j) ∧ H ≤ K*n*n ∧
    (2 * ((p*n - q*i) + (q*i - p*n)))^2 * H ≤ q^2 * (K*n*n) := by
  obtain ⟨hn, hb, j, hj⟩ := grow_spec H K hk H 1 (by decide) (Nat.le_add_left H 1)
  obtain ⟨hi, hg⟩ := nearest_spec p q (mesh H K) hq hp
  refine ⟨hn, hi, ⟨j, by simpa [mesh] using hj⟩, hb, ?_⟩
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hg 2) hb

-- a=1/8, b=7/8, t=3/5, epsilon=1/262144.
example : solve 19 30 153600 1 = (324, 512) := by decide
example : solve 1 2 1 1 = (0, 1) := by decide
example : solve 1 1 0 1 = (1, 1) := by decide

/-- End-to-end encoding from rational predictions.  A,B,T share a positive
denominator M. U/V is the positive requested tolerance. The executable
interface checks the probability domain before evaluating this function.
Clipping uses truncated subtraction even when the action order is reversed. -/
def binary (A B T M U V : Nat) : Nat × Nat :=
  let d := A - B + (B - A)
  let r := if A ≤ B then T - A else A - T
  if r = 0 ∨ d = 0 then (0,1)
  else if d ≤ r then (1,1)
  else solve r d (d*d*V) (4*T*(M-T)*U)

/-- The interior branch supplies the rounding theorem with strictly
positive denominators. No normalization or fraction reduction is assumed. -/
theorem binary_interior (A B T M U V : Nat)
    (ht : 0 < T) (hm : T < M) (hu : 0 < U)
    (hr : 0 < (if A ≤ B then T - A else A - T))
    (hd : (if A ≤ B then T - A else A - T) < A - B + (B - A)) :
    let r := if A ≤ B then T - A else A - T
    let d := A - B + (B - A)
    let (i,n) := binary A B T M U V
    0 < n ∧ i ≤ n ∧ (∃ j : Nat, n = 2^j) ∧
    d*d*V ≤ 4*T*(M-T)*U*n*n ∧
    (2 * ((r*n - d*i) + (d*i - r*n)))^2 * (d*d*V) ≤
      d^2 * (4*T*(M-T)*U*n*n) := by
  have dp := Nat.lt_trans hr hd
  have kp : 0 < 4*T*(M-T)*U :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) ht) (Nat.sub_pos_of_lt hm)) hu
  have hn := not_or_intro (Nat.ne_of_gt hr) (Nat.ne_of_gt dp)
  unfold binary
  dsimp only
  rw [ite_eq_right hn, ite_eq_right (Nat.not_le_of_gt hd)]
  exact solve_spec _ _ _ _ dp (Nat.le_of_lt hd) kp

example : binary 5 35 24 40 1 262144 = (324,512) := by decide

end FEP.BinaryMixture
