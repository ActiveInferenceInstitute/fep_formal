import FepPolicy.BinaryGibbs
import FepPolicy.ChannelGate

/-!
Order semantics of the logarithmic score, using only positive integer
likelihood ratios. Unit coordinates need no normalization or quotient.
-/
namespace FEP.LogRisk
open FEP.BinaryGibbs FEP.RealGate FEP.ChannelGate

/-- t times a difference of Bernoulli divergences is at most log(u/v).
L is a likelihood for an ordered sequence with i successes in m trials.
The self likelihood is maximal by BinaryGibbs.gibbs. -/
def Bound (m q u v i j : Nat) (t : Tick) :=
  (L m i i * L m j q)^t.r * v^(m*t.n) ≤
  (L m j j * L m i q)^t.r * u^(m*t.n)

private theorem cancel {a b c d u v r : Nat} (p : 0 < d) (e : a*d ≤ b*c)
    (h : b^r*v ≤ d^r*u) : a^r*v ≤ c^r*u := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := r) p)
  have f := Nat.pow_le_pow_left e r
  rw [Nat.mul_pow,Nat.mul_pow] at f
  rw [Nat.mul_right_comm, Nat.mul_right_comm (c^r), Nat.mul_comm (c^r),
    Nat.mul_assoc (d^r), Nat.mul_comm (c^r) u, ← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ f)
    (by rw [Nat.mul_right_comm]; exact Nat.mul_le_mul_right _ h)

private theorem mass {q m : Nat} (a : 0 < q) (b : q < m) (i : Nat) :
    0 < L m i q :=
  Nat.mul_pos (Nat.pow_pos a) (Nat.pow_pos (Nat.sub_pos_of_lt b))

private theorem own (m i : Nat) : 0 < L m i i := by
  have p (a : Nat) : 0 < a^a := by
    cases a with
    | zero => exact Nat.zero_lt_succ _
    | succ a => exact Nat.pow_pos (Nat.zero_lt_succ _)
  exact Nat.mul_pos (p _) (p _)

theorem order {q m i j a b u v : Nat} {t : Tick} (lo : 0 < q) (hi : q < m)
    (x : R m q i a) (y : R m q b j)
    (h : Bound m q u v a b t) : Bound m q u v i j t := by
  unfold Bound at *
  apply cancel (Nat.mul_pos (own _ _) (mass lo hi _)) _ h
  unfold R at x y
  have f := Nat.mul_le_mul x y
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using f

private theorem inflate {m i : Nat} (e : i ≤ m) (j : Nat) :
    FEP.BinaryComparison.top i m m = L m i i * m^m ∧
    FEP.BinaryComparison.bot i m j m = L m i j * m^m := by
  unfold FEP.BinaryComparison.top FEP.BinaryComparison.bot L
  have h := Nat.pow_add m i (m-i)
  rw [Nat.add_sub_of_le e] at h
  rw [h]
  simp only [Nat.mul_pow,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm, true_and]

private theorem scaledL {m i : Nat} (h : i ≤ m) (j d : Nat) :
    L (m*d) (i*d) (j*d) = L m i j ^ d * (d^m)^d := by
  unfold L
  rw [← Nat.sub_mul,← Nat.sub_mul,Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow]
  have e : d^m = d^i*d^(m-i) := by rw [← Nat.pow_add,Nat.add_sub_of_le h]
  rw [e,← Nat.mul_pow]
  simp only [Nat.mul_pow,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

private theorem common {x y z : Nat} (h : 0 < z) : x*z ≤ y*z ↔ x ≤ y :=
  ⟨fun f => Nat.le_of_mul_le_mul_right f h, Nat.mul_le_mul_right _⟩

theorem rescale {m q i j d u v : Nat} (p : 0 < d) (a : i ≤ m) (b : j ≤ m)
    (t : Tick) : Bound (m*d) (q*d) u v (i*d) (j*d) t ↔ Bound m q u v i j t := by
  unfold Bound
  rw [scaledL a,scaledL b,scaledL b,scaledL a,Nat.mul_right_comm m d,
      Nat.pow_mul v,Nat.pow_mul u]
  have g := Nat.pow_pos (n := d) (Nat.pow_pos (n := m) p)
  have h := Nat.pow_pos (n := t.r) (Nat.mul_pos g g)
  conv => rhs; rw [← Nat.pow_le_pow_iff_left (Nat.ne_of_gt p),← common h]
  simp only [Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm]

theorem executable_bound {m i j : Nat} (a : i ≤ m) (b : j ≤ m) (p : 0 < m)
    (q u v : Nat) (t : Tick) :
    FEP.SensorCut.check i j m q u v t.r t.n = true ↔ Bound m q u v i j t := by
  unfold FEP.SensorCut.check Bound
  rw [decide_eq_true_eq,(inflate a q).1,(inflate a q).2,(inflate b q).1,(inflate b q).2]
  have g := Nat.pow_pos (n := m) p
  conv => rhs; rw [← common (Nat.pow_pos (n := t.r) (Nat.mul_pos g g))]
  simp only [Nat.mul_pow,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm]

end FEP.LogRisk
