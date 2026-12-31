import Std

/-!
A two-outcome Gibbs inequality by smoothing integer factors, and the shape
of the exponentiated Bernoulli divergence. Zero counts contribute 0^0 = 1.
-/
namespace FEP.BinaryGibbs

private theorem smooth {x s y : Nat} (l : x ≤ s) (h : s ≤ y) :
    x*y ≤ (x+y-s)*s := by
  have a := Nat.mul_le_mul_right (y-s) l
  rw [Nat.add_sub_assoc h,Nat.add_mul,Nat.mul_comm (y-s) s]
  have b := Nat.add_le_add_left a (x*s)
  rw [← Nat.mul_add,Nat.add_sub_of_le h] at b
  exact b

private theorem step {u x y n s : Nat} (h : s ≤ y)
    (e : u + y + x ≤ n*s + s) : u + (x+y-s) ≤ n*s := by
  rw [← Nat.add_sub_assoc (Nat.le_trans h (Nat.le_add_left y x)), ← Nat.add_assoc,
      Nat.add_right_comm]
  exact Nat.sub_le_iff_le_add.mpr e

private theorem am {x s y : Nat} (l : x ≤ s) (h : s ≤ y) (i j z : Nat)
    (e : i*x + j*y + z ≤ (i+j+1)*s) : x^i * y^j * z ≤ s^(i+j+1) := by
  induction i generalizing j z with
  | zero =>
    induction j generalizing z with
    | zero => simpa using e
    | succ j ih =>
      have hj := Nat.mul_le_mul_left j h
      simp only [Nat.zero_mul,Nat.zero_add,Nat.succ_mul] at e
      have hz : z ≤ s := Nat.le_of_add_le_add_left
        (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add hj h) _) e)
      have a := ih (z+y-s) (by
        rw [Nat.zero_mul,Nat.zero_add,Nat.zero_add]
        apply step h
        rw [Nat.succ_mul]; exact e)
      simp only [Nat.pow_zero,Nat.one_mul,Nat.zero_add] at *
      rw [Nat.pow_succ y,Nat.mul_assoc,Nat.mul_comm y z,Nat.pow_succ s (j+1)]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (smooth hz h))
        (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ a)
  | succ i ih =>
    induction j generalizing z with
    | zero =>
      simp only [Nat.zero_mul,Nat.add_zero,Nat.succ_mul] at e
      simp only [Nat.pow_zero,Nat.mul_one,Nat.add_zero]
      rcases Nat.le_total z s with a | a
      · rw [Nat.pow_succ s (i+1)]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left l _) a
      have b := ih 0 (x+z-s) (by
        rw [Nat.zero_mul,Nat.add_zero,Nat.add_zero]
        apply step a
        rw [Nat.succ_mul,Nat.add_right_comm _ z x]
        exact e)
      simp only [Nat.pow_zero,Nat.mul_one,Nat.add_zero] at b
      rw [Nat.pow_succ x,Nat.mul_assoc,Nat.pow_succ s (i+1)]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (smooth l a))
        (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ b)
    | succ j hj =>
      simp only [Nat.succ_mul,Nat.add_mul] at e
      rcases Nat.le_total z s with a | a
      · have b := hj (z+y-s) (by
          apply step h
          simp only [Nat.succ_mul,Nat.add_mul,Nat.zero_mul,Nat.zero_add,Nat.add_assoc] at e ⊢
          exact e)
        rw [Nat.pow_succ y,← Nat.mul_assoc,Nat.mul_assoc _ y z,Nat.mul_comm y z,
            Nat.pow_succ s (i+1+(j+1))]
        exact Nat.le_trans (Nat.mul_le_mul_left _ (smooth a h))
          (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ b)
      have b := ih (j+1) (x+z-s) (by
        apply step a
        simp only [Nat.succ_mul,Nat.add_mul] at e ⊢
        simpa only [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using e)
      rw [Nat.pow_succ x,Nat.mul_right_comm (x^i) x,Nat.mul_assoc _ x z,
        show i+1+(j+1)+1 = i+(j+1)+1+1 by rw [Nat.add_right_comm i 1 (j+1)],Nat.pow_succ s (i+(j+1)+1)]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (smooth l a))
        (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ b)

private theorem weighted {x s y i j : Nat} (l : x ≤ s) (h : s ≤ y) (p : 0 < s)
    (eq : i*x + j*y = (i+j)*s) : x^i * y^j ≤ s^(i+j) := by
  apply Nat.le_of_mul_le_mul_right _ p
  rw [← Nat.pow_succ]
  apply am l h
  rw [eq,Nat.succ_mul]
  exact Nat.le_refl _

def L (m i j : Nat) := j^i * (m-j)^(m-i)

theorem gibbs {m i j : Nat} (a : i ≤ m) (b : j ≤ m) : L m i j ≤ L m i i := by
  unfold L
  by_cases z : i = 0
  · rw [z,Nat.pow_zero,Nat.pow_zero,Nat.one_mul,Nat.one_mul,Nat.sub_zero]
    exact Nat.pow_le_pow_left (Nat.sub_le _ _) _
  by_cases t : i = m
  · rw [t,Nat.sub_self,Nat.pow_zero,Nat.pow_zero,Nat.mul_one,Nat.mul_one]
    exact Nat.pow_le_pow_left b _
  have pi := Nat.pos_of_ne_zero z
  have pc := Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne a t)
  have h : i*(j*(m-i))+(m-i)*((m-j)*i) = (i+(m-i))*(i*(m-i)) := by
    rw [Nat.add_sub_of_le a]
    calc
      _ = j*(i*(m-i))+(m-j)*(i*(m-i)) := by
        simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
      _ = _ := by rw [← Nat.add_mul,Nat.add_sub_of_le b]
  have k : (j*(m-i))^i*((m-j)*i)^(m-i) ≤ (i*(m-i))^(i+(m-i)) := by
    rcases Nat.le_total j i with d | d
    · exact weighted (Nat.mul_le_mul_right _ d)
        (by rw [Nat.mul_comm i]; exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_left d _))
        (Nat.mul_pos pi pc) h
    · rw [Nat.mul_comm,Nat.add_comm i]
      exact weighted (by rw [Nat.mul_comm i]; exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_left d _))
        (Nat.mul_le_mul_right _ d) (Nat.mul_pos pi pc)
        (by rw [Nat.add_comm,Nat.add_comm (m-i) i]; exact h)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.pow_pos (n := i) pc)
    (Nat.pow_pos (n := m-i) pi))
  rw [Nat.pow_add,Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,Nat.mul_pow] at k
  simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using k

/-- Cross-multiplied order between KL(i/m || q/m) and KL(j/m || q/m). -/
def R (m q i j : Nat) := L m i i * L m j q ≤ L m j j * L m i q

private theorem slope {m i j t q : Nat} (a : i ≤ j) (b : j ≤ m)
    (e : q*(m-t) ≤ t*(m-q)) :
    L m i t * L m j q ≤ L m j t * L m i q := by
  have f := Nat.pow_le_pow_left e (j-i)
  rw [Nat.mul_pow,Nat.mul_pow] at f
  have g := Nat.mul_le_mul_left (t^i*(m-t)^(m-j)*(q^i*(m-q)^(m-j))) f
  have d : m-i = m-j+(j-i) := by
    rw [← Nat.add_sub_assoc a, Nat.sub_add_cancel b]
  unfold L
  rw [d,Nat.pow_add,Nat.pow_add,
    show q^j = q^i*q^(j-i) by rw [← Nat.pow_add,Nat.add_sub_of_le a],
    show t^j = t^i*t^(j-i) by rw [← Nat.pow_add,Nat.add_sub_of_le a]]
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using g

private theorem ratio {q t m : Nat} (a : q ≤ t) : q*(m-t) ≤ t*(m-q) :=
  Nat.mul_le_mul a (Nat.sub_le_sub_left a _)

theorem right {q i j m : Nat} (a : q ≤ i) (b : i ≤ j) (c : j ≤ m) :
    R m q i j :=
  Nat.le_trans (slope b c (ratio a)) (Nat.mul_le_mul_right _ (gibbs c (Nat.le_trans b c)))

theorem left {q i j m : Nat} (a : j ≤ i) (b : i ≤ q) (c : q ≤ m) :
    R m q i j := by
  have d := Nat.le_trans b c
  have f := slope a d (ratio b)
  rw [Nat.mul_comm,Nat.mul_comm (L m i q)] at f
  exact Nat.le_trans f (Nat.mul_le_mul_right _ (gibbs (Nat.le_trans a d) d))

theorem range {l i h q m : Nat} (a : l ≤ i) (b : i ≤ h) (c : h ≤ m) (d : q ≤ m) :
    R m q (max l (min q h)) i ∧ (R m q i l ∨ R m q i h) := by
  rcases Nat.le_total i q with e | e
  · have f := Nat.le_min.mpr ⟨e,b⟩
    have g := Nat.le_trans a f
    rw [Nat.max_eq_right g]
    exact ⟨left f (Nat.min_le_left _ _) d,Or.inl (left a e d)⟩
  · rw [Nat.min_eq_left (Nat.le_trans e b)]
    exact ⟨right (Nat.le_max_right _ _) (Nat.max_le.mpr ⟨a,e⟩) (Nat.le_trans b c),
      Or.inr (right e b c)⟩

end FEP.BinaryGibbs
