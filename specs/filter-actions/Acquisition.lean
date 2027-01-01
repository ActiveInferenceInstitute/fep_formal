import ActionTrace

/-!
# Paying for conditionally independent binary readings

Work with two nonnegative joint masses instead of conditional probabilities.
A fee is charged only at nodes that actually buy a reading. Each child
optimizes separately, and a zero-mass child has zero cost.
-/

namespace FilterActions.Acquisition

inductive Plan where
  | left
  | right
  | sense (negative positive : Plan)

def depth : Plan → ℕ
  | .left | .right => 0
  | .sense l r => max (depth l) (depth r) + 1

variable (p c : ℝ)

/-- x and y are the joint masses of the two states at the current node. -/
noncomputable def loss : Plan → ℝ → ℝ → ℝ
  | .left, _, y => y
  | .right, x, _ => x
  | .sense l r, x, y => c * (x + y) +
      loss l (p*x) ((1-p)*y) + loss r ((1-p)*x) (p*y)

noncomputable def value : ℕ → ℝ → ℝ → ℝ
  | 0, x, y => min x y
  | n+1, x, y => min (min x y) (c * (x+y) +
      value n (p*x) ((1-p)*y) + value n ((1-p)*x) (p*y))

noncomputable def buy (n : ℕ) (x y : ℝ) : ℝ :=
  c * (x+y) + value p c n (p*x) ((1-p)*y) + value p c n ((1-p)*x) (p*y)

/-- A fixed contingent plan has a linear expected cost in initial masses. -/
theorem linear (a : Plan) (x y : ℝ) :
    loss p c a x y = x * loss p c a 1 0 + y * loss p c a 0 1 := by
  induction a generalizing x y with
  | left | right => simp [loss]
  | sense l r il ir =>
    simp only [loss]
    rw [il (p*x), ir ((1-p)*x), il (p*1), ir ((1-p)*1), il (p*0), ir ((1-p)*0)]
    ring

theorem stop_bound (n : ℕ) (x y : ℝ) : value p c n x y ≤ min x y := by
  cases n with
  | zero => exact le_rfl
  | succ => exact min_le_left _ _

theorem optimum (a : Plan) (n : ℕ) (h : depth a ≤ n) (x y : ℝ) :
    value p c n x y ≤ loss p c a x y := by
  induction a generalizing n x y with
  | left => exact (stop_bound p c n x y).trans (min_le_right _ _)
  | right => exact (stop_bound p c n x y).trans (min_le_left _ _)
  | sense l r il ir =>
    cases n with
    | zero => simp [depth] at h
    | succ n =>
      have hd := max_le_iff.mp (Nat.le_of_succ_le_succ h)
      exact (min_le_right _ _).trans
        (add_le_add (add_le_add le_rfl (il _ hd.1 _ _)) (ir _ hd.2 _ _))

theorem attained (n : ℕ) (x y : ℝ) :
    ∃ a, depth a ≤ n ∧ loss p c a x y = value p c n x y := by
  have stop (x y : ℝ) (k : ℕ) : ∃ a, depth a ≤ k ∧ loss p c a x y = min x y := by
    rcases le_total x y with h | h
    · exact ⟨.right, Nat.zero_le _, (min_eq_left h).symm⟩
    · exact ⟨.left, Nat.zero_le _, (min_eq_right h).symm⟩
  induction n generalizing x y with
  | zero => exact stop x y 0
  | succ n ih =>
    change ∃ a, depth a ≤ n+1 ∧ loss p c a x y = min (min x y) (buy p c n x y)
    rcases le_total (min x y) (buy p c n x y) with h | h
    · rw [min_eq_left h]
      exact stop x y _
    rw [min_eq_right h]
    obtain ⟨l, hl, el⟩ := ih (p*x) ((1-p)*y)
    obtain ⟨r, hr, er⟩ := ih ((1-p)*x) (p*y)
    refine ⟨.sense l r, Nat.succ_le_succ (max_le hl hr), ?_⟩
    rw [loss, el, er, buy]

theorem horizon (m n : ℕ) (h : m ≤ n) (x y : ℝ) :
    value p c n x y ≤ value p c m x y := by
  obtain ⟨a, ha, he⟩ := attained p c m x y
  exact (optimum p c a n (ha.trans h) x y).trans_eq he

theorem symmetry (n : ℕ) (x y : ℝ) : value p c n x y = value p c n y x := by
  induction n generalizing x y with
  | zero => exact min_comm _ _
  | succ n ih =>
    rw [value, value, min_comm x y, ih (p*x), ih ((1-p)*x)]
    congr 1
    ring

/-- The optimal loss is concave in the prior. An optimizer at the mixture
is a valid competitor at both endpoints. -/
theorem concave (n : ℕ) (b d t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let u := t*b + (1-t)*d
    t * value p c n (1-b) b + (1-t) * value p c n (1-d) d ≤
      value p c n (1-u) u := by
  intro u
  obtain ⟨a, ha, he⟩ := attained p c n (1-u) u
  apply (add_le_add (mul_le_mul_of_nonneg_left (optimum p c a n ha (1-b) b) ht.1)
    (mul_le_mul_of_nonneg_left (optimum p c a n ha (1-d) d) (sub_nonneg.mpr ht.2))).trans
  rw [← he, linear p c a (1-b), linear p c a (1-d), linear p c a (1-u)]
  unfold u
  exact le_of_eq (by ring)

theorem loss_nonneg (a : Plan) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hc : 0 ≤ c)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ loss p c a x y := by
  induction a generalizing x y with
  | left => exact hy
  | right => exact hx
  | sense l r il ir =>
    have h := sub_nonneg.mpr hp.2
    exact add_nonneg (add_nonneg (mul_nonneg hc (add_nonneg hx hy))
      (il _ _ (mul_nonneg hp.1 hx) (mul_nonneg h hy)))
      (ir _ _ (mul_nonneg h hx) (mul_nonneg hp.1 hy))

/-- On the left half, strict preference for information persists toward
the center. Symmetry gives the other half, and the horizon theorem makes
these symmetric regions nested. -/
theorem inward (hp : p ∈ Set.Icc (0 : ℝ) 1) (hc : 0 ≤ c) (n : ℕ)
    (b d : ℝ) (hb : 0 < b) (hbd : b ≤ d) (hd : d ≤ 1/2)
    (win : value p c n (1-b) b < min (1-b) b) :
    value p c n (1-d) d < min (1-d) d := by
  obtain ⟨a, ha, he⟩ := attained p c n (1-b) b
  rw [min_eq_right (show d ≤ 1-d by linarith)]
  apply (optimum p c a n ha (1-d) d).trans_lt
  have e : b * loss p c a (1-d) d =
      d * loss p c a (1-b) b - (d-b) * loss p c a 1 0 := by
    rw [linear p c a (1-d), linear p c a (1-b)]
    ring
  apply lt_of_mul_lt_mul_left _ hb.le
  rw [e, he, mul_comm b d]
  exact (sub_le_self _ (mul_nonneg (sub_nonneg.mpr hbd)
    (loss_nonneg p c a hp hc 1 0 zero_le_one le_rfl))).trans_lt
      (mul_lt_mul_of_pos_left (win.trans_le (min_le_right _ _)) (hb.trans_le hbd))

/-- Cheaper readings can only expand the set of strict improvements. -/
theorem fee (c' : ℝ) (h : c ≤ c') (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    value p c n x y ≤ value p c' n x y := by
  induction n generalizing x y with
  | zero => exact le_rfl
  | succ n ih =>
    have hn := sub_nonneg.mpr hp.2
    exact min_le_min le_rfl (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right h (add_nonneg hx hy))
      (ih _ _ (mul_nonneg hp.1 hx) (mul_nonneg hn hy)))
      (ih _ _ (mul_nonneg hn hx) (mul_nonneg hp.1 hy)))

theorem follow_error (b p : ℝ) :
    b * (1 - p) + (1 - b) * (1 - p) = 1 - p := by
  have key : b * (1 - p) + (1 - b) * (1 - p) = (b + (1 - b)) * (1 - p) := by ring
  rw [key]
  have h : b + (1 - b) = (1 : ℝ) := by ring
  rw [h]
  ring

theorem buy_band (b p c : ℝ) :
    c + (1 - p) < min b (1 - b) ↔ 1 - p + c < b ∧ b < p - c := by
  constructor
  · intro h
    rw [lt_min_iff] at h
    constructor
    · linarith [h.left]
    · have h1 : 1 - b > c + (1 - p) := by linarith [h.right]
      linarith
  · intro h
    rw [lt_min_iff]
    constructor
    · linarith [h.left]
    · have h1 : b < p - c := by linarith [h.right]
      linarith

/-- With one permitted reading, the optimal post-reading error is the
minimum of constant-left, constant-right and report-following risks. -/
theorem one_reading (b : ℝ) (hp : 1/2 ≤ p) :
    buy p c 0 (1-b) b = c + min (min b (1-b)) (1-p) := by
  simp only [buy, value]
  have e := follow_error b p
  have h : min (p*(1-b)) ((1-p)*b) + min ((1-p)*(1-b)) (p*b) =
      min (min b (1-b)) (1-p) := by
    rcases le_total b (1-p) with hl | hl
    · rw [min_eq_right (show (1-p)*b ≤ p*(1-b) by linarith),
        min_eq_right (show p*b ≤ (1-p)*(1-b) by linarith),
        min_eq_left (show b ≤ 1-b by linarith), min_eq_left hl]
      ring
    rcases le_total b p with hm | hm
    · rw [min_eq_right (show (1-p)*b ≤ p*(1-b) by linarith),
        min_eq_left (show (1-p)*(1-b) ≤ p*b by linarith),
        min_eq_right (le_min hl (by linarith : 1-p ≤ 1-b))]
      linarith
    · rw [min_eq_left (show p*(1-b) ≤ (1-p)*b by linarith),
        min_eq_left (show (1-p)*(1-b) ≤ p*b by linarith),
        min_eq_right (show 1-b ≤ b by linarith),
        min_eq_left (show 1-b ≤ 1-p by linarith)]
      ring
  rw [add_assoc, h, sub_add_cancel, mul_one]

theorem buy_iff (b : ℝ) (hp : 1/2 ≤ p) (hc : 0 ≤ c) :
    buy p c 0 (1-b) b < min (1-b) b ↔ 1-p+c < b ∧ b < p-c := by
  rw [one_reading p c b hp, min_comm (1-b) b, ← buy_band]
  rcases le_total (min b (1-b)) (1-p) with h | h
  · rw [min_eq_left h]
    constructor <;> intro hbad <;> linarith
  · rw [min_eq_right h]

/-- A fee that rules out the first reading in isolation can still buy
the option to adapt. One optimal continuation reads again only after a
positive report. Both branch choices are strict for 0 < c < 1/4. -/
theorem option_price (hc : 0 ≤ c) (hc' : c ≤ 1/4) :
    buy (3/4) c 1 (3/4) (1/4) = 5/32 + 11/8 * c := by
  norm_num [buy, value]
  repeat first | rw [min_eq_left (by linarith)] | rw [min_eq_right (by linarith)]
  ring

theorem option_threshold (hc : 0 ≤ c) (hc' : c ≤ 1/4) :
    buy (3/4) c 1 (3/4) (1/4) < 1/4 ↔ c < 3/44 := by
  rw [option_price c hc hc']
  constructor <;> intro h <;> linarith

theorem option_witness :
    value (3/4) (1/20) 1 (3/4) (1/4) = 1/4 ∧
    value (3/4) (1/20) 2 (3/4) (1/4) = 9/40 ∧
    loss (3/4) (1/20) (.sense .left (.sense .left .right)) (3/4) (1/4) = 9/40 := by
  norm_num [value, loss]

end FilterActions.Acquisition
