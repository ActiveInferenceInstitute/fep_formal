import Recorder

/-!
# Which public records preserve all binary decisions?

Compare two finite laws, allowing zero masses in either. The public record
preserves all tests iff the two mass vectors are proportional on each fiber.
The witness is one stochastic decoder independent of the test and of the
true hypothesis. A failed minor gives a strictly positive loss at a specified
operating point. No ordering or positivity of the record alphabet is assumed.
-/
namespace FEP.Curve
open FEP.FeedbackTesting FEP.VariationalDuality Finset
noncomputable section
open Classical
variable {D Z : Type*} [Fintype D] (p q : FiniteLaw D) (f : D → Z)

def aligned : Prop := ∀ x y, f x = f y → p x * q y = p y * q x

def universal : Prop := ∀ u : D → ℝ, (∀ x, 0 ≤ u x ∧ u x ≤ 1) →
  FEP.Recorder.recovers p q f u

def piece (r : D → ℝ) (z : Z) (x : D) : ℝ := if f x = z then r x else 0

def mass (r : D → ℝ) (z : Z) : ℝ := ∑ x, piece f r z x

def pool (x : D) : ℝ := p x + q x

/-- The fallback on an impossible record is immaterial. -/
def reverseLaw (z : Z) (x : D) : ℝ :=
  if mass f (pool p q) z = 0 then p x
  else piece f (pool p q) z x / mass f (pool p q) z

omit [Fintype D] in
theorem piece_nonneg (r : D → ℝ) (h : ∀ x, 0 ≤ r x) (z : Z) (x : D) :
    0 ≤ piece f r z x := by
  unfold piece
  split
  · exact h x
  · exact le_rfl

theorem stochastic (z : Z) :
    (∀ x, 0 ≤ reverseLaw p q f z x) ∧ ∑ x, reverseLaw p q f z x = 1 := by
  by_cases e : mass f (pool p q) z = 0
  · simp only [reverseLaw, ite_eq_left e]
    exact ⟨p.nonneg, p.sum_one⟩
  · simp only [reverseLaw, ite_eq_right e]
    have hn := piece_nonneg f (pool p q) (fun x => add_nonneg (p.nonneg x) (q.nonneg x)) z
    refine ⟨fun x => div_nonneg (hn x) (sum_nonneg (fun y _ => hn y)), ?_⟩
    rw [← sum_div]
    exact div_self e

theorem split_mass (r : FiniteLaw D) (hr : r = p ∨ r = q)
    (h : aligned p q f) (z : Z) (x : D) :
    mass f r z * reverseLaw p q f z x = piece f r z x := by
  have hb (y : D) : piece f r z y ≤ piece f (pool p q) z y := by
    unfold piece pool
    split
    · rcases hr with e|e <;> rw [e] <;> linarith [p.nonneg y, q.nonneg y]
    · exact le_rfl
  have hn := piece_nonneg f r r.nonneg z
  unfold reverseLaw
  split
  · rename_i e
    have a : mass f r z = 0 := le_antisymm
      ((sum_le_sum (s := univ) (fun y _ => hb y)).trans e.le)
      (sum_nonneg (fun y _ => hn y))
    have b : piece f r z x = 0 := le_antisymm
      ((single_le_sum (fun y _ => hn y) (mem_univ x)).trans a.le) (hn x)
    rw [a, b, zero_mul]
  · rename_i e
    rw [← mul_div_assoc, div_eq_iff e]
    unfold mass
    rw [sum_mul, mul_sum]
    apply sum_congr rfl
    intro y _
    by_cases hx : f x = z
    · by_cases hy : f y = z
      · have a := h x y (hx.trans hy.symm)
        simp only [piece, ite_eq_left hx, ite_eq_left hy, pool]
        rcases hr with rfl|rfl <;> linarith
      · simp [piece,hy]
    · simp [piece,hx]

def simulate (u : D → ℝ) (z : Z) : ℝ := ∑ x, reverseLaw p q f z x * u x

theorem bounded (u : D → ℝ) (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (z : Z) :
    0 ≤ simulate p q f u z ∧ simulate p q f u z ≤ 1 := by
  obtain ⟨hn,hs⟩ := stochastic p q f z
  exact ⟨sum_nonneg (fun x _ => mul_nonneg (hn x) (hu x).1),
    (sum_le_sum (s := univ) (fun x _ =>
      mul_le_of_le_one_right (hn x) (hu x).2)).trans hs.le⟩

variable [Fintype Z]

theorem regroup (r : FiniteLaw D) (w : Z → ℝ) :
    expectation r (w ∘ f) = ∑ z, mass f r z * w z := by
  simp only [mass, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp [piece, ite_mul]

theorem exact_mean (r : FiniteLaw D) (hr : r = p ∨ r = q)
    (h : aligned p q f) (u : D → ℝ) :
    expectation r (simulate p q f u ∘ f) = expectation r u := by
  rw [regroup]
  simp only [simulate, mul_sum, ← mul_assoc, split_mass p q f r hr h]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp [piece, ite_mul]

/-- All operating points, using the same decoder even for utility functions
which were not chosen when the public record was designed. -/
theorem sufficient (h : aligned p q f) : universal p q f := by
  intro u hu
  exact ⟨simulate p q f u, bounded p q f u hu,
    (exact_mean p q f q (Or.inr rfl) h u).le, exact_mean p q f p (Or.inl rfl) h u⟩

def cut (c : ℝ) (x : D) : ℝ := if c * q x < p x then 1 else 0

theorem cut_bounds (c : ℝ) (x : D) :
    0 ≤ cut p q c x ∧ cut p q c x ≤ 1 := by
  unfold cut
  split <;> norm_num

theorem cut_threshold (c : ℝ) : Threshold p q (cut p q c) c := by
  intro x
  exact ⟨fun h => ite_eq_left h, fun h => ite_eq_right h.not_gt⟩

def price (x y : D) : ℝ := (p x + p y) / (q x + q y)

def deficit (x y : D) : ℝ := (p x * q y - p y * q x) / (q x + q y)

variable {f} in
omit [Fintype Z] in
theorem strict_loss (x y : D) (he : f x = f y) (hd : p y * q x < p x * q y)
    (w : Z → ℝ) (hw : ∀ z, 0 ≤ w z ∧ w z ≤ 1)
    (hs : expectation q (w ∘ f) ≤ expectation q (cut p q (price p q x y))) :
    0 < deficit p q x y ∧
    deficit p q x y ≤ expectation p (cut p q (price p q x y)) - expectation p (w ∘ f) := by
  have hq : 0 < q y := by
    by_contra! hn
    have e := le_antisymm hn (q.nonneg y)
    rw [e, mul_zero] at hd
    exact hd.not_ge (mul_nonneg (p.nonneg y) (q.nonneg x))
  have d := add_pos_of_nonneg_of_pos (q.nonneg x) hq
  have h := div_pos (sub_pos.mpr hd) d
  have a : p x - price p q x y * q x = deficit p q x y := by
    unfold price deficit
    field_simp
    ring
  have b : price p q x y * q y - p y = deficit p q x y := by
    unfold price deficit
    field_simp
    ring
  have l := FEP.MaskLoss.crossing p q _ (price p q x y) (cut_threshold p q _)
    (div_nonneg (add_nonneg (p.nonneg x) (p.nonneg y)) d.le) f w hw hs x y he
    (sub_pos.mp (a.symm ▸ (show 0 < deficit p q x y from h)))
    (sub_pos.mp (b.symm ▸ (show 0 < deficit p q x y from h)))
  rw [a,b,min_self] at l
  exact ⟨h,l⟩

omit [Fintype Z] in
theorem necessary (h : universal p q f) : aligned p q f := by
  have one (x y : D) (he : f x = f y) : p x * q y ≤ p y * q x := by
    by_contra! hd
    obtain ⟨w,hw,hs,hp⟩ := h _ (cut_bounds p q (price p q x y))
    obtain ⟨a,b⟩ := strict_loss p q x y he hd w hw hs
    linarith
  exact fun x y he => le_antisymm (one x y he) (one y x he.symm)

theorem universal_iff : universal p q f ↔ aligned p q f :=
  ⟨necessary p q f, sufficient p q f⟩

/-- One randomized decision rule for each report, preserving the distribution
of *every* action under each law. The report is available before choosing. -/
theorem finite_choices {A : Type*} [Fintype A]
    (h : aligned p q f) (k : D → A → ℝ)
    (hn : ∀ x a, 0 ≤ k x a) (hs : ∀ x, ∑ a, k x a = 1) :
    ∃ v : Z → A → ℝ, (∀ z a, 0 ≤ v z a) ∧ (∀ z, ∑ a, v z a = 1) ∧
    ∀ r : FiniteLaw D, r = p ∨ r = q → ∀ a,
      expectation r (fun x => v (f x) a) = expectation r (fun x => k x a) := by
  refine ⟨fun z a => simulate p q f (fun x => k x a) z, ?_, ?_, ?_⟩
  · exact fun z a => sum_nonneg (fun x _ =>
      mul_nonneg ((stochastic p q f z).1 x) (hn x a))
  · intro z
    simp only [simulate]
    rw [sum_comm]
    simp only [← mul_sum, hs, mul_one]
    exact (stochastic p q f z).2
  · exact fun r hr a => exact_mean p q f r hr h (fun x => k x a)

/-- An explicit minimal scalar report on the joint support. -/
def score (x : D) : ℝ := p x / (p x + q x)

theorem score_iff (x y : D) (hx : 0 < p x + q x) (hy : 0 < p y + q y) :
    score p q x = score p q y ↔ p x * q y = p y * q x := by
  unfold score
  rw [div_eq_div_iff hx.ne' hy.ne']
  constructor <;> intro h <;> linarith

theorem minimal : universal p q f ↔ ∀ x y, f x = f y →
    0 < p x + q x → 0 < p y + q y → score p q x = score p q y := by
  rw [universal_iff]
  constructor
  · exact fun h x y he hx hy => (score_iff p q x y hx hy).mpr (h x y he)
  · intro h x y he
    by_cases hx : 0 < p x + q x
    · by_cases hy : 0 < p y + q y
      · exact (score_iff p q x y hx hy).mp (h x y he hx hy)
      · have a : p y = 0 := by linarith [p.nonneg y, q.nonneg y]
        have b : q y = 0 := by linarith [p.nonneg y, q.nonneg y]
        rw [a,b,zero_mul,mul_zero]
    · have a : p x = 0 := by linarith [p.nonneg x, q.nonneg x]
      have b : q x = 0 := by linarith [p.nonneg x, q.nonneg x]
      rw [a,b,zero_mul,mul_zero]

omit [Fintype Z] in
/-- Once a sufficient record is available, adding fields cannot hurt. -/
theorem refine {Y : Type*} [Fintype Y] (g : D → Y)
    (hg : ∀ x y, g x = g y → f x = f y)
    (h : universal p q f) : universal p q g :=
  sufficient p q g (fun x y e => necessary p q f h x y (hg x y e))

/-- An episode-level mixture of two policies. An effect parameter changes
the entire episode law. No step-by-step independence is used here. -/
def blend (r : FiniteLaw D) (a : ℝ) : Prop :=
  ∀ x, r x = (1-a) * q x + a * p x

theorem authority (r : FiniteLaw D) (a : ℝ) (hr : blend p q r a) :
    universal r q f ↔ a = 0 ∨ universal p q f := by
  rw [universal_iff, universal_iff]
  constructor
  · intro h
    by_cases e : a = 0
    · exact Or.inl e
    right
    intro x y he
    have hh := h x y he
    rw [hr x,hr y] at hh
    exact mul_left_cancel₀ e (by linarith : a * (p x * q y) = a * (p y * q x))
  · intro h x y he
    rw [hr x,hr y]
    rcases h with e|e
    · rw [e]; ring
    · linear_combination a * e x y he

omit [Fintype Z] in
theorem blend_mean (r : FiniteLaw D) (a : ℝ) (hr : blend p q r a) (u : D → ℝ) :
    expectation r u = (1-a) * expectation q u + a * expectation p u := by
  simp only [expectation, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [hr x]
  ring

omit [Fintype Z] in
/-- Against the mixture, the same test remains optimal at its size, and
a conflicting pair costs at least a times the original deficit. -/
theorem scaled_loss (r : FiniteLaw D) (a : ℝ) (ha : 0 ≤ a ∧ a ≤ 1)
    (hr : blend p q r a)
    (x y : D) (he : f x = f y) (hd : p y * q x < p x * q y)
    (w : Z → ℝ) (hw : ∀ z, 0 ≤ w z ∧ w z ≤ 1)
    (hs : expectation q (w ∘ f) ≤ expectation q (cut p q (price p q x y))) :
    a * deficit p q x y ≤
      expectation r (cut p q (price p q x y)) - expectation r (w ∘ f) := by
  have b := (strict_loss p q x y he hd w hw hs).2
  rw [blend_mean p q r a hr,blend_mean p q r a hr]
  linarith [mul_le_mul_of_nonneg_left b ha.1,
    mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr ha.2)]
/-- For every feasible raw test, some public test attains at least its
power at no greater size. This compares the whole attainable frontier. -/
def covers : Prop := ∀ u : D → ℝ, (∀ x, 0 ≤ u x ∧ u x ≤ 1) →
  ∃ w : Z → ℝ, (∀ z, 0 ≤ w z ∧ w z ≤ 1) ∧
    expectation q (w ∘ f) ≤ expectation q u ∧
    expectation p u ≤ expectation p (w ∘ f)

theorem frontier : covers p q f ↔ aligned p q f := by
  constructor
  · intro h
    have one (x y : D) (he : f x = f y) : p x * q y ≤ p y * q x := by
      by_contra! hd
      obtain ⟨w,hw,hs,hp⟩ := h _ (cut_bounds p q (price p q x y))
      obtain ⟨a,b⟩ := strict_loss p q x y he hd w hw hs
      linarith
    exact fun x y he => le_antisymm (one x y he) (one y x he.symm)
  · intro h u hu
    obtain ⟨w,hw,hs,hp⟩ := sufficient p q f h u hu
    exact ⟨w,hw,hs,hp.ge⟩

omit [Fintype Z] in
theorem blend_optimal (r : FiniteLaw D) (a : ℝ) (ha : 0 ≤ a ∧ a ≤ 1)
    (hr : blend p q r a) (c : ℝ) (hc : 0 ≤ c)
    (u v : D → ℝ) (ht : Threshold p q u c) (hv : ∀ x, 0 ≤ v x ∧ v x ≤ 1)
    (hs : expectation q v ≤ expectation q u) : expectation r v ≤ expectation r u := by
  have b := most_powerful p q u v c hc ht hv hs
  rw [blend_mean p q r a hr,blend_mean p q r a hr]
  exact add_le_add (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr ha.2))
    (mul_le_mul_of_nonneg_left b ha.1)

end
end FEP.Curve
