import CapacityReport

/-!
# A hard budget with two possible gain vectors

Before learning the shared operating condition, choose a lottery over subsets.
Each draw must respect the cap. The informed comparator sees the condition.
The condition cannot depend on the outcome of the lottery.
-/

namespace FEP.MixtureReport

open CapacityReport
noncomputable section

variable {I : Type*} [Fintype I] {a b q u v : I → ℝ} {s t : Finset I}
  {k : ℕ} {p z r ta tb d : ℝ}

def mix (p : ℝ) (a b : I → ℝ) (i : I) := p * a i + (1 - p) * b i

def regret (v q x : I → ℝ) := payoff v x - payoff v q

/-- The same plan must work throughout the segment of gain vectors. -/
def Covers (k : ℕ) (a b q : I → ℝ) (r : ℝ) :=
  ∀ p : ℝ, p ∈ Set.Icc (0 : ℝ) 1 → ∀ x, Feasible k x → regret (mix p a b) q x ≤ r

theorem payoff_mix (p : ℝ) (a b q : I → ℝ) :
    payoff (mix p a b) q = p * payoff a q + (1 - p) * payoff b q := by
  unfold payoff mix
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem mix_payoff (p : ℝ) (a q x : I → ℝ) :
    payoff a (mix p q x) = p * payoff a q + (1 - p) * payoff a x := by
  unfold payoff mix
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem regret_mix (p : ℝ) (a b q x : I → ℝ) :
    regret (mix p a b) q x = p * regret a q x + (1 - p) * regret b q x := by
  unfold regret
  rw [payoff_mix, payoff_mix]
  ring

theorem mix_regret (p : ℝ) (a q v x : I → ℝ) :
    regret a (mix p q v) x = p * regret a q x + (1 - p) * regret a v x := by
  unfold regret
  rw [mix_payoff]
  ring

omit [Fintype I] in
private theorem convex {x y : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hx : x ≤ r) (hy : y ≤ r) :
    p * x + (1 - p) * y ≤ r := by
  calc
    _ ≤ p * r + (1 - p) * r := add_le_add (mul_le_mul_of_nonneg_left hx hp.1)
        (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hp.2))
    _ = _ := by ring

theorem feasible_mix (hp : p ∈ Set.Icc (0 : ℝ) 1) (hu : Feasible k u) (hv : Feasible k v) :
    Feasible k (mix p u v) := by
  constructor
  · exact fun i => add_nonneg (mul_nonneg hp.1 (hu.lo i))
      (mul_nonneg (sub_nonneg.mpr hp.2) (hv.lo i))
  · exact fun i => convex hp (hu.hi i) (hv.hi i)
  · unfold mix
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact convex hp hu.budget hv.budget

theorem endpoints :
    Covers k a b q r ↔ (∀ x, Feasible k x → regret a q x ≤ r) ∧
      (∀ x, Feasible k x → regret b q x ≤ r) := by
  constructor
  · intro h
    constructor
    · simpa [show mix 1 a b = a by funext i; simp [mix]] using h 1 ⟨zero_le_one, le_rfl⟩
    · simpa [show mix 0 a b = b by funext i; simp [mix]] using h 0 ⟨le_rfl, zero_le_one⟩
  · rintro ⟨ha, hb⟩ w hw x hx
    rw [regret_mix]
    exact convex hw (ha x hx) (hb x hx)

theorem upper (ha : 0 ≤ ta) (hb : 0 ≤ tb)
    (hua : bound a k ta - payoff a q ≤ r) (hub : bound b k tb - payoff b q ≤ r) :
    Covers k a b q r :=
  endpoints.mpr ⟨fun _ hx => (sub_le_sub_right (weak a hx ha) _).trans hua,
    fun _ hx => (sub_le_sub_right (weak b hx hb) _).trans hub⟩

/-- The adversary blends endpoint oracle payoffs, but uses a single price for the plan. -/
def guarantee (k : ℕ) (a b u v : I → ℝ) (z d : ℝ) :=
  z * payoff a u + (1 - z) * payoff b v - bound (mix z a b) k d

theorem lower (hq : Feasible k q) (hz : z ∈ Set.Icc (0 : ℝ) 1) (hd : 0 ≤ d)
    (hl : r ≤ guarantee k a b u v z d) :
    r ≤ regret a q u ∨ r ≤ regret b q v := by
  unfold guarantee at hl
  have h := weak (mix z a b) hq hd
  rw [payoff_mix] at h
  have e := convex hz (le_max_left (regret a q u) (regret b q v)) (le_max_right _ _)
  apply le_max_iff.mp
  unfold regret at e ⊢
  linarith

/-- A matching pair of prices and an adversarial mixture certify a lottery on two sets.
This lower bound applies even to arbitrary fractional inclusion probabilities. -/
theorem certified (hs : s.card ≤ k) (ht : t.card ≤ k) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hu : Feasible k u) (hv : Feasible k v)
    (ha : 0 ≤ ta) (hb : 0 ≤ tb) (hz : z ∈ Set.Icc (0 : ℝ) 1) (hd : 0 ≤ d)
    (hua : bound a k ta - payoff a (mix p (choose s) (choose t)) ≤ r)
    (hub : bound b k tb - payoff b (mix p (choose s) (choose t)) ≤ r)
    (hl : r ≤ guarantee k a b u v z d) :
    Feasible k (mix p (choose s) (choose t)) ∧
    Covers k a b (mix p (choose s) (choose t)) r ∧
    IsLeast {c | ∃ q, Feasible k q ∧ Covers k a b q c} r := by
  have hf := feasible_mix hp (feasible_choose hs) (feasible_choose ht)
  have hc := upper ha hb hua hub
  refine ⟨hf, hc, ⟨_, hf, hc⟩, ?_⟩
  rintro _ ⟨q, hq, h⟩
  rcases lower hq hz hd hl with h'|h'
  · exact h'.trans ((endpoints.mp h).1 u hu)
  · exact h'.trans ((endpoints.mp h).2 v hv)

section Lines
variable {J : Type*} (A B : J → ℝ)

/-- The two endpoint losses cross in this lottery if the slopes have opposite signs.
A repeated index always selects its own pure decision. -/
def balance (i j : J) : ℝ := by
  classical
  exact if B i < A i ∧ A j < B j then
    (B j - A j) / ((A i - B i) + (B j - A j)) else 1

theorem balance_mem (i j : J) : balance A B i j ∈ Set.Icc (0 : ℝ) 1 := by
  unfold balance
  split
  · rename_i h
    have h₁ := sub_pos.mpr h.1
    have h₂ := sub_pos.mpr h.2
    exact ⟨div_nonneg h₂.le (add_pos h₁ h₂).le,
      (div_le_iff₀ (add_pos h₁ h₂)).mpr (by linarith)⟩
  · exact ⟨zero_le_one, le_rfl⟩

def cost (i j : J) :=
  max (balance A B i j * A i + (1 - balance A B i j) * A j)
      (balance A B i j * B i + (1 - balance A B i j) * B j)

theorem pure (i : J) : cost A B i i = max (A i) (B i) := by
  unfold cost
  congr 1 <;> ring

/-- A pair of opposite slopes bounds the two half-intervals of supporting weights. -/
theorem cross {i j : J} (hi : B i < A i) (hj : A j < B j) (hr : r ≤ cost A B i j) :
    (r - B i) / (A i - B i) ≤ (B j - r) / (B j - A j) := by
  have h₁ := sub_pos.mpr hi
  have h₂ := sub_pos.mpr hj
  have h : balance A B i j * ((A i - B i) + (B j - A j)) = B j - A j := by
    unfold balance
    rw [ite_eq_left ⟨hi, hj⟩, div_mul_cancel₀ _ (add_pos h₁ h₂).ne']
  have tie : balance A B i j * A i + (1 - balance A B i j) * A j =
      balance A B i j * B i + (1 - balance A B i j) * B j := by linarith
  unfold cost at hr
  rw [← tie, max_self] at hr
  apply (div_le_div_iff₀ h₁ h₂).mpr
  have h' := congrArg (fun w => w * (A i - A j)) h
  linarith [mul_le_mul_of_nonneg_left hr (add_pos h₁ h₂).le]

/-- Elementary two-column minimax. Minimize over finitely many pure or balanced
pairs. The largest lower constraint on the adversarial weight satisfies all
upper constraints, since each opposing pair was tested. -/
theorem finite_pair [Fintype J] [Nonempty J] :
    ∃ (i j : J) (z : ℝ), z ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ x, cost A B i j ≤ z * A x + (1 - z) * B x := by
  classical
  obtain ⟨⟨i, j⟩, _, h⟩ := Finset.exists_min_image (Finset.univ : Finset (J × J))
    (fun pair => cost A B pair.1 pair.2) Finset.univ_nonempty
  let r := cost A B i j
  have hmin (x y : J) : r ≤ cost A B x y := h (x, y) (Finset.mem_univ _)
  have hpure (x : J) : r ≤ max (A x) (B x) := by
    rw [← pure]
    exact hmin x x
  let low (x : J) := if B x < A x then (r - B x) / (A x - B x) else 0
  obtain ⟨y, _, hy⟩ := Finset.exists_max_image Finset.univ low Finset.univ_nonempty
  let z := max 0 (low y)
  have h0 : 0 ≤ z := le_max_left _ _
  have h1 : z ≤ 1 := by
    refine max_le zero_le_one ?_
    dsimp [low]
    split
    · rename_i hpos
      apply (div_le_iff₀ (sub_pos.mpr hpos)).mpr
      linarith [(hpure y).trans_eq (max_eq_left hpos.le)]
    · exact zero_le_one
  refine ⟨i, j, z, ⟨h0, h1⟩, ?_⟩
  intro x
  change r ≤ _
  rcases lt_trichotomy (B x) (A x) with hpos | heq | hneg
  · have hlow : low x ≤ z := (hy x (Finset.mem_univ x)).trans (le_max_right _ _)
    dsimp [low] at hlow
    rw [ite_eq_left hpos, div_le_iff₀ (sub_pos.mpr hpos)] at hlow
    linarith
  · rw [← heq]
    linarith [(hpure x).trans_eq (max_eq_left heq.le)]
  · have hx : r ≤ B x := (hpure x).trans_eq (max_eq_right hneg.le)
    have hhigh : z ≤ (B x - r) / (B x - A x) := by
      have hzero := div_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hneg.le)
      refine max_le hzero ?_
      dsimp [low]
      split
      · rename_i hypos
        exact cross _ _ hypos hneg (hmin y x)
      · exact hzero
    rw [le_div_iff₀ (sub_pos.mpr hneg)] at hhigh
    linarith

end Lines

/-- For any two finite gain vectors we can attain the adversary's supporting
bound by randomizing between at most two cap-feasible subsets. The oracle at
each endpoint can use a single subset. -/
theorem attainment_two (a b : I → ℝ) (k : ℕ) :
    ∃ (s t u v : Finset I) (p z d : ℝ),
      s.card ≤ k ∧ t.card ≤ k ∧ u.card ≤ k ∧ v.card ≤ k ∧
      p ∈ Set.Icc (0 : ℝ) 1 ∧ z ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ d ∧
      Covers k a b (mix p (choose s) (choose t)) (guarantee k a b (choose u) (choose v) z d) ∧
      IsLeast {c | ∃ q, Feasible k q ∧ Covers k a b q c}
        (guarantee k a b (choose u) (choose v) z d) := by
  classical
  obtain ⟨u, ta, hu, hta, ea⟩ := attainment a k
  obtain ⟨v, tb, hv, htb, eb⟩ := attainment b k
  let J := {s : Finset I // s.card ≤ k}
  let : Nonempty J := ⟨⟨∅, by simp⟩⟩
  let A : J → ℝ := fun x => regret a (choose x.val) (choose u)
  let B : J → ℝ := fun x => regret b (choose x.val) (choose v)
  obtain ⟨s, t, z, hz, hm⟩ := finite_pair A B
  obtain ⟨x, d, hx, hd, he⟩ := attainment (mix z a b) k
  have hl : cost A B s t ≤ guarantee k a b (choose u) (choose v) z d := by
    unfold guarantee
    rw [← he, payoff_mix]
    have h := hm ⟨x, hx⟩
    change cost A B s t ≤ z * regret a (choose x) (choose u) +
      (1 - z) * regret b (choose x) (choose v) at h
    unfold regret at h
    linarith
  let p := balance A B s t
  have hp := balance_mem A B s t
  let q := mix p (choose s.val) (choose t.val)
  have ha : bound a k ta - payoff a q ≤ cost A B s t := by
    rw [← ea]
    change regret a q (choose u) ≤ _
    unfold q
    rw [mix_regret]
    exact le_max_left _ _
  have hb : bound b k tb - payoff b q ≤ cost A B s t := by
    rw [← eb]
    change regret b q (choose v) ≤ _
    unfold q
    rw [mix_regret]
    exact le_max_right _ _
  refine ⟨s.val, t.val, u, v, p, z, d, s.property, t.property, hu, hv, hp, hz, hd, ?_⟩
  exact (certified s.property t.property hp (feasible_choose hu) (feasible_choose hv)
    hta htb hz hd (ha.trans hl) (hb.trans hl) le_rfl).2

end
end FEP.MixtureReport
