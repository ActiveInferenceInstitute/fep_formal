import SelectiveReport

/-!
# Hard capacity for a batch of second reports

A batch has been observed. Each index has a conditional net saving from
acquiring its own extra report, with no spillovers. At most k reports
can be bought in this batch. A common shadow price certifies an optimal
subset even against fractional competitors.
-/

namespace FEP.CapacityReport

open SelectiveReport
noncomputable section

variable {I : Type*} [Fintype I]

/-- Fractional relaxation of a hard cardinality constraint. -/
structure Feasible (k : ℕ) (q : I → ℝ) : Prop where
  lo : ∀ i, 0 ≤ q i
  hi : ∀ i, q i ≤ 1
  budget : (∑ i, q i) ≤ (k : ℝ)

/-- Expected saving at the given inclusion probabilities. -/
def payoff (v q : I → ℝ) : ℝ := ∑ i, q i * v i

/-- The price applies to capacity. Any actual report fee is already in v. -/
def bound (v : I → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  k * t + ∑ i, max 0 (v i - t)

/-- Cost of deviating from the threshold at one index. -/
def mismatch (v q t : ℝ) : ℝ :=
  (1 - q) * max 0 (v - t) + q * max 0 (t - v)

theorem gap (v q : I → ℝ) (k : ℕ) (t : ℝ) :
    bound v k t - payoff v q =
      (k - ∑ i, q i) * t + ∑ i, mismatch (v i) (q i) t := by
  unfold bound payoff
  rw [add_sub_assoc, ← Finset.sum_sub_distrib, sub_mul, sub_add_eq_add_sub,
    Finset.sum_mul, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold mismatch
  rcases le_total (v i) t with h | h
  · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]
    ring

variable (v : I → ℝ) {k : ℕ} {q : I → ℝ} {t : ℝ}

private theorem mismatch_nonneg (hq : Feasible k q) (i : I) :
    0 ≤ mismatch (v i) (q i) t :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr (hq.hi i)) (le_max_left _ _))
    (mul_nonneg (hq.lo i) (le_max_left _ _))

theorem weak (hq : Feasible k q) (ht : 0 ≤ t) : payoff v q ≤ bound v k t := by
  rw [← sub_nonneg, gap]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hq.budget) ht)
    (Finset.sum_nonneg fun i _ => mismatch_nonneg v hq i)

theorem tight_iff (hq : Feasible k q) (ht : 0 ≤ t) :
    payoff v q = bound v k t ↔
      (t = 0 ∨ (∑ i, q i) = (k : ℝ)) ∧
      ∀ i, (t < v i → q i = 1) ∧ (v i < t → q i = 0) := by
  rw [eq_comm, ← sub_eq_zero, gap,
    add_eq_zero_iff_of_nonneg (mul_nonneg (sub_nonneg.mpr hq.budget) ht)
      (Finset.sum_nonneg fun i _ => mismatch_nonneg v hq i),
    mul_eq_zero, sub_eq_zero, or_comm, eq_comm (a := (k : ℝ)),
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mismatch_nonneg v hq i)]
  simp only [Finset.mem_univ, forall_const]
  apply and_congr_right'
  apply forall_congr'
  intro i
  rcases lt_trichotomy (v i) t with h | h | h
  · simp [mismatch, max_eq_left (sub_nonpos.mpr h.le),
      max_eq_right (sub_nonneg.mpr h.le), h, h.not_gt, sub_eq_zero, h.ne']
  · simp [mismatch, h]
  · simp [mismatch, max_eq_left (sub_nonpos.mpr h.le),
      max_eq_right (sub_nonneg.mpr h.le), h, h.not_gt, sub_eq_zero, h.ne', eq_comm (a := (1 : ℝ))]

/-- Inclusion probabilities of a deterministic subset. -/
def choose (s : Finset I) (i : I) : ℝ := by
  classical
  exact if i ∈ s then 1 else 0

theorem choose_sum (s : Finset I) : ∑ i, choose s i = (s.card : ℝ) := by
  classical
  simp [choose]

theorem feasible_choose {s : Finset I} (hs : s.card ≤ k) : Feasible k (choose s) := by
  classical
  constructor
  · intro i
    unfold choose
    split <;> norm_num
  · intro i
    unfold choose
    split <;> norm_num
  · rw [choose_sum]
    exact_mod_cast hs

omit [Fintype I] in
/-- A favorable exchange exists if an omitted score exceeds a selected one.
A positive omitted score also rules out slack. -/
private theorem exchange (s : Finset I) (hs : s.card ≤ k)
    (best : ∀ r : Finset I, r.card ≤ k → ∑ i ∈ r, v i ≤ ∑ i ∈ s, v i) :
    (∀ i ∈ s, 0 ≤ v i) ∧
    ∀ j ∉ s, (0 < v j → s.card = k) ∧ ∀ i ∈ s, v j ≤ v i := by
  classical
  constructor
  · intro i hi
    have h := best (s.erase i) (le_trans (Finset.card_erase_le ..) hs)
    rw [Finset.sum_erase_eq_sub hi] at h
    linarith
  · intro j hj
    constructor
    · intro hpos
      by_contra ne
      have h := best (insert j s) (by
        rw [Finset.card_insert_of_notMem hj]
        exact Nat.succ_le_of_lt (lt_of_le_of_ne hs ne))
      rw [Finset.sum_insert hj] at h
      linarith
    · intro i hi
      have hji : j ∉ s.erase i := fun h => hj (Finset.mem_of_mem_erase h)
      have h := best (insert j (s.erase i)) (by
        rwa [Finset.card_insert_of_notMem hji, Finset.card_erase_add_one hi])
      rw [Finset.sum_insert hji, Finset.sum_erase_eq_sub hi] at h
      linarith

/-- A hard optimum and a matching nonnegative price always exist, including
empty batches, zero capacity and spare capacity. -/
theorem attainment_price (k : ℕ) :
    ∃ (s : Finset I) (t : ℝ), s.card ≤ k ∧ 0 ≤ t ∧ payoff v (choose s) = bound v k t ∧
      (t = 0 ∨ ∃ i, v i = t) := by
  classical
  let sets := (Finset.univ : Finset I).powerset.filter fun s => s.card ≤ k
  have mem (s : Finset I) : s ∈ sets ↔ s.card ≤ k := by simp [sets]
  obtain ⟨s, hs, hopt⟩ := Finset.exists_max_image sets (fun r => ∑ i ∈ r, v i)
    ⟨∅, (mem _).mpr (by simp)⟩
  have hk := (mem s).mp hs
  obtain ⟨safe, exch⟩ := exchange v s hk (fun r hr => hopt r ((mem r).mpr hr))
  let prices := insert 0 ((Finset.univ.filter fun i => i ∉ s).image v)
  have zero : (0 : ℝ) ∈ prices := Finset.mem_insert_self _ _
  obtain ⟨t, ht, high⟩ := Finset.exists_max_image prices id ⟨0, zero⟩
  have hn : 0 ≤ t := high _ zero
  have price : t = 0 ∨ ∃ j ∉ s, v j = t := by simpa [prices] using ht
  have knot : t = 0 ∨ ∃ i, v i = t := by
    rcases price with h | ⟨j, _, hj⟩
    · exact Or.inl h
    · exact Or.inr ⟨j, hj⟩
  refine ⟨s, t, hk, hn, (tight_iff v (feasible_choose hk) hn).mpr ⟨?_, ?_⟩, knot⟩
  · rcases price with h | ⟨j, hj, rfl⟩
    · exact Or.inl h
    · rcases hn.eq_or_lt with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [choose_sum, (exch j hj).1 h])
  · intro i
    constructor
    · intro hi
      have h : i ∈ s := by
        by_contra omitted
        exact hi.not_ge (high (v i) (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, omitted⟩))))
      simp [choose, h]
    · intro hi
      have h : i ∉ s := by
        intro selected
        apply hi.not_ge
        rcases price with h | ⟨j, hj, rfl⟩
        · exact h ▸ safe i selected
        · exact (exch j hj).2 i selected
      simp [choose, h]

theorem attainment (k : ℕ) :
    ∃ (s : Finset I) (t : ℝ), s.card ≤ k ∧ 0 ≤ t ∧ payoff v (choose s) = bound v k t := by
  obtain ⟨s, t, hs, ht, he, _⟩ := attainment_price v k
  exact ⟨s, t, hs, ht, he⟩

/-- One deterministic decision simultaneously maximizes fractional payoff
and attains the least upper bound over all nonnegative prices. -/
theorem duality (k : ℕ) :
    ∃ (s : Finset I) (t : ℝ), s.card ≤ k ∧
      IsGreatest (payoff v '' {q | Feasible k q}) (bound v k t) ∧
      IsLeast (bound v k '' Set.Ici 0) (payoff v (choose s)) := by
  obtain ⟨s, t, hs, ht, he⟩ := attainment v k
  refine ⟨s, t, hs, ⟨⟨choose s, feasible_choose hs, he⟩, ?_⟩, ⟨⟨t, ht, he.symm⟩, ?_⟩⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact weak v hq ht
  · rintro _ ⟨u, hu, rfl⟩
    exact weak v (feasible_choose hs) hu

/-- A supporting price controls the value at all other capacities. -/
theorem support (ht : 0 ≤ t) (h : payoff v q = bound v k t)
    {m : ℕ} {r : I → ℝ} (hr : Feasible m r) :
    payoff v r - payoff v q ≤ (m - (k : ℝ)) * t := by
  rw [h, sub_mul]
  have hw := weak v hr ht
  unfold bound at *
  linarith

/-- Realized optimal payoffs have diminishing marginal value. -/
theorem diminishing (k : ℕ) {a b d : I → ℝ}
    (ha : Feasible k a) (hb : Feasible (k + 1) b) (hd : Feasible (k + 2) d)
    (best : ∀ q, Feasible (k + 1) q → payoff v q ≤ payoff v b) :
    payoff v d - payoff v b ≤ payoff v b - payoff v a := by
  obtain ⟨s, t, hs, ht, he⟩ := attainment v (k + 1)
  have h : payoff v b = bound v (k + 1) t :=
    le_antisymm (weak v hb ht) (he ▸ best _ (feasible_choose hs))
  have low := support v ht h ha
  have high := support v ht h hd
  push_cast at low high
  linarith

section Batches

variable {B : Type*} [Fintype B] (p : FiniteLaw B) (w : B → I → ℝ)

/-- Mean number of acquisitions across batches. -/
def meanUse (r : B → I → ℝ) : ℝ := ∑ b, p b * ∑ i, r b i

def meanPayoff (r : B → I → ℝ) : ℝ := ∑ b, p b * payoff (w b) (r b)

/-- A common price controls the weaker mean-capacity problem even if a
particular batch exceeds k. A batch-specific price would not suffice. -/
theorem mean_bound {r : B → I → ℝ} (ht : 0 ≤ t)
    (hlo : ∀ b i, 0 ≤ r b i) (hhi : ∀ b i, r b i ≤ 1)
    (h : meanUse p r ≤ (k : ℝ)) :
    meanPayoff p w r ≤ ∑ b, p b * bound (w b) k t := by
  have hl (b : B) : 0 ≤ ∑ i, mismatch (w b i) (r b i) t := by
    apply Finset.sum_nonneg
    intro i _
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hhi b i)) (le_max_left _ _))
      (mul_nonneg (hlo b i) (le_max_left _ _))
  rw [← sub_nonneg, meanPayoff, ← Finset.sum_sub_distrib]
  calc
    0 ≤ (k - meanUse p r) * t := mul_nonneg (sub_nonneg.mpr h) ht
    _ = ∑ b, p b * ((k - ∑ i, r b i) * t) := by
      simp only [← mul_assoc, mul_sub, ← Finset.sum_mul, Finset.sum_sub_distrib,
        p.sum_one, one_mul, meanUse]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro b _
      rw [← mul_sub, gap]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hl b)) (p.nonneg b)

/-- The expected duality gap at a fixed common price vanishes exactly when
every supported batch meets its own certificate at that price. -/
theorem common_iff {r : B → I → ℝ} (ht : 0 ≤ t) (hr : ∀ b, Feasible k (r b)) :
    meanPayoff p w r = ∑ b, p b * bound (w b) k t ↔
    ∀ b, 0 < p b → payoff (w b) (r b) = bound (w b) k t := by
  have nn (b : B) : 0 ≤ p b * (bound (w b) k t - payoff (w b) (r b)) :=
    mul_nonneg (p.nonneg _) (sub_nonneg.mpr (weak _ (hr b) ht))
  rw [eq_comm, ← sub_eq_zero, meanPayoff, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun b _ => nn b)]
  simp only [Finset.mem_univ, forall_const]
  apply forall_congr'
  intro b
  rcases (p.nonneg b).eq_or_lt with hb | hb
  · simp [← hb]
  · rw [mul_eq_zero, sub_eq_zero, or_iff_right hb.ne', eq_comm]
    simp [hb]

end Batches

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  (loss : X → Bool → ℝ) (p : FiniteLaw X) (K : FiniteKernel X (Y × Z))

/-- Conditional saving, extended by zero where the free report is impossible. -/
def net (c : ℝ) (y : Y) : ℝ :=
  surplus loss p K c y / (first K).predictive p y

theorem net_joint (c : ℝ) (y : Y) :
    (first K).predictive p y * net loss p K c y = surplus loss p K c y := by
  unfold net
  by_cases hy : (first K).predictive p y = 0
  · rw [surplus_null _ _ _ _ _ hy, hy, zero_mul]
  · exact mul_div_cancel₀ _ hy

theorem net_shift (c d : ℝ) (y : Y) (h : (first K).predictive p y ≠ 0) :
    net loss p K (c + d) y = net loss p K c y - d := by
  apply mul_left_cancel₀ h
  rw [net_joint, mul_sub, net_joint, surplus_eq, surplus_eq]
  ring

end
end FEP.CapacityReport
