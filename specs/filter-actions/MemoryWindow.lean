import ActionTrace

/-!
# How much recent evidence suffices for the current decision?

Store reference gains newest first. Taking a list prefix then means taking
a chronological suffix of the observations. Start every window at the
diameter of the probability simplex, so the incoming laws are unrestricted.
-/

namespace FilterActions.MemoryWindow

open FEP FEP.FiniteMarkovDynamics FEP.ControlledMarkov FEP.VariationalDuality

noncomputable def capped : List ℝ → ℝ
  | [] => 1
  | k :: ks => min 1 (k * capped ks)

theorem cap_le_one (ks : List ℝ) : capped ks ≤ 1 := by
  cases ks with
  | nil => exact le_rfl
  | cons => exact min_le_left _ _

theorem prefix_bound (xs ys : List ℝ) (hx : ∀ k ∈ xs, 0 ≤ k) :
    capped (xs ++ ys) ≤ xs.prod := by
  induction xs with
  | nil => simpa using cap_le_one ys
  | cons k ks ih =>
    simp only [List.forall_mem_cons] at hx
    rw [List.cons_append, capped, List.prod_cons]
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (ih hx.2) hx.1)

theorem window_bound (ks : List ℝ) (h : ∀ k ∈ ks, 0 ≤ k) (n : ℕ) :
    capped ks ≤ (ks.take n).prod := by
  have hb := prefix_bound (ks.take n) (ks.drop n)
    (fun k hk ↦ h k (List.mem_of_mem_take hk))
  simpa using hb

/-- This is the exact minimum over all windows, including length zero. -/
theorem attains (ks : List ℝ) : ∃ n ≤ ks.length, capped ks = (ks.take n).prod := by
  induction ks with
  | nil => exact ⟨0, le_rfl, rfl⟩
  | cons k ks ih =>
    rcases le_total 1 (k * capped ks) with h | h
    · exact ⟨0, Nat.zero_le _, min_eq_left h⟩
    obtain ⟨n, hn, e⟩ := ih
    refine ⟨n+1, Nat.succ_le_succ hn, ?_⟩
    rw [capped, min_eq_right h, e, List.take_succ_cons, List.prod_cons]

theorem certificate_iff (ks : List ℝ) (h : ∀ k ∈ ks, 0 ≤ k)
    (width gap : ℝ) (hw : 0 ≤ width) :
    width * capped ks < gap ↔ ∃ n ≤ ks.length, width * (ks.take n).prod < gap := by
  constructor
  · obtain ⟨n, hn, e⟩ := attains ks
    exact fun hg ↦ ⟨n, hn, e ▸ hg⟩
  · rintro ⟨n, _, hn⟩
    exact (mul_le_mul_of_nonneg_left (window_bound ks h n) hw).trans_lt hn

theorem shortest (ks : List ℝ) (h : ∀ k ∈ ks, 0 ≤ k)
    (width gap : ℝ) (hw : 0 ≤ width) (win : width * capped ks < gap) :
    ∃ n ≤ ks.length, width * (ks.take n).prod < gap ∧
      ∀ m < n, gap ≤ width * (ks.take m).prod := by
  classical
  have hex := (certificate_iff ks h width gap hw).mp win
  obtain ⟨hl, hw'⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, hl, hw', fun m hm ↦ le_of_not_gt fun hg ↦ ?_⟩
  exact Nat.find_min hex hm ⟨hm.le.trans hl, hg⟩

variable {S Y A : Type*} [Fintype S] [Fintype Y]

/-- Common time-varying readings with both updates defined. The stored
gains depend only on the first filter. -/
inductive Track (Y : Type*) [Fintype Y] : List ℝ → FiniteLaw S → FiniteLaw S → Prop where
  | start (p q : FiniteLaw S) : Track Y [] p q
  | step {ks : List ℝ} {p q : FiniteLaw S}
      (w : Reading S Y) (hp : 0 < w.evidence p) (hq : 0 < w.evidence q)
      (before : Track Y ks p q) :
      Track Y (w.d * w.hi / w.evidence p :: ks) (w.update p hp) (w.update q hq)

variable {ks : List ℝ} {p q : FiniteLaw S}

theorem Track.gains (t : Track Y ks p q) : ∀ k ∈ ks, 0 ≤ k := by
  induction t with
  | start => simp
  | @step ks p q w hp hq before ih =>
    exact List.forall_mem_cons.mpr
      ⟨div_nonneg (mul_nonneg w.mixes.1 (w.hi_nonneg p)) hp.le, ih⟩

theorem Track.bound (t : Track Y ks p q) : totalVariation p q ≤ capped ks := by
  induction t with
  | start => exact tv_le_one _ _
  | @step ks p q w hp hq before ih =>
    apply le_min (tv_le_one _ _)
    have hn := mul_nonneg w.mixes.1 (w.hi_nonneg p)
    apply (filter_step p q w.T w.L w.y hp hq w.mixes (w.hi_nonneg p)
      (fun s ↦ (w.bounds s).2)).trans
    exact mul_le_mul (div_le_div_of_nonneg_left hn hp (le_max_left _ _)) ih
      (totalVariation_nonneg _ _) (div_nonneg hn hp.le)

/-- Different rivals may use different recent windows. -/
theorem Track.select [Fintype A] [Nonempty A] (t : Track Y ks p q)
    (loss : A → S → ℝ) (a : A)
    (margin : ∀ b, b ≠ a → ∃ lo hi : ℝ, lo ≤ hi ∧
      (∀ s, loss b s - loss a s ∈ Set.Icc lo hi) ∧
      ∃ n ≤ ks.length, (hi - lo) * (ks.take n).prod <
        expectation p (loss b) - expectation p (loss a)) :
    finiteArgmin (fun b ↦ expectation q (loss b)) = a := by
  refine (loss_wins loss p (capped ks) a ?_).selected t.bound
  intro b hb
  obtain ⟨lo, hi, hl, hcol, win⟩ := margin b hb
  exact ⟨lo, hi, hl, hcol, (certificate_iff ks t.gains _ _
    (sub_nonneg.mpr hl)).mpr win⟩

end FilterActions.MemoryWindow
