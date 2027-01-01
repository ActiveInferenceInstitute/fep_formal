import PolicyMargins
import FepSketches.temporal_inference

/-!
# How much of a prior difference survives an observation?

Compare two normalized filters along a realized record. The estimate uses
the larger evidence. A separate one-observer version guarantees the other
filter is even defined, without looking up its evidence.
-/

namespace FilterActions

open FEP FEP.FiniteMarkovDynamics FEP.TemporalInference Finset

variable {S Y : Type*} [Fintype S] [Fintype Y]

theorem inhabited (p : FiniteLaw S) : Nonempty S := by
  by_contra! he
  have h := p.sum_one
  simp at h

theorem tv_comm (p q : FiniteLaw S) : totalVariation p q = totalVariation q p := by
  unfold totalVariation
  exact congrArg _ (sum_congr rfl fun _ _ ↦ abs_sub_comm _ _)

theorem tv_le_one (p q : FiniteLaw S) : totalVariation p q ≤ 1 := by
  have h : ∑ s, |p s - q s| ≤ ∑ s, (p s + q s) := by
    apply sum_le_sum
    intro s _
    exact abs_le.mpr ⟨by linarith [p.nonneg s], by linarith [q.nonneg s]⟩
  rw [sum_add_distrib, p.sum_one, q.sum_one] at h
  unfold totalVariation
  linarith

/-- Charge the evidence mismatch to the part of the likelihood cap
unused by each state. This avoids paying twice for normalization. -/
theorem evidence_slack (p q : FiniteLaw S) (L : FiniteKernel S Y) (y : Y)
    {M : ℝ} (hM : ∀ s, L s y ≤ M) :
    |L.predictive q y - L.predictive p y| ≤ ∑ s, |p s - q s| * (M - L s y) := by
  have h : L.predictive q y - L.predictive p y =
      ∑ s, (p s - q s) * (M - L s y) := by
    simp only [FiniteKernel.predictive_mass, sub_mul, mul_sub, sum_sub_distrib,
      ← sum_mul, p.sum_one, q.sum_one]
    ring
  rw [h]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun s _ ↦ by rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hM s))]

/-- One-sided bound in unnormalized units. Only the reference evidence
is needed on the left, even when the other evidence is smaller. -/
theorem posterior_scaled (p q : FiniteLaw S) (L : FiniteKernel S Y) (y : Y)
    (hp : 0 < L.predictive p y) (hq : 0 < L.predictive q y)
    {M : ℝ} (hM : ∀ s, L s y ≤ M) :
    totalVariation (L.posterior p y hp) (L.posterior q y hq) * L.predictive p y ≤
      totalVariation p q * M := by
  let P := L.posterior p y hp
  let Q := L.posterior q y hq
  have cell (s : S) : |P s - Q s| * L.predictive p y ≤
      |p s - q s| * L s y + Q s * |L.predictive q y - L.predictive p y| := by
    have he : (P s - Q s) * L.predictive p y =
        (p s - q s) * L s y + Q s * (L.predictive q y - L.predictive p y) := by
      rw [sub_mul, sub_mul, mul_sub, show P s * L.predictive p y = _ from
        L.posterior_mul_predictive p y hp s, show Q s * L.predictive q y = _ from
        L.posterior_mul_predictive q y hq s]
      ring
    calc
      _ = |(P s - Q s) * L.predictive p y| := by rw [abs_mul, abs_of_pos hp]
      _ ≤ _ := by
        rw [he]
        apply (abs_add_le _ _).trans
        rw [abs_mul, abs_mul, abs_of_nonneg (L.nonneg s y), abs_of_nonneg (Q.nonneg s)]
  have h := sum_le_sum (s := univ) fun s _ ↦ cell s
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, Q.sum_one, one_mul] at h
  have hz := evidence_slack p q L y hM
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at hz
  change (1 / 2 : ℝ) * (∑ s, |P s - Q s|) * _ ≤ _
  unfold totalVariation
  linarith

/-- Pathwise prediction and filtering. The two priors must be propagated
through the same kernel and conditioned on the same symbol. -/
theorem filter_step (p q : FiniteLaw S) (T : FiniteKernel S S)
    (L : FiniteKernel S Y) (y : Y)
    (hp : 0 < forwardEvidence p T L y) (hq : 0 < forwardEvidence q T L y)
    {d M : ℝ} (hd : HasDobrushinBound T d) (h0 : 0 ≤ M) (hM : ∀ s, L s y ≤ M) :
    totalVariation (forwardFilter p T L y hp) (forwardFilter q T L y hq) ≤
      d * M / max (forwardEvidence p T L y) (forwardEvidence q T L y) *
        totalVariation p q := by
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (lt_max_of_lt_left hp)).mpr
  have hpred : totalVariation (T.predictive p) (T.predictive q) * M ≤
      d * M * totalVariation p q := by
    exact (mul_le_mul_of_nonneg_right (hd.2 p q) h0).trans_eq (by ring)
  rcases le_total (forwardEvidence q T L y) (forwardEvidence p T L y) with h | h
  · rw [max_eq_left h]
    exact (posterior_scaled (T.predictive p) (T.predictive q) L y hp hq hM).trans hpred
  · rw [max_eq_right h, tv_comm]
    have h' := posterior_scaled (T.predictive q) (T.predictive p) L y hq hp hM
    rw [tv_comm (T.predictive q)] at h'
    exact h'.trans hpred

/-- A time-varying transition and the realized column of its sensor law. -/
structure Reading (S Y : Type*) [Fintype S] [Fintype Y] where
  T : FiniteKernel S S
  L : FiniteKernel S Y
  y : Y
  d : ℝ
  lo : ℝ
  hi : ℝ
  mixes : HasDobrushinBound T d
  bounds : ∀ s, L s y ∈ Set.Icc lo hi

namespace Reading

variable (w : Reading S Y)

def evidence (p : FiniteLaw S) : ℝ := forwardEvidence p w.T w.L w.y

noncomputable def update (p : FiniteLaw S) (hp : 0 < w.evidence p) : FiniteLaw S :=
  forwardFilter p w.T w.L w.y hp

noncomputable def factor (p q : FiniteLaw S) : ℝ :=
  w.d * w.hi / max (w.evidence p) (w.evidence q)

theorem hi_nonneg (p : FiniteLaw S) : 0 ≤ w.hi := by
  obtain ⟨s⟩ := inhabited p
  exact (w.L.nonneg s w.y).trans (w.bounds s).2

/-- A reference-only radius, capped at the diameter of the probability simplex. -/
noncomputable def radius (p : FiniteLaw S) (r : ℝ) : ℝ :=
  min 1 (w.d * w.hi / w.evidence p * r)

/-- A strict slack test guarantees that the next symbol is possible under
every prior in the current ball. A positive column floor is unnecessary. -/
theorem reference_step (p q : FiniteLaw S) {r : ℝ} (hr : totalVariation p q ≤ r)
    (hp : 0 < w.evidence p)
    (room : (w.hi - w.lo) * (w.d * r) < w.evidence p) :
    ∃ hq : 0 < w.evidence q, totalVariation (w.update p hp) (w.update q hq) ≤
      w.radius p r := by
  have hwidth : 0 ≤ w.hi - w.lo := by
    obtain ⟨s⟩ := inhabited p
    exact sub_nonneg.mpr ((w.bounds s).1.trans (w.bounds s).2)
  have pred := (w.mixes.2 p q).trans (mul_le_mul_of_nonneg_left hr w.mixes.1)
  have hz : |w.evidence q - w.evidence p| ≤
      (w.hi - w.lo) * totalVariation (w.T.predictive p) (w.T.predictive q) :=
    PolicyMargins.score_bound _ _ (fun s ↦ w.L s w.y) w.bounds
  have hq : 0 < w.evidence q := by
    have h := hz.trans_lt ((mul_le_mul_of_nonneg_left pred hwidth).trans_lt room)
    linarith [(abs_lt.mp h).1]
  refine ⟨hq, le_min (tv_le_one _ _) ?_⟩
  have hn := mul_nonneg w.mixes.1 (w.hi_nonneg p)
  apply (filter_step p q w.T w.L w.y hp hq w.mixes (w.hi_nonneg p)
    (fun s ↦ (w.bounds s).2)).trans
  exact mul_le_mul (div_le_div_of_nonneg_left hn hp (le_max_left _ _)) hr
    (totalVariation_nonneg _ _) (div_nonneg hn hp.le)

end Reading

/-- The product is along the common realized suffix, with the larger
evidence chosen independently at every step, even when the ordering flips. -/
theorem suffix_product (w : ℕ → Reading S Y) (p q : ℕ → FiniteLaw S) (n : ℕ)
    (follow : ∀ i < n, ∃ (hp : 0 < (w i).evidence (p i)) (hq : 0 < (w i).evidence (q i)),
      p (i+1) = (w i).update (p i) hp ∧ q (i+1) = (w i).update (q i) hq) :
    totalVariation (p n) (q n) ≤
      (∏ i ∈ range n, (w i).factor (p i) (q i)) * totalVariation (p 0) (q 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hp, hq, ep, eq⟩ := follow n (Nat.lt_succ_self n)
    have hprev := ih fun i hi ↦ follow i (Nat.lt_succ_of_lt hi)
    have hn : 0 ≤ (w n).factor (p n) (q n) :=
      div_nonneg (mul_nonneg (w n).mixes.1 ((w n).hi_nonneg (p n)))
        (hp.le.trans (le_max_left _ _))
    rw [ep, eq, prod_range_succ, mul_comm _ ((w n).factor _ _), mul_assoc]
    exact (filter_step (p n) (q n) (w n).T (w n).L (w n).y hp hq
      (w n).mixes ((w n).hi_nonneg (p n)) (fun s ↦ ((w n).bounds s).2)).trans
        (mul_le_mul_of_nonneg_left hprev hn)

end FilterActions
