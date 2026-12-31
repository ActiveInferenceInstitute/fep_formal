import ActionTrace

/-!
# What if the two filters use different models?

A row error before prediction and a column error during sensing have
different effects. Only shared mass can pay for sensor disagreement.
An observation is safe whenever enough predicted mass lies on states
where even the weakest allowed likelihood stays positive.
-/

namespace FilterActions.ModelError

open FEP FEP.FiniteMarkovDynamics FEP.TemporalInference FEP.ControlledMarkov
open FEP.VariationalDuality Finset

variable {S Y A : Type*} [Fintype S] [Fintype Y] [Fintype A]

theorem prediction (p q : FiniteLaw S) (T U : FiniteKernel S S) {d r τ : ℝ}
    (hr : totalVariation p q ≤ r) (hd : HasDobrushinBound T d)
    (rows : ∀ s, totalVariation (T.row s) (U.row s) ≤ τ) :
    totalVariation (T.predictive p) (U.predictive q) ≤ min 1 (d * r + τ) := by
  refine le_min (tv_le_one _ _) ?_
  have hrow : totalVariation (T.predictive q) (U.predictive q) ≤ τ := by
    have cell (s : S) :
        |T.predictive q s - U.predictive q s| ≤ ∑ i, q i * |T i s - U i s| := by
      rw [FiniteKernel.predictive_mass, FiniteKernel.predictive_mass, ← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      exact sum_le_sum fun i _ ↦ by rw [← mul_sub, abs_mul, abs_of_nonneg (q.nonneg i)]
    unfold totalVariation
    apply (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun s _ ↦ cell s))
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
    rw [sum_comm, mul_sum]
    calc
      _ ≤ ∑ i, q i * τ := by
        apply sum_le_sum
        intro i _
        rw [← mul_sum, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (rows i) (q.nonneg i)
      _ = τ := by rw [← sum_mul, q.sum_one, one_mul]
  apply le_trans _ (add_le_add ((hd.2 p q).trans (mul_le_mul_of_nonneg_left hr hd.1)) hrow)
  unfold totalVariation
  rw [← mul_add, ← sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ ↦ abs_sub_le _ _ _) (by norm_num)

/-- Split each state into its shared and unmatched masses. Apply the
same split to the likelihood and to the unused part of its cap. -/
theorem split_cell {p q l m M η : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hl : l ∈ Set.Icc 0 M) (hm : m ∈ Set.Icc 0 M) (he : |l - m| ≤ η) :
    |p*l - q*m| + |p*(M-l) - q*(M-m)| ≤ (M-η)*|p-q| + η*(p+q) := by
  have split (a b u v : ℝ) (hab : b ≤ a) (hb : 0 ≤ b)
      (hu : 0 ≤ u) (huv : |u - v| ≤ η) :
      |a*u - b*v| ≤ (a-b)*u + b*η := by
    rw [show a*u - b*v = (a-b)*u + b*(u-v) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hab) hu), abs_mul, abs_of_nonneg hb]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left huv hb)
  have hc : |(M-l)-(M-m)| ≤ η := by
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact he
  rcases le_total q p with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (add_le_add (split p q l m h hq hl.1 he)
      (split p q _ _ h hq (sub_nonneg.mpr hl.2) hc)).trans_eq (by ring)
  · rw [abs_sub_comm (p*l), abs_sub_comm (p*(M-l)), abs_of_nonpos (sub_nonpos.mpr h)]
    rw [abs_sub_comm] at he hc
    exact (add_le_add (split q p m l h hp hm.1 he)
      (split q p _ _ h hp (sub_nonneg.mpr hm.2) hc)).trans_eq (by ring)

/-- With a common likelihood cap M, every unit of shared mass costs
at most η instead of M. No lower bound on all emissions is needed. -/
theorem scaled (p q : FiniteLaw S) (L V : FiniteKernel S Y) (y : Y)
    (hp : 0 < L.predictive p y) (hq : 0 < V.predictive q y)
    {M η : ℝ} (hl : ∀ s, L s y ≤ M) (hv : ∀ s, V s y ≤ M)
    (he : ∀ s, |L s y - V s y| ≤ η) :
    totalVariation (L.posterior p y hp) (V.posterior q y hq) * L.predictive p y ≤
      (M-η) * totalVariation p q + η := by
  let P := L.posterior p y hp
  let Q := V.posterior q y hq
  have cell (s : S) :
      |P s - Q s| * L.predictive p y ≤ |p s * L s y - q s * V s y| +
        Q s * |V.predictive q y - L.predictive p y| := by
    have eq : (P s - Q s) * L.predictive p y =
        (p s * L s y - q s * V s y) + Q s * (V.predictive q y - L.predictive p y) := by
      rw [sub_mul, mul_sub, show P s * L.predictive p y = _ from
        L.posterior_mul_predictive p y hp s, show Q s * V.predictive q y = _ from
        V.posterior_mul_predictive q y hq s]
      ring
    rw [← abs_of_pos hp, ← abs_mul, eq, abs_of_pos hp]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg (Q.nonneg s)]
  have h := sum_le_sum (s := univ) fun s _ ↦ cell s
  rw [← sum_mul, sum_add_distrib, ← sum_mul, Q.sum_one, one_mul] at h
  have hz : |V.predictive q y - L.predictive p y| ≤
      ∑ s, |p s * (M - L s y) - q s * (M - V s y)| := by
    have eq : V.predictive q y - L.predictive p y =
        ∑ s, (p s * (M - L s y) - q s * (M - V s y)) := by
      simp only [FiniteKernel.predictive_mass, mul_sub, sum_sub_distrib, ← sum_mul,
        p.sum_one, q.sum_one]
      ring
    rw [eq]
    exact abs_sum_le_sum_abs _ _
  have b := h.trans (add_le_add le_rfl hz)
  rw [← sum_add_distrib] at b
  have c := b.trans (sum_le_sum fun s _ ↦ split_cell (p.nonneg s) (q.nonneg s)
    ⟨L.nonneg s y, hl s⟩ ⟨V.nonneg s y, hv s⟩ (he s))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, p.sum_one, q.sum_one] at c
  change (1 / 2 : ℝ) * (∑ s, |P s - Q s|) * _ ≤ _
  unfold totalVariation
  linarith

theorem posterior (p q : FiniteLaw S) (L V : FiniteKernel S Y) (y : Y)
    (hp : 0 < L.predictive p y) (hq : 0 < V.predictive q y)
    {M η : ℝ} (hl : ∀ s, L s y ≤ M) (hv : ∀ s, V s y ≤ M)
    (he : ∀ s, |L s y - V s y| ≤ η) :
    totalVariation (L.posterior p y hp) (V.posterior q y hq) *
      max (L.predictive p y) (V.predictive q y) ≤
        (M-η) * totalVariation p q + η := by
  rcases le_total (V.predictive q y) (L.predictive p y) with h | h
  · rw [max_eq_left h]
    exact scaled p q L V y hp hq hl hv he
  · rw [max_eq_right h, tv_comm, tv_comm p]
    exact scaled q p V L y hq hp hv hl fun s ↦ (abs_sub_comm _ _).trans_le (he s)

noncomputable def safe (L : FiniteKernel S Y) (y : Y) (η : ℝ) (s : S) : ℝ :=
  if η < L s y then 1 else 0

/-- A support test based on the mass that cannot all be moved to a
state whose perturbed likelihood might vanish. -/
theorem possible (p q : FiniteLaw S) (L V : FiniteKernel S Y) (y : Y)
    {r η : ℝ} (hr : totalVariation p q ≤ r) (he : ∀ s, |L s y - V s y| ≤ η)
    (room : (∀ s, η < L s y) ∨ r < expectation p (safe L y η)) : 0 < V.predictive q y := by
  have h := PolicyMargins.score_bound p q (safe L y η) (low := 0) (high := 1)
    (fun s ↦ by unfold safe; split <;> norm_num)
  have pos : 0 < expectation q (safe L y η) := by
    rcases room with all | room
    · simp only [expectation, safe, ite_eq_left (all _), mul_one, q.sum_one, zero_lt_one]
    · linarith [(abs_le.mp h).1]
  by_contra! hn
  have null := (sum_eq_zero_iff_of_nonneg
    (s := univ) (fun s _ ↦ mul_nonneg (q.nonneg s) (V.nonneg s y))).mp
    (le_antisymm hn ((V.predictive q).nonneg y))
  apply pos.ne'
  apply sum_eq_zero
  intro s hs
  unfold safe
  split
  · rename_i hy
    have v : 0 < V s y := by linarith [(abs_le.mp (he s)).2]
    rw [(mul_eq_zero.mp (null s hs)).resolve_right v.ne', zero_mul]
  · exact mul_zero _

/-- Exact support criterion for a free TV ball of predictions and a single
column tolerance. At equality move all safe mass to one unsafe state and
redirect the unsafe rows to a different output symbol. -/
theorem support_iff (p : FiniteLaw S) (L : FiniteKernel S Y) (y z : Y) (hz : z ≠ y)
    (r η : ℝ) :
    (∀ (q : FiniteLaw S) (V : FiniteKernel S Y), totalVariation p q ≤ r →
      (∀ s, |L s y - V s y| ≤ η) → 0 < V.predictive q y) ↔
      (∀ s, η < L s y) ∨ r < expectation p (safe L y η) := by
  classical
  refine ⟨fun h ↦ ?_, fun room q V hr he ↦ possible p q L V y hr he room⟩
  by_contra! bad
  obtain ⟨⟨i, hi⟩, hr⟩ := bad
  let w := expectation p (safe L y η)
  let a := FiniteLaw.pointMass i
  have hs (s : S) : safe L y η s ∈ Set.Icc (0 : ℝ) 1 := by
    unfold safe
    split <;> norm_num
  have hw : 0 ≤ w := sum_nonneg fun s _ ↦ mul_nonneg (p.nonneg s) (hs s).1
  let q : FiniteLaw S := {
    mass := fun s ↦ p s - p s * safe L y η s + w * a s
    nonneg := fun s ↦ add_nonneg
      (sub_nonneg.mpr (mul_le_of_le_one_right (p.nonneg s) (hs s).2))
      (mul_nonneg hw (a.nonneg s))
    sum_one := by
      rw [sum_add_distrib, sum_sub_distrib, p.sum_one, ← mul_sum, a.sum_one]
      change 1 - w + w * 1 = 1
      ring }
  let V : FiniteKernel S Y := {
    mass := fun s b ↦ if η < L s y then L s b else if b = z then 1 else 0
    nonneg := by
      intro s b
      split
      · exact L.nonneg s b
      · split <;> norm_num
    sum_one := by
      intro s
      by_cases ht : η < L s y <;> simp [ht, L.sum_one] }
  have dist : totalVariation p q ≤ r := by
    have cell (s : S) : |p s - q s| ≤ p s * safe L y η s + w * a s := by
      change |p s - (p s - p s * safe L y η s + w * a s)| ≤ _
      rw [show p s - (p s - p s * safe L y η s + w * a s) =
        p s * safe L y η s - w * a s by ring]
      exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (mul_nonneg (p.nonneg s) (hs s).1),
        abs_of_nonneg (mul_nonneg hw (a.nonneg s))])
    have t := sum_le_sum (s := univ) fun s _ ↦ cell s
    rw [sum_add_distrib, ← mul_sum, a.sum_one, mul_one] at t
    change (∑ s, |p s - q s|) ≤ w + w at t
    change w ≤ r at hr
    unfold totalVariation
    linarith
  have col (s : S) : |L s y - V s y| ≤ η := by
    by_cases ht : η < L s y
    · simpa [V, ht] using (L.nonneg i y).trans hi
    · simpa [V, ht, hz.symm, abs_of_nonneg (L.nonneg s y)] using le_of_not_gt ht
  apply (h q V dist col).ne'
  rw [FiniteKernel.predictive_mass]
  refine sum_eq_zero fun s _ ↦ ?_
  by_cases ht : η < L s y
  · have hne : s ≠ i := fun eq ↦ (not_lt.mpr hi) (eq ▸ ht)
    simp [q, safe, ht, a, FiniteLaw.pointMass, hne]
  · simp [V, ht, hz.symm]

/-- The transition budget controls each row. The sensor budget and cap
refer to the observed column. Both may vary with the selected action. -/
structure Budget (A Y : Type*) where
  τ : A → ℝ
  η : A → Y → ℝ
  cap : A → Y → ℝ
  κ : A → A → ℝ
  order : ∀ a y, η a y ≤ cap a y
  nonneg : ∀ a b, 0 ≤ κ a b

variable (B : Budget A Y)
    (cost alt : A → S → ℝ) (T U : A → FiniteKernel S S) (L V : A → FiniteKernel S Y)

/-- Only differences of costs matter. Shared state costs cancel. -/
structure Within : Prop where
  transition : ∀ a s, totalVariation ((T a).row s) ((U a).row s) ≤ B.τ a
  sensor : ∀ a y s, |L a s y - V a s y| ≤ B.η a y
  upper : ∀ a y s, V a s y ≤ B.cap a y
  contrast : ∀ a b s, (alt a s - alt b s) - (cost a s - cost b s) ≤ B.κ a b

noncomputable def predicted (a : A) (d r : ℝ) : ℝ := min 1 (d * r + B.τ a)

noncomputable def nextRadius (a : A) (y : Y) (d r Z : ℝ) : ℝ :=
  min 1 (((B.cap a y - B.η a y) * predicted B a d r + B.η a y) / Z)

omit [Fintype A] in
theorem reference_step (h : Within B cost alt T U L V)
    (p q : FiniteLaw S) (a : A) (y : Y) {d r : ℝ} (hr : totalVariation p q ≤ r)
    (hd : HasDobrushinBound (T a) d) (hl : ∀ s, L a s y ≤ B.cap a y)
    (hp : 0 < forwardEvidence p (T a) (L a) y)
    (room : (∀ s, B.η a y < L a s y) ∨
      predicted B a d r < expectation ((T a).predictive p) (safe (L a) y (B.η a y))) :
    ∃ hq : 0 < forwardEvidence q (U a) (V a) y,
      totalVariation (forwardFilter p (T a) (L a) y hp)
        (forwardFilter q (U a) (V a) y hq) ≤
          nextRadius B a y d r (forwardEvidence p (T a) (L a) y) := by
  have pred := prediction p q _ _ hr hd (h.transition a)
  have hq := possible _ _ _ _ _ pred (h.sensor a y) room
  refine ⟨hq, le_min (tv_le_one _ _) ((le_div_iff₀ hp).mpr ?_)⟩
  apply (scaled _ _ _ _ _ hp hq hl (h.upper a y) (h.sensor a y)).trans
  exact add_le_add (mul_le_mul_of_nonneg_left pred (sub_nonneg.mpr (B.order a y))) le_rfl

noncomputable def risk (c : A → S → ℝ) (p : FiniteLaw S) (a : A) : ℝ := expectation p (c a)

omit [Fintype A] [Fintype S] in
theorem cost_errors {a b : A} {ea eb : ℝ}
    (ha : ∀ s, |alt a s - cost a s| ≤ ea) (hb : ∀ s, |alt b s - cost b s| ≤ eb)
    (s : S) : (alt a s - alt b s) - (cost a s - cost b s) ≤ ea + eb := by
  linarith [(abs_le.mp (ha s)).2, (abs_le.mp (hb s)).1]

omit [Fintype A] in
/-- At a perturbed law, playing a instead of b loses at most the
contrast error and the transport charge, less any reference advantage. -/
theorem regret (p q : FiniteLaw S) (a b : A) {lo hi κ r : ℝ}
    (bounds : ∀ s, cost a s - cost b s ∈ Set.Icc lo hi)
    (err : ∀ s, (alt a s - alt b s) - (cost a s - cost b s) ≤ κ)
    (hr : totalVariation p q ≤ r) :
    risk alt q a - risk alt q b ≤
      (hi - lo) * r + κ - (risk cost p b - risk cost p a) := by
  have h := PolicyMargins.score_bound p q (fun s ↦ cost a s - cost b s) bounds
  have width : 0 ≤ hi - lo := by
    obtain ⟨s⟩ := inhabited p
    exact sub_nonneg.mpr ((bounds s).1.trans (bounds s).2)
  have change := (abs_le.mp h).2.trans (mul_le_mul_of_nonneg_left hr width)
  have shift : expectation q (fun s ↦ (alt a s - alt b s) - (cost a s - cost b s)) ≤ κ := by
    apply (sum_le_sum (s := univ) fun s _ ↦
      mul_le_mul_of_nonneg_left (err s) (q.nonneg s)).trans
    rw [← sum_mul, q.sum_one, one_mul]
  simp only [risk, expectation, mul_sub, sum_sub_distrib] at change shift ⊢
  linarith

def Margin (p : FiniteLaw S) (r : ℝ) (a : A) : Prop :=
  ∀ b, b ≠ a → ∃ lo hi : ℝ, (∀ s, cost a s - cost b s ∈ Set.Icc lo hi) ∧
    (hi - lo) * r + B.κ a b < risk cost p b - risk cost p a

omit [Fintype A] [Fintype Y] in
theorem wins (p : FiniteLaw S) (a : A) {r : ℝ} (gap : Margin B cost p r a)
    (err : ∀ b s, (alt a s - alt b s) - (cost a s - cost b s) ≤ B.κ a b) :
    Wins (risk alt) p r a := by
  intro q hr b hne
  obtain ⟨lo, hi, bounds, hm⟩ := gap b hne
  exact sub_neg.mp ((regret cost alt p q a b bounds (err b) hr).trans_lt (sub_neg.mpr hm))

/-- Check only the reference record, cost table and error budgets.
The action at the end of the record is also certified. -/
inductive Certified : FiniteLaw S → ℝ → List (A × Y) → A → FiniteLaw S → ℝ → Prop where
  | done (p : FiniteLaw S) (r : ℝ) (a : A) (win : Margin B cost p r a) :
      Certified p r [] a p r
  | step {p f : FiniteLaw S} {r u d : ℝ} {a b : A} {y : Y} {tail : List (A × Y)}
      (win : Margin B cost p r a)
      (hd : HasDobrushinBound (T a) d) (hl : ∀ s, L a s y ≤ B.cap a y)
      (hp : 0 < forwardEvidence p (T a) (L a) y)
      (room : (∀ s, B.η a y < L a s y) ∨
        predicted B a d r < expectation ((T a).predictive p) (safe (L a) y (B.η a y)))
      (rest : Certified (forwardFilter p (T a) (L a) y hp)
        (nextRadius B a y d r (forwardEvidence p (T a) (L a) y)) tail b f u) :
      Certified p r ((a, y) :: tail) b f u

variable [Nonempty A]

/-- Every admitted alternative model realizes the same greedy action log
on the same observation word, with a certified terminal belief radius. -/
theorem synchronize {p f : FiniteLaw S} {r u : ℝ} {b : A} {log : List (A × Y)}
    (cert : Certified B cost T L p r log b f u)
    (h : Within B cost alt T U L V)
    (q : FiniteLaw S) (hq : totalVariation p q ≤ r) :
    Run (risk cost) T L p log b f ∧
      ∃ g, Run (risk alt) U V q log b g ∧ totalVariation f g ≤ u := by
  have original (s : FiniteLaw S) (a : A) (v : ℝ) (hv : 0 ≤ v)
      (gap : Margin B cost s v a) : finiteArgmin (risk cost s) = a := by
    apply (wins B cost cost s a gap (fun b _ ↦ by rw [sub_self]; exact B.nonneg a b)).selected
    rwa [totalVariation_self]
  induction cert generalizing q with
  | done p r a win =>
    exact ⟨.done _ _ (original p a r ((totalVariation_nonneg p q).trans hq) win),
      q, .done _ _ ((wins B cost alt p a win (h.contrast a)).selected hq), hq⟩
  | @step p f r u d a b y tail win hd hl hp room _ ih =>
    obtain ⟨hz, hb⟩ := reference_step B cost alt T U L V h p q a y hq hd hl hp room
    obtain ⟨first, g, second, last⟩ := ih _ hb
    exact ⟨.step (original p a r ((totalVariation_nonneg p q).trans hq) win) hp first,
      g, .step ((wins B cost alt p a win (h.contrast a)).selected hq) hz second, last⟩

end FilterActions.ModelError
