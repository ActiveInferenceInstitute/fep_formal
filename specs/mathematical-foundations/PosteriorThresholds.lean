import DecisionSufficiency

/-!
# How many binary decision tests separate a posterior chain?

A test separates two posteriors when its expected loss difference has
strictly opposite signs. A tie at either end does not count. Along a chain
of n + 1 distinct posterior masses, each affine test can separate at most
one adjacent pair. The n midpoint tickets suffice for every unequal pair.
-/

namespace FEP.PosteriorThresholds
open FEP.BinaryObservation FEP.DecisionSufficiency

noncomputable section
variable {n : ℕ} {p : Fin (n + 1) → ℝ} {I : Type*}

/-- An affine expected loss difference, with either sign of slope allowed. -/
def affineGap (a b x : ℝ) : ℝ := a * x + b

/-- An affine test cannot change sign strictly on two ordered intervals,
even if the intervals have a common endpoint. -/
theorem single_crossing {a b x y z w : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) (hzw : z ≤ w)
    (h : affineGap a b x * affineGap a b y < 0) :
    ¬ affineGap a b z * affineGap a b w < 0 := by
  intro h'
  unfold affineGap at h h'
  rcases le_total 0 a with ha | ha
  · have step := fun {u v : ℝ} (huv : u ≤ v) => mul_le_mul_of_nonneg_left huv ha
    rcases mul_neg_iff.mp h with h | h <;> rcases mul_neg_iff.mp h' with k | k <;>
      linarith only [h.1, h.2, k.1, k.2, step hxy, step hyz, step hzw]
  · have step := fun {u v : ℝ} (huv : u ≤ v) => mul_le_mul_of_nonpos_left huv ha
    rcases mul_neg_iff.mp h with h | h <;> rcases mul_neg_iff.mp h' with k | k <;>
      linarith only [h.1, h.2, k.1, k.2, step hxy, step hyz, step hzw]

/-- Every choice of an adjacent separator assigns distinct tests to distinct gaps. -/
theorem separators_injective (hp : StrictMono p) (a b : I → ℝ) (test : Fin n → I)
    (h : ∀ k, affineGap (a (test k)) (b (test k)) (p k.castSucc) *
      affineGap (a (test k)) (b (test k)) (p k.succ) < 0) :
    Function.Injective test := by
  have distinct {k l : Fin n} (hkl : k < l) : test k ≠ test l := by
    intro eq
    have hk := h k
    rw [eq] at hk
    exact single_crossing (hp.monotone Fin.castSucc_lt_succ.le)
      (hp.monotone (Fin.succ_le_castSucc_iff.mpr hkl))
      (hp.monotone Fin.castSucc_lt_succ.le) hk (h l)
  intro k l eq
  exact le_antisymm (le_of_not_gt fun hlt => distinct hlt eq.symm)
    (le_of_not_gt fun hlt => distinct hlt eq)

/-- A family of affine binary decision tests separating all adjacent pairs
on an increasing chain of n + 1 points must have at least n members. -/
theorem lower_bound [Fintype I] (hp : StrictMono p) (a b : I → ℝ)
    (h : ∀ k : Fin n, ∃ i, affineGap (a i) (b i) (p k.castSucc) *
      affineGap (a i) (b i) (p k.succ) < 0) :
    n ≤ Fintype.card I := by
  choose test ht using h
  simpa only [Fintype.card_fin] using
    Fintype.card_le_of_injective test (separators_injective hp a b test ht)

/-- The price strictly between consecutive masses. -/
def priceAt (p : Fin (n + 1) → ℝ) (k : Fin n) : ℝ :=
  (p k.castSucc + p k.succ) / 2

theorem price_between (hp : StrictMono p) (k : Fin n) :
    p k.castSucc < priceAt p k ∧ priceAt p k < p k.succ := by
  unfold priceAt
  constructor <;> linarith [hp (Fin.castSucc_lt_succ (i := k))]

/-- The midpoint just above the smaller endpoint separates the entire pair. -/
theorem midpoint_separates (hp : StrictMono p) {u v : Fin (n + 1)} (hne : u ≠ v) :
    ∃ k : Fin n, (p u - priceAt p k) * (p v - priceAt p k) < 0 := by
  have ordered {i j : Fin (n + 1)} (hij : i < j) :
      ∃ k : Fin n, (p i - priceAt p k) * (p j - priceAt p k) < 0 := by
    let k : Fin n := ⟨i.val, by omega⟩
    have hi : k.castSucc = i := Fin.ext rfl
    have hj : k.succ ≤ j := show i.val + 1 ≤ j.val from hij
    obtain ⟨hl, hr⟩ := price_between hp k
    rw [hi] at hl
    exact ⟨k, mul_neg_of_neg_of_pos (sub_neg.mpr hl)
      (sub_pos.mpr (hr.trans_le (hp.monotone hj)))⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact ordered h
  · obtain ⟨k, hk⟩ := ordered h
    exact ⟨k, by rw [mul_comm]; exact hk⟩

/-- Binary expected loss differences, with rows indexed by the hidden state. -/
def riskGap (loss : Bool → Bool → ℝ) (q : FiniteLaw Bool) : ℝ :=
  risk loss q true - risk loss q false

theorem riskGap_affine (loss : Bool → Bool → ℝ) (q : FiniteLaw Bool) :
    riskGap loss q = affineGap
      ((loss true true - loss true false) - (loss false true - loss false false))
      (loss false true - loss false false) (q true) := by
  have h : q true + q false = 1 := by simpa only [Fintype.sum_bool] using q.sum_one
  simp only [riskGap, risk, Fintype.sum_bool, affineGap, show q false = 1 - q true by linarith]
  ring

theorem ticket_riskGap (t : ℝ) (q : FiniteLaw Bool) :
    riskGap (ticket true t) q = q true - t := by
  rw [riskGap_affine]
  simp [ticket, affineGap]
  ring

variable {q : Fin (n + 1) → FiniteLaw Bool}

/-- Even arbitrary real loss tables need n binary tests to separate all pairs. -/
theorem binary_lower_bound [Fintype I] (hq : StrictMono fun j => q j true)
    (loss : I → Bool → Bool → ℝ)
    (h : ∀ u v, u ≠ v → ∃ i, riskGap (loss i) (q u) * riskGap (loss i) (q v) < 0) :
    n ≤ Fintype.card I := by
  apply lower_bound hq
    (fun i => (loss i true true - loss i true false) - (loss i false true - loss i false false))
    (fun i => loss i false true - loss i false false)
  intro k
  obtain ⟨i, hi⟩ := h k.castSucc k.succ Fin.castSucc_lt_succ.ne
  exact ⟨i, by simpa only [riskGap_affine] using hi⟩

/-- Exactly n fixed tickets suffice. Their prices are strictly interior even
when the chain includes pure posteriors. -/
theorem midpoint_tickets (hq : StrictMono fun j => q j true) :
    ∃ t : Fin n → ℝ, (∀ k, t k ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∀ u v, u ≠ v → ∃ k, riskGap (ticket true (t k)) (q u) *
        riskGap (ticket true (t k)) (q v) < 0 := by
  refine ⟨priceAt (fun j => q j true), ?_, ?_⟩
  · intro k
    obtain ⟨hl, hr⟩ := price_between hq k
    exact ⟨((q k.castSucc).nonneg true).trans_lt hl,
      hr.trans_le ((q k.succ).mass_mem_Icc true).2⟩
  · intro u v huv
    simpa only [ticket_riskGap] using midpoint_separates hq huv

end
end FEP.PosteriorThresholds
