import Continuity
import FepSketches.finite_information

/-!
# When a hidden random transition has lower one-step cost

The choice is independent of the state. One observation kernel and one logit
vector apply to both branches and the mixture. Costs omit the common log
partition. No term for the policy prior or for past observations is included.
-/

open FEP FEP.FiniteInformation Robustness

namespace HiddenTransition
noncomputable section

structure Weight where
  val : ℝ
  pos : 0 < val
  lt : val < 1

variable {I S : Type*} [Fintype I] [Fintype S] (w : Weight)

/-- The first law is selected with probability w.val. -/
def mix (p q : FiniteLaw I) : FiniteLaw I where
  mass i := w.val * p i + (1 - w.val) * q i
  nonneg i := add_nonneg (mul_nonneg w.pos.le (p.nonneg i))
    (mul_nonneg (sub_nonneg.mpr w.lt.le) (q.nonneg i))
  sum_one := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, p.sum_one, q.sum_one]
    ring

theorem support (p q : FiniteLaw I) (i : I) :
    mix w p q i = 0 ↔ p i = 0 ∧ q i = 0 := by
  change w.val * p i + (1 - w.val) * q i = 0 ↔ _
  rw [add_eq_zero_iff_of_nonneg (mul_nonneg w.pos.le (p.nonneg i))
    (mul_nonneg (sub_nonneg.mpr w.lt.le) (q.nonneg i))]
  simp only [mul_eq_zero, w.pos.ne', (sub_pos.mpr w.lt).ne', false_or]

/-- A zero reference atom is admissible exactly when no mass is put there. -/
theorem supportedKL (p m : FiniteLaw I) (h : ∀ i, m i = 0 → p i = 0) :
    finiteKL p m = negEntropy p - ∑ i, p i * Real.log (m i) := by
  have term (i : I) : m i * InformationTheory.klFun (p i / m i) =
      p i * Real.log (p i) - p i * Real.log (m i) + (m i - p i) := by
    rcases (m.nonneg i).eq_or_lt with hm | hm
    · rw [h i hm.symm, ← hm]
      simp
    rw [weighted_klFun_eq_log_score hm, Real.negMulLog_eq_neg]
    ring
  simp only [finiteKL, term, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    p.sum_one, m.sum_one, sub_self, add_zero, negEntropy]

def information (p q : FiniteLaw I) : ℝ :=
  w.val * finiteKL p (mix w p q) + (1 - w.val) * finiteKL q (mix w p q)

theorem nonnegative (p q : FiniteLaw I) : 0 ≤ information w p q :=
  add_nonneg (mul_nonneg w.pos.le (finiteKL_nonneg _ _))
    (mul_nonneg (sub_nonneg.mpr w.lt.le) (finiteKL_nonneg _ _))

theorem zero (p q : FiniteLaw I) : information w p q = 0 ↔ p = q := by
  unfold information
  rw [add_eq_zero_iff_of_nonneg (mul_nonneg w.pos.le (finiteKL_nonneg _ _))
    (mul_nonneg (sub_nonneg.mpr w.lt.le) (finiteKL_nonneg _ _))]
  simp only [mul_eq_zero, w.pos.ne', (sub_pos.mpr w.lt).ne', false_or, finiteKL_eq_zero_iff]
  constructor
  · rintro ⟨h, k⟩
    exact h.trans k.symm
  · rintro rfl
    have h : p = mix w p p := by
      apply FiniteLaw.ext_mass
      funext i
      change p i = w.val * p i + (1 - w.val) * p i
      ring
    exact ⟨h, h⟩

theorem linear (p q : FiniteLaw I) (f : I → ℝ) :
    ∑ i, f i * mix w p q i =
      w.val * (∑ i, f i * p i) + (1 - w.val) * (∑ i, f i * q i) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change f i * (w.val * p i + (1 - w.val) * q i) = _
  ring

theorem jensen (p q : FiniteLaw I) : information w p q =
    w.val * negEntropy p + (1 - w.val) * negEntropy q - negEntropy (mix w p q) := by
  rw [information, supportedKL p _ (fun i h => ((support w p q i).mp h).1),
    supportedKL q _ (fun i h => ((support w p q i).mp h).2)]
  have h := linear w p q (fun i => Real.log (mix w p q i))
  simp only [mul_comm (Real.log _)] at h
  unfold negEntropy
  rw [h]
  ring

theorem predictive (x z : FiniteLaw S) (A : FiniteKernel S I) :
    A.predictive (mix w x z) = mix w (A.predictive x) (A.predictive z) := by
  apply FiniteLaw.ext_mass
  funext i
  change ∑ s, mix w x z s * A s i = w.val * (∑ s, x s * A s i) +
      (1 - w.val) * (∑ s, z s * A s i)
  simpa only [mul_comm (A _ _)] using linear w x z (fun s => A s i)

variable (A : FiniteKernel S I) (x z : FiniteLaw S)

/-- One-step expected free energy, minimized. -/
def score (d : I → ℝ) : ℝ :=
  cost (A.predictive x) x (fun s => entropy (A.row s)) d

def gain := information w (A.predictive x) (A.predictive z)

def gap (d : I → ℝ) := score A x d - score A z d

/-- Observe before learning which transition was used. Shared linear terms cancel. -/
theorem balance (d : I → ℝ) :
    w.val * score A x d + (1 - w.val) * score A z d - score A (mix w x z) d =
      gain w A x z := by
  unfold score gain
  rw [predictive, jensen]
  simp only [cost, linear]
  ring

def lower := -gain w A x z / (1 - w.val)
def upper := gain w A x z / w.val

def wins (d : I → ℝ) : Prop :=
  score A (mix w x z) d < score A x d ∧ score A (mix w x z) d < score A z d

theorem strict (d : I → ℝ) :
    wins w A x z d ↔ lower w A x z < gap A x z d ∧ gap A x z d < upper w A x z := by
  unfold wins lower upper gap
  rw [div_lt_iff₀ (sub_pos.mpr w.lt), lt_div_iff₀ w.pos]
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith only [h, k, balance w A x z d]

theorem weak (d : I → ℝ) :
    (score A (mix w x z) d ≤ score A x d ∧ score A (mix w x z) d ≤ score A z d) ↔
      lower w A x z ≤ gap A x z d ∧ gap A x z d ≤ upper w A x z := by
  unfold lower upper gap
  rw [div_le_iff₀ (sub_pos.mpr w.lt), le_div_iff₀ w.pos]
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith only [h, k, balance w A x z d]

theorem ties (d : I → ℝ) :
    (score A (mix w x z) d = score A x d ↔ gap A x z d = lower w A x z) ∧
    (score A (mix w x z) d = score A z d ↔ gap A x z d = upper w A x z) := by
  unfold lower upper gap
  rw [eq_div_iff (sub_pos.mpr w.lt).ne', eq_div_iff w.pos.ne']
  constructor <;> constructor <;> intro h <;> linarith only [balance w A x z d, h]

theorem simultaneous (d : I → ℝ) :
    (score A (mix w x z) d = score A x d ∧ score A (mix w x z) d = score A z d) ↔
      gain w A x z = 0 ∧ gap A x z d = 0 := by
  unfold gap
  constructor
  · rintro ⟨h, k⟩
    refine ⟨?_, sub_eq_zero.mpr (h.symm.trans k)⟩
    have H := balance w A x z d
    rw [← h, ← k] at H
    linarith
  · rintro ⟨h, k⟩
    have H := balance w A x z d
    rw [sub_eq_zero.mp k] at H
    constructor <;> linarith

def radius (L : ℝ) := L * tv (A.predictive x) (A.predictive z)
def allowed (L : ℝ) (d : I → ℝ) := ∀ i, 0 ≤ d i ∧ d i ≤ L

variable (d₀ : I → ℝ) (L : ℝ)

/-- Both comparisons use the very same perturbation of the logits. -/
theorem attainable (hL : 0 ≤ L) (g : ℝ) :
    (∃ d, allowed L d ∧ gap A x z (d₀ + d) = g) ↔
      gap A x z d₀ - radius A x z L ≤ g ∧ g ≤ gap A x z d₀ + radius A x z L := by
  unfold allowed gap score radius
  rw [costRange _ _ _ _ _ _ _ _ _ hL
    ((A.predictive x).sum_one.trans (A.predictive z).sum_one.symm), abs_le]
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

theorem intersection (a b l u : ℝ) (hab : a ≤ b) :
    (∃ g : ℝ, (a ≤ g ∧ g ≤ b) ∧ l < g ∧ g < u) ↔ l < u ∧ l < b ∧ a < u := by
  constructor
  · rintro ⟨g, ⟨ha, hb⟩, hl, hu⟩
    exact ⟨hl.trans hu, hl.trans_le hb, ha.trans_lt hu⟩
  · rintro ⟨h, hl, hu⟩
    by_cases ha : l < a
    · exact ⟨a, ⟨le_rfl, hab⟩, ha, hu⟩
    by_cases hb : b < u
    · exact ⟨b, ⟨hab, le_rfl⟩, hl, hb⟩
    exact ⟨(l + u)/2, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- A zero radius gives a singleton, including when the two forecasts agree. -/
theorem ordered (hL : 0 ≤ L) :
    gap A x z d₀ - radius A x z L ≤ gap A x z d₀ + radius A x z L := by
  have hr : 0 ≤ radius A x z L := by
    unfold radius tv
    exact mul_nonneg hL (div_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (by norm_num))
  linarith

/-- Existence is an intersection with an open interval. Touching an endpoint
does not suffice. The first conjunct excludes an empty winning window. -/
theorem possible (hL : 0 ≤ L) :
    (∃ d, allowed L d ∧ wins w A x z (d₀ + d)) ↔
    lower w A x z < upper w A x z ∧
    lower w A x z < gap A x z d₀ + radius A x z L ∧
    gap A x z d₀ - radius A x z L < upper w A x z := by
  rw [← intersection _ _ _ _ (ordered A x z d₀ L hL)]
  constructor
  · rintro ⟨d, hd, hw⟩
    exact ⟨_, (attainable A x z d₀ L hL _).mp ⟨d, hd, rfl⟩, (strict w A x z _).mp hw⟩
  · rintro ⟨g, hg, h⟩
    obtain ⟨d, hd, rfl⟩ := (attainable A x z d₀ L hL g).mpr hg
    exact ⟨d, hd, (strict w A x z _).mpr h⟩

/-- Uniform victory requires both endpoints to be strictly inside. -/
theorem uniform (hL : 0 ≤ L) :
    (∀ d, allowed L d → wins w A x z (d₀ + d)) ↔
    lower w A x z < gap A x z d₀ - radius A x z L ∧
    gap A x z d₀ + radius A x z L < upper w A x z := by
  constructor
  · intro h
    have inside (g : ℝ) (lo : gap A x z d₀ - radius A x z L ≤ g)
        (hi : g ≤ gap A x z d₀ + radius A x z L) :
        lower w A x z < g ∧ g < upper w A x z := by
      obtain ⟨d, hd, rfl⟩ := (attainable A x z d₀ L hL g).mpr ⟨lo, hi⟩
      exact (strict w A x z _).mp (h d hd)
    have hle := ordered A x z d₀ L hL
    exact ⟨(inside _ le_rfl hle).1, (inside _ hle le_rfl).2⟩
  · rintro ⟨lo, hi⟩ d hd
    obtain ⟨a, b⟩ := (attainable A x z d₀ L hL _).mp ⟨d, hd, rfl⟩
    exact (strict w A x z _).mpr ⟨lo.trans_le a, b.trans_lt hi⟩

end
end HiddenTransition
