import ExpectedGap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Uniform control over an infinite observation sequence

One uniform draw drives the whole tree. Each node partitions its half-open
interval according to the conditional probabilities at that node. No
independence of future readings is assumed.
-/

namespace FilterActions.Anytime

open MeasureTheory Filter Topology Set FEP FEP.TemporalInference
open FilterActions.PersistentSignal

/-- A nonnegative observable with a conditional geometric drift bound. -/
structure Process (X : Type*) where
  law : X → FiniteLaw Bool
  next : X → Bool → X
  cost : X → ℝ
  rate : ℝ
  pos : 0 < rate
  nonneg : ∀ x, 0 ≤ cost x
  drift : ∀ x, (∑ y, law x y * cost (next x y)) ≤ rate * cost x

variable {X : Type*} (P : Process X)

noncomputable def split (x : X) (l w : ℝ) : ℝ := l + w * P.law x false

/-- The history coded by u starts in the interval [l,l+w). The next
interval has exactly the mass of the selected child. -/
noncomputable def state (x : X) (l w u : ℝ) : ℕ → X
  | 0 => x
  | n+1 =>
    if u < split P x l w then
      state (P.next x false) l (w * P.law x false) u n
    else
      state (P.next x true) (split P x l w) (w * P.law x true) u n

theorem right_edge (x : X) (l w : ℝ) :
    split P x l w + w * P.law x true = l + w := by
  have h := (P.law x).sum_one
  rw [Fintype.sum_bool] at h
  unfold split
  linarith only [congrArg (fun z : ℝ ↦ w * z) h]

theorem children (x : X) (l w : ℝ) (hw : 0 ≤ w) :
    Ico l (split P x l w) ∪ Ico (split P x l w) (split P x l w + w * P.law x true) =
      Ico l (l+w) := by
  rw [right_edge]
  exact Ico_union_Ico_eq_Ico (le_add_of_nonneg_right
    (mul_nonneg hw ((P.law x).nonneg false))) (add_le_add_right
    (mul_le_of_le_one_right hw ((P.law x).mass_le_one false)) _)

def crossing (x : X) (l w K : ℝ) (n : ℕ) : Set ℝ :=
  {u | u ∈ Ico l (l+w) ∧ ∃ k ≤ n, K * P.rate^k ≤ P.cost (state P x l w u k)}

/-- Below the boundary at the current node, a crossing must happen in
one of the two child intervals. The threshold scales with the clock. -/
theorem crossing_split (x : X) (l w K : ℝ) (n : ℕ) (hK : P.cost x < K) :
    crossing P x l w K (n+1) ⊆
      crossing P (P.next x false) l (w * P.law x false) (K * P.rate) n ∪
      crossing P (P.next x true) (split P x l w) (w * P.law x true) (K * P.rate) n := by
  rintro u ⟨hu, k, hk, h⟩
  cases k with
  | zero =>
    simp only [state, pow_zero, mul_one] at h
    exact (hK.not_ge h).elim
  | succ k =>
    rw [state, pow_succ', ← mul_assoc] at h
    by_cases hleft : u < split P x l w
    · rw [ite_eq_left hleft] at h
      exact Or.inl ⟨⟨hu.1, hleft⟩, k, Nat.le_of_succ_le_succ hk, h⟩
    · rw [ite_eq_right hleft] at h
      refine Or.inr ⟨⟨le_of_not_gt hleft, ?_⟩, k, Nat.le_of_succ_le_succ hk, h⟩
      rw [right_edge]
      exact hu.2

/-- A first crossing is charged only once. There is no sum over times. -/
theorem finite_max (x : X) (l w K : ℝ) (n : ℕ) (hw : 0 ≤ w) (hK : 0 < K) :
    volume (crossing P x l w K n) ≤ ENNReal.ofReal (w * P.cost x / K) := by
  induction n generalizing x l w K with
  | zero =>
    by_cases h : K ≤ P.cost x
    · apply (measure_mono (show crossing P x l w K 0 ⊆ Ico l (l+w) from fun _ hu ↦ hu.1)).trans
      rw [Real.volume_Ico, add_sub_cancel_left]
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hK).mpr (mul_le_mul_of_nonneg_left h hw))
    · have hempty : crossing P x l w K 0 = ∅ := by
        ext u
        simp [crossing, state, h]
      simp [hempty]
  | succ n ih =>
    by_cases h : K ≤ P.cost x
    · apply (measure_mono (show crossing P x l w K (n+1) ⊆ Ico l (l+w) from fun _ hu ↦ hu.1)).trans
      rw [Real.volume_Ico, add_sub_cancel_left]
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hK).mpr (mul_le_mul_of_nonneg_left h hw))
    have hchild (b : Bool) := mul_nonneg hw ((P.law x).nonneg b)
    have hk := mul_pos hK P.pos
    apply (measure_mono (crossing_split P x l w K n (lt_of_not_ge h))).trans
    apply (measure_union_le _ _).trans
    apply (add_le_add (ih _ _ _ _ (hchild false) hk) (ih _ _ _ _ (hchild true) hk)).trans
    rw [← ENNReal.ofReal_add (div_nonneg (mul_nonneg (hchild false) (P.nonneg _)) hk.le)
      (div_nonneg (mul_nonneg (hchild true) (P.nonneg _)) hk.le)]
    apply ENNReal.ofReal_le_ofReal
    have hd := P.drift x
    rw [Fintype.sum_bool] at hd
    rw [← add_div, div_le_div_iff₀ hk hK]
    linarith only [mul_le_mul_of_nonneg_left hd (mul_nonneg hw hK.le)]

/-- Unit-interval probability of ever crossing the geometric boundary. -/
theorem maximal (x : X) (K : ℝ) (hK : 0 < K) :
    volume {u | u ∈ Ico (0 : ℝ) 1 ∧ ∃ k, K * P.rate^k ≤ P.cost (state P x 0 1 u k)} ≤
      ENNReal.ofReal (P.cost x / K) := by
  have mono : Monotone (crossing P x 0 1 K) := by
    intro n m h u hu
    obtain ⟨hin, k, hk, hcost⟩ := hu
    exact ⟨hin, k, hk.trans h, hcost⟩
  apply (measure_mono (t := ⋃ n, crossing P x 0 1 K n) ?_).trans
  · rw [mono.measure_iUnion]
    exact iSup_le fun n ↦ by simpa using finite_max P x 0 1 K n zero_le_one hK
  · rintro u ⟨hu, k, hk⟩
    exact mem_iUnion.mpr ⟨k, by simpa using hu, k, le_rfl, hk⟩

/-- A late excursion above a constant tolerance crosses the geometric
boundary with intercept ε / rate^N. -/
theorem late (x : X) (N : ℕ) (hdecay : P.rate ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    volume {u | u ∈ Ico (0 : ℝ) 1 ∧ ∃ n ≥ N, ε ≤ P.cost (state P x 0 1 u n)} ≤
      ENNReal.ofReal (P.rate^N * P.cost x / ε) := by
  have hr := pow_pos P.pos N
  have h := maximal P x (ε / P.rate^N) (div_pos hε hr)
  rw [div_div_eq_mul_div, mul_comm (P.cost x)] at h
  refine (measure_mono ?_).trans h
  rintro u ⟨hu, n, hn, hc⟩
  refine ⟨hu, n, le_trans ?_ hc⟩
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hr).mpr (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one P.pos.le hdecay hn) hε.le)

/-- A single finite random constant works for every time on almost every path. -/
theorem geometric_ae (x : X) :
    ∀ᵐ u ∂volume.restrict (Ico (0 : ℝ) 1), ∃ K : ℝ, 0 < K ∧
      ∀ n, P.cost (state P x 0 1 u n) < K * P.rate^n := by
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ico]
  have hlim := ENNReal.tendsto_ofReal
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (P.cost x))
  rw [ENNReal.ofReal_zero] at hlim
  refine le_antisymm (ge_of_tendsto hlim ?_) bot_le
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  apply le_trans _ (maximal P x k hk')
  apply measure_mono
  rintro u ⟨hbad, hu⟩
  refine ⟨hu, ?_⟩
  by_contra! h
  exact hbad ⟨k, hk', h⟩

/-- Finite total cost and convergence to zero, with no independence
or uniform bound on the realized one-step multiplier. -/
theorem summable_ae (x : X) (hdecay : P.rate < 1) :
    ∀ᵐ u ∂volume.restrict (Ico (0 : ℝ) 1),
      Summable (fun n ↦ P.cost (state P x 0 1 u n)) ∧
      Tendsto (fun n ↦ P.cost (state P x 0 1 u n)) atTop (𝓝 0) := by
  filter_upwards [geometric_ae P x] with u hu
  obtain ⟨K, _, h⟩ := hu
  have hs := ((summable_geometric_of_lt_one P.pos.le hdecay).mul_left K).of_nonneg_of_le
    (fun n ↦ P.nonneg (state P x 0 1 u n)) (fun n ↦ (h n).le)
  exact ⟨hs, hs.tendsto_atTop_zero⟩

/-- The probabilities here are the posterior predictive law itself.
The observable is the true excess risk of a wrong decision. -/
noncomputable def resetProcess (m : Model) (he : 0 < m.e) : Process (FiniteLaw (Fin 3)) where
  law p := (sensor m).predictive ((reset m).predictive p)
  next := observe m he
  cost := excess
  rate := m.d
  pos := m.retention
  nonneg _ := abs_nonneg _
  drift p := by
    change (∑ y, forwardEvidence p (reset m) (sensor m) y * excess (observe m he p y)) ≤ _
    simp_rw [weighted_step]
    rw [Fintype.sum_bool]
    linarith

theorem reset_summable_ae (m : Model) (he : 0 < m.e) (p : FiniteLaw (Fin 3)) :
    ∀ᵐ u ∂volume.restrict (Ico (0 : ℝ) 1),
      Summable (fun n ↦ excess (state (resetProcess m he) p 0 1 u n)) :=
  (summable_ae (resetProcess m he) p m.mixing).mono fun _ h ↦ h.1

end FilterActions.Anytime
