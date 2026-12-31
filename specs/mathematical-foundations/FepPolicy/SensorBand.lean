import FepPolicy.Observation
import FepPolicy.Comparison
import FepPolicy.TwoAction

/-!
# Three tests for a continuum of Bernoulli risks

The first action has constant loss c. The second incurs KL(p || q),
where p belongs to a supplied nonempty closed interval in [0,1].
The sensor is selected before a lottery is drawn. No measurability,
prior or finite discretization is needed.
-/

namespace FEP.SensorBand
open BinaryMixture BinaryComparison TwoAction

structure Band where
  l : ℝ
  h : ℝ
  q : ℝ
  lower : 0 ≤ l
  ordered : l ≤ h
  upper : h ≤ 1
  target : q ∈ Set.Ioo (0:ℝ) 1

variable (d : Band) {c τ w p : ℝ}

noncomputable def peak := max d.l (min d.q d.h)

theorem peak_mem : peak d ∈ Set.Icc d.l d.h :=
  ⟨le_max_left _ _, max_le d.ordered (min_le_right _ _)⟩

theorem unit (hp : p ∈ Set.Icc d.l d.h) : p ∈ Set.Icc (0:ℝ) 1 :=
  ⟨d.lower.trans hp.1, hp.2.trans d.upper⟩

/-- The best risk is at the projected target. The worst is at an endpoint. -/
theorem sandwich (hp : p ∈ Set.Icc d.l d.h) :
    risk (peak d) d.q ≤ risk p d.q ∧
    risk p d.q ≤ max (risk d.l d.q) (risk d.h d.q) := by
  rcases le_total d.q p with h | h
  · have k : d.q ≤ d.h := h.trans hp.2
    exact ⟨projected_le (unit d hp) d.target (.inl
      ⟨le_max_of_le_right (le_min le_rfl k), max_le hp.1 ((min_le_left _ _).trans h)⟩),
      le_max_of_le_right (projected_le ⟨d.lower.trans d.ordered, d.upper⟩
        d.target (.inl ⟨h, hp.2⟩))⟩
  · exact ⟨projected_le (unit d hp) d.target (.inr
      ⟨le_max_of_le_right (le_min h hp.2), max_le (hp.1.trans h) (min_le_left _ _)⟩),
      le_max_of_le_left (projected_le ⟨d.lower, d.ordered.trans d.upper⟩
        d.target (.inr ⟨hp.1, h⟩))⟩

theorem strict_iff :
    (∃ p ∈ Set.Icc d.l d.h, τ < c - risk p d.q) ↔ τ < c - risk (peak d) d.q := by
  constructor
  · rintro ⟨p,hp,h⟩
    exact h.trans_le (sub_le_sub_left (sandwich d hp).1 _)
  · exact fun h => ⟨_,peak_mem d,h⟩

theorem matched_iff (hq : d.q ∈ Set.Icc d.l d.h) :
    (∃ p ∈ Set.Icc d.l d.h, τ < c - risk p d.q) ↔ τ < c := by
  rw [strict_iff, peak, min_eq_left hq.2, max_eq_right hq.1,
    (Observation.zero_iff (unit d hq) d.target).mpr rfl, sub_zero]

/-- Each side may have a negative raw maximum. Padding by the zero
contrast preserves every nonnegative tolerance and handles dominance. -/
noncomputable def padded (c p : ℝ) := if p ∈ Set.Icc d.l d.h then c - risk p d.q else 0
noncomputable def a (c : ℝ) := max 0 (c - risk (peak d) d.q)
noncomputable def b (c : ℝ) := max 0 (max (risk d.l d.q) (risk d.h d.q) - c)

theorem extremes (c : ℝ) : Extremes (padded d c) (a d c) (b d c) := by
  have zero : padded d c (-1) = 0 :=
    ite_eq_right (fun h => (show (0:ℝ) ≤ -1 from d.lower.trans h.1) |> (by norm_num : ¬ (0:ℝ) ≤ -1))
  constructor
  · intro x
    unfold padded a
    split
    · rename_i hx
      exact le_max_of_le_right (sub_le_sub_left (sandwich d hx).1 _)
    · exact le_max_left _ _
  · intro x
    unfold padded b
    split
    · rename_i hx
      rw [neg_sub]
      exact le_max_of_le_right (sub_le_sub_right (sandwich d hx).2 _)
    · rw [neg_zero]
      exact le_max_left _ _
  · unfold a
    rcases le_total 0 (c - risk (peak d) d.q) with h|h
    · exact ⟨peak d, by rw [padded,ite_eq_left (peak_mem d),max_eq_right h]⟩
    · exact ⟨-1,by rw [zero,max_eq_left h]⟩
  · unfold b
    rcases le_total 0 (max (risk d.l d.q) (risk d.h d.q) - c) with h|h
    · rw [max_eq_right h]
      rcases le_total (risk d.l d.q) (risk d.h d.q) with k|k
      · exact ⟨d.h,by rw [padded,ite_eq_left (show d.h ∈ Set.Icc d.l d.h from ⟨d.ordered,le_rfl⟩),
          max_eq_right k,neg_sub]⟩
      · exact ⟨d.l,by rw [padded,ite_eq_left (show d.l ∈ Set.Icc d.l d.h from ⟨le_rfl,d.ordered⟩),
          max_eq_left k,neg_sub]⟩
    · exact ⟨-1,by rw [zero,max_eq_left h,neg_zero]⟩

theorem safe_iff (ht : 0 ≤ τ) :
    Safe (padded d c) w τ ↔ ∀ p ∈ Set.Icc d.l d.h,
      (1-w)*c + w*risk p d.q ≤ min c (risk p d.q) + τ := by
  constructor
  · intro h p hp
    have k := h p
    rwa [regret_iff, ← show padded d c p = c - risk p d.q from ite_eq_left hp]
  · intro h p
    by_cases hp : p ∈ Set.Icc d.l d.h
    · rw [padded,ite_eq_left hp]
      exact (regret_iff _ _ _ _).mp (h p hp)
    · simp only [padded,ite_eq_right hp,neg_zero,mul_zero,and_self,ht]

/-- Exact continuous certificate. Only the projected target and the two
endpoints occur on the right, also for a singleton interval. -/
theorem three_tests (hw : w ∈ Set.Icc (0:ℝ) 1) :
    (∀ p ∈ Set.Icc d.l d.h, (1-w)*c + w*risk p d.q ≤ min c (risk p d.q) + τ) ↔
    (1-w)*(c-risk (peak d) d.q) ≤ τ ∧ w*(risk d.l d.q-c) ≤ τ ∧ w*(risk d.h d.q-c) ≤ τ := by
  constructor
  · intro h
    have k (x : ℝ) (hx : x ∈ Set.Icc d.l d.h) := (regret_iff _ _ _ _).mp (h x hx)
    refine ⟨(k _ (peak_mem d)).1,?_,?_⟩
    · simpa only [neg_sub] using (k d.l ⟨le_rfl,d.ordered⟩).2
    · simpa only [neg_sub] using (k d.h ⟨d.ordered,le_rfl⟩).2
  · rintro ⟨ha,hl,hh⟩ x hx
    rw [regret_iff,neg_sub]
    have h := sandwich d hx
    refine ⟨(mul_le_mul_of_nonneg_left (sub_le_sub_left h.1 c) (sub_nonneg.mpr hw.2)).trans ha, ?_⟩
    rcases le_max_iff.mp h.2 with he | he
    · exact (mul_le_mul_of_nonneg_left (sub_le_sub_right he c) hw.1).trans hl
    · exact (mul_le_mul_of_nonneg_left (sub_le_sub_right he c) hw.1).trans hh

/-- Exact finite program on an even grid. The three bits certify the
fallback at the peak and the label at each endpoint. -/
def bits (l h q k u v : ℕ) : Bool × Bool × Bool :=
  (within k (max l (min q h)) (2*k) q (2*k) u v,
   within l k (2*k) q (2*k) u v, within h k (2*k) q (2*k) u v)

theorem bits_spec (l h q k u v : ℕ) (lh : l ≤ h) (hh : h ≤ 2*k) (hk : 0 < k)
    (hq : 0 < q) (hq' : q < 2*k) (hu : 0 < u) (hv : 0 < v)
    (el : d.l = (l:ℝ)/((2*k : ℕ):ℝ)) (eh : d.h = (h:ℝ)/((2*k : ℕ):ℝ))
    (eq : d.q = (q:ℝ)/((2*k : ℕ):ℝ)) :
    let s := bits l h q k u v
    let r := risk (1/2) d.q
    let e := Real.log ((u:ℝ)/v)
    (s.1 = true ↔ ∀ p ∈ Set.Icc d.l d.h, r ≤ risk p d.q + e) ∧
    ((s.2.1 && s.2.2) = true ↔ ∀ p ∈ Set.Icc d.l d.h, risk p d.q ≤ r + e) := by
  have half : (k:ℝ)/((2*k : ℕ):ℝ) = 1/2 := by push_cast; field_simp
  have em : peak d = ((max l (min q h) : ℕ):ℝ)/((2*k : ℕ):ℝ) := by
    have pos : (0:ℝ) < ((2*k : ℕ):ℝ) := by positivity
    rw [peak, el, eh, eq, Nat.cast_max, Nat.cast_min, min_div_div_right pos.le,
        max_div_div_right pos.le]
  dsimp only [bits]
  rw [Bool.and_eq_true, within_iff _ _ _ _ _ _ _ (by omega) (by omega) (by omega) hq hq' hu hv,
    within_iff l k _ _ _ _ _ (by omega) (by omega) (by omega) hq hq' hu hv,
    within_iff h k _ _ _ _ _ (by omega) (by omega) (by omega) hq hq' hu hv,
    ← em, ← el, ← eh, ← eq, half]
  constructor
  · constructor
    · exact fun H x hx => H.trans (add_le_add_left (sandwich d hx).1 _)
    · exact fun H => H _ (peak_mem d)
  · constructor
    · exact fun H x hx => (sandwich d hx).2.trans (max_le H.1 H.2)
    · exact fun H => ⟨H _ ⟨le_rfl,d.ordered⟩,H _ ⟨d.ordered,le_rfl⟩⟩


/-- An equal lottery is safe at log(u/v) exactly when both pure actions
are safe at twice that tolerance. Thus the same integer program suffices. -/
theorem half_spec (l h q k u v : ℕ) (lh : l ≤ h) (hh : h ≤ 2*k) (hk : 0 < k)
    (hq : 0 < q) (hq' : q < 2*k) (hu : 0 < u) (hv : 0 < v)
    (el : d.l = (l:ℝ)/((2*k : ℕ):ℝ)) (eh : d.h = (h:ℝ)/((2*k : ℕ):ℝ))
    (eq : d.q = (q:ℝ)/((2*k : ℕ):ℝ)) :
    let s := bits l h q k (u^2) (v^2)
    let r := risk (1/2) d.q
    (s.1 && s.2.1 && s.2.2) = true ↔ ∀ p ∈ Set.Icc d.l d.h,
      (r + risk p d.q)/2 ≤ min r (risk p d.q) + Real.log ((u:ℝ)/v) := by
  have e := bits_spec d l h q k (u^2) (v^2) lh hh hk hq hq' (by positivity) (by positivity) el eh eq
  have dbl : Real.log (((u^2 : ℕ):ℝ)/((v^2 : ℕ):ℝ)) = 2 * Real.log ((u:ℝ)/v) := by
    rw [Nat.cast_pow, Nat.cast_pow, ← div_pow, Real.log_pow]
    norm_num
  dsimp only at e ⊢
  rw [Bool.and_assoc, Bool.and_eq_true, e.1, e.2, dbl]
  constructor
  · rintro ⟨f,g⟩ p hp
    rw [← min_add_add_right,le_min_iff]
    constructor <;> linarith [f p hp,g p hp]
  · intro r
    constructor <;> intro p hp <;> have t := r p hp <;>
      rw [← min_add_add_right,le_min_iff] at t <;> linarith [t.1,t.2]

end FEP.SensorBand
