import HiddenTransition

/-!
# One preference increment against two fixed transitions

The selected transition can have any predictive law. The optimization
uses one common vector throughout. The weight in the dual problem belongs
to the comparison and does not describe how the selector acts.
-/

open FEP Robustness
open HiddenTransition (allowed score)

namespace SelectorMargin
noncomputable section

/-- The two baseline cost differences may be arbitrary real numbers. -/
structure Trial (I : Type*) [Fintype I] where
  p : FiniteLaw I
  q : FiniteLaw I
  r : FiniteLaw I
  b₀ : ℝ
  b₁ : ℝ

variable {I : Type*} [Fintype I] (T : Trial I)

def first (d : I → ℝ) := T.b₀ + delta T.p T.r d
def second (d : I → ℝ) := T.b₁ + delta T.q T.r d
def common (d : I → ℝ) := min (first T d) (second T d)

def blend (t : ℝ) (i : I) := t * T.p i + (1 - t) * T.q i
def coeff (t : ℝ) (i : I) := T.r i - blend T t i
def weighted (t : ℝ) (d : I → ℝ) := t * first T d + (1 - t) * second T d
def dual (L t : ℝ) := t * T.b₀ + (1 - t) * T.b₁ + L * tv (blend T t) T.r
def unit (t : ℝ) := 0 ≤ t ∧ t ≤ 1

def crossing (i : I) := (T.r i - T.q i) / (T.p i - T.q i)

/-- Parallel coefficients need no crossing. Coincident knots count once. -/
def knots : Finset ℝ := by
  classical
  exact insert 0 (insert 1 ((Finset.univ.filter fun i =>
    T.p i ≠ T.q i ∧ unit (crossing T i)).image (crossing T)))

theorem zeroKnot : 0 ∈ knots T := by classical simp [knots]
theorem oneKnot : 1 ∈ knots T := by classical simp [knots]

theorem inUnit {t : ℝ} (ht : t ∈ knots T) : unit t := by
  classical
  simp only [knots, Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at ht
  rcases ht with rfl | rfl | ⟨i, ⟨_, _, hi⟩, rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact hi

theorem neutral (t : ℝ) : ∑ i, blend T t i = ∑ i, T.r i := by
  rw [show ∑ i, blend T t i = t * (∑ i, T.p i) + (1 - t) * (∑ i, T.q i) by
    simp only [blend, Finset.sum_add_distrib, Finset.mul_sum]]
  rw [T.p.sum_one, T.q.sum_one, T.r.sum_one]
  ring

theorem decompose (t : ℝ) (d : I → ℝ) :
    weighted T t d = t * T.b₀ + (1 - t) * T.b₁ + delta (blend T t) T.r d := by
  have h : delta (blend T t) T.r d = t * delta T.p T.r d + (1 - t) * delta T.q T.r d := by
    unfold delta
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold blend
    ring
  rw [weighted, first, second, h]
  ring

theorem weakDuality {L t : ℝ} {d : I → ℝ} (ht : unit t) (hd : allowed L d) :
    common T d ≤ dual T L t := by
  calc
    _ = t * common T d + (1 - t) * common T d := by ring
    _ ≤ weighted T t d := add_le_add
      (mul_le_mul_of_nonneg_left (min_le_left _ _) ht.1)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr ht.2))
    _ ≤ _ := by
      rw [decompose, dual]
      have h := oscillation _ _ d 0 L (neutral T t) hd
      rw [sub_zero] at h
      exact add_le_add_right ((le_abs_self _).trans h) _

/-- Saturating each signed coordinate gives the upper bound, including
at zero coefficients where any value is allowed. -/
theorem saturate {L t : ℝ} {d : I → ℝ}
    (h : ∀ i, (0 < coeff T t i → d i = L) ∧ (coeff T t i < 0 → d i = 0)) :
    weighted T t d = dual T L t := by
  have point (i : I) : d i * (T.r i - blend T t i) =
      L / 2 * (T.r i - blend T t i) + L / 2 * |T.r i - blend T t i| := by
    rcases lt_trichotomy (T.r i - blend T t i) 0 with hn | hz | hp
    · rw [(h i).2 hn, abs_of_neg hn]
      ring
    · simp [hz]
    · rw [(h i).1 hp, abs_of_pos hp]
      ring
  rw [decompose, dual]
  simp only [delta, point, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, neutral, tv]
  ring

/-- If a coordinate strictly changes sign, its crossing is a third knot. -/
theorem between {u v : ℝ} (hu : u ∈ knots T) (hv : v ∈ knots T) (huv : u < v)
    (i : I) (h : (0 < coeff T u i ∧ coeff T v i < 0) ∨
      (coeff T u i < 0 ∧ 0 < coeff T v i)) :
    ∃ t ∈ knots T, u < t ∧ t < v := by
  classical
  simp only [coeff, blend] at h
  have step : T.p i ≠ T.q i ∧ u < crossing T i ∧ crossing T i < v := by
    unfold crossing
    rcases h with ⟨a, b⟩ | ⟨a, b⟩
    · have hp : 0 < T.p i - T.q i := by
        by_contra! hle
        linarith only [a, b, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr huv.le) hle]
      exact ⟨(sub_pos.mp hp).ne', (lt_div_iff₀ hp).mpr (by linarith only [a]),
        (div_lt_iff₀ hp).mpr (by linarith only [b])⟩
    · have hn : T.p i - T.q i < 0 := by
        by_contra! hle
        linarith only [a, b, mul_nonneg (sub_nonneg.mpr huv.le) hle]
      exact ⟨(sub_neg.mp hn).ne, (lt_div_iff_of_neg hn).mpr (by linarith only [a]),
        (div_lt_iff_of_neg hn).mpr (by linarith only [b])⟩
  obtain ⟨hne, h₀, h₁⟩ := step
  refine ⟨crossing T i, ?_, h₀, h₁⟩
  have hi : unit (crossing T i) := ⟨(inUnit T hu).1.trans h₀.le, h₁.le.trans (inUnit T hv).2⟩
  simp only [knots, Finset.mem_insert, Finset.mem_image, Finset.mem_filter]
  exact Or.inr (Or.inr ⟨i, ⟨Finset.mem_univ _, hne, hi⟩, rfl⟩)

/-- The endpoints of a segment between consecutive knots share a maximizing
box corner. A zero at either endpoint lets the other endpoint decide. -/
theorem corner {L u v : ℝ} (hL : 0 ≤ L) (hu : u ∈ knots T) (hv : v ∈ knots T) (huv : u < v)
    (adj : ¬∃ t ∈ knots T, u < t ∧ t < v) :
    ∃ d : I → ℝ, allowed L d ∧ weighted T u d = dual T L u ∧ weighted T v d = dual T L v := by
  let d := fun i => if 0 < coeff T u i ∨ 0 < coeff T v i then L else 0
  refine ⟨d, ?_, saturate T ?_, saturate T ?_⟩
  · intro i
    dsimp [d]
    split <;> exact ⟨by linarith, by linarith⟩
  · intro i
    exact ⟨fun h => ite_eq_left (Or.inl h), fun h => ite_eq_right (by
      rintro (a | b)
      · exact h.not_ge a.le
      · exact adj (between T hu hv huv i (Or.inr ⟨h, b⟩)))⟩
  · intro i
    exact ⟨fun h => ite_eq_left (Or.inr h), fun h => ite_eq_right (by
      rintro (a | b)
      · exact adj (between T hu hv huv i (Or.inl ⟨a, h⟩))
      · exact h.not_ge b.le)⟩

theorem slope (d : I → ℝ) (u v : ℝ) :
    weighted T v d - weighted T u d = (v - u) * (first T d - second T d) := by
  unfold weighted
  ring

def leastKnot (L t : ℝ) := t ∈ knots T ∧ ∀ u ∈ knots T, dual T L t ≤ dual T L u

/-- The previous knot supplies the left slope, including when t is one. -/
theorem leftFace {L t : ℝ} (hL : 0 ≤ L) (ht : leastKnot T L t) (h : 0 < t) :
    ∃ d : I → ℝ, allowed L d ∧ weighted T t d = dual T L t ∧ first T d ≤ second T d := by
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image ((knots T).filter (· < t)) id
    ⟨0, Finset.mem_filter.mpr ⟨zeroKnot T, h⟩⟩
  obtain ⟨hu, hut⟩ := Finset.mem_filter.mp hu
  have adj : ¬∃ s ∈ knots T, u < s ∧ s < t := by
    rintro ⟨s, hs, hus, hst⟩
    exact hus.not_ge (hmax s (Finset.mem_filter.mpr ⟨hs, hst⟩))
  obtain ⟨d, hd, a, b⟩ := corner T hL hu ht.1 hut adj
  refine ⟨d, hd, b, ?_⟩
  have hle := ht.2 u hu
  rw [← a, ← b] at hle
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr hut)).mp
  linarith only [hle, slope T d u t]

/-- The next knot supplies the right slope, including when t is zero. -/
theorem rightFace {L t : ℝ} (hL : 0 ≤ L) (ht : leastKnot T L t) (h : t < 1) :
    ∃ d : I → ℝ, allowed L d ∧ weighted T t d = dual T L t ∧ second T d ≤ first T d := by
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image ((knots T).filter (t < ·)) id
    ⟨1, Finset.mem_filter.mpr ⟨oneKnot T, h⟩⟩
  obtain ⟨hv, htv⟩ := Finset.mem_filter.mp hv
  have adj : ¬∃ s ∈ knots T, t < s ∧ s < v := by
    rintro ⟨s, hs, hts, hsv⟩
    exact hsv.not_ge (hmin s (Finset.mem_filter.mpr ⟨hs, hts⟩))
  obtain ⟨d, hd, a, b⟩ := corner T hL ht.1 hv htv adj
  refine ⟨d, hd, a, ?_⟩
  have hle := ht.2 v hv
  rw [← a, ← b] at hle
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr htv)).mp
  linarith only [hle, slope T d t v]

def interpolate (s : ℝ) (d e : I → ℝ) (i : I) := s * d i + (1 - s) * e i

omit [Fintype I] in
theorem feasible {L s : ℝ} {d e : I → ℝ} (hs : unit s) (hd : allowed L d)
    (he : allowed L e) : allowed L (interpolate s d e) := by
  have hn := sub_nonneg.mpr hs.2
  intro i
  refine ⟨add_nonneg (mul_nonneg hs.1 (hd i).1) (mul_nonneg hn (he i).1), ?_⟩
  calc
    _ ≤ s * L + (1 - s) * L := add_le_add (mul_le_mul_of_nonneg_left (hd i).2 hs.1)
      (mul_le_mul_of_nonneg_left (he i).2 hn)
    _ = L := by ring

theorem affine (s : ℝ) (d e : I → ℝ) :
    first T (interpolate s d e) = s * first T d + (1 - s) * first T e ∧
    second T (interpolate s d e) = s * second T d + (1 - s) * second T e := by
  have h (p : I → ℝ) : delta p T.r (interpolate s d e) =
      s * delta p T.r d + (1 - s) * delta p T.r e := by
    simp only [delta, interpolate, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  unfold first second
  rw [h, h]
  constructor <;> ring

theorem balancePoint (a b : ℝ) (ha : a ≤ 0) (hb : 0 ≤ b) :
    ∃ s : ℝ, unit s ∧ s * a + (1 - s) * b = 0 := by
  rcases ha.eq_or_lt with h | h
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [h]; ring⟩
  have hp := sub_pos.mpr (h.trans_le hb)
  refine ⟨b / (b - a), ⟨div_nonneg hb hp.le, (div_le_iff₀ hp).mpr (by linarith)⟩, ?_⟩
  linarith only [div_mul_cancel₀ b hp.ne']

/-- Interior ties can require a fractional coordinate. Interpolate on the
maximizing face, which preserves its value while equating the margins. -/
theorem interior {L t : ℝ} (hL : 0 ≤ L) (ht : leastKnot T L t) (h₀ : 0 < t) (h₁ : t < 1) :
    ∃ d : I → ℝ, allowed L d ∧ first T d = dual T L t ∧ second T d = dual T L t := by
  obtain ⟨d, hd, a, hd'⟩ := leftFace T hL ht h₀
  obtain ⟨e, he, b, he'⟩ := rightFace T hL ht h₁
  obtain ⟨s, hs, h⟩ := balancePoint _ _ (sub_nonpos.mpr hd') (sub_nonneg.mpr he')
  obtain ⟨m, n⟩ := affine T s d e
  have same : first T (interpolate s d e) = second T (interpolate s d e) := by
    linarith only [h, m, n]
  have keep : weighted T t (interpolate s d e) = dual T L t := by
    calc
      _ = s * weighted T t d + (1 - s) * weighted T t e := by
        unfold weighted
        rw [m, n]
        ring
      _ = _ := by rw [a, b]; ring
  rw [weighted, same] at keep
  refine ⟨_, feasible hs hd he, ?_⟩
  rw [same]
  constructor <;> linarith only [keep]

/-- One-sided comparisons at the endpoints avoid dividing by either weight. -/
theorem realize {L t : ℝ} (hL : 0 ≤ L) (ht : leastKnot T L t) :
    ∃ d : I → ℝ, allowed L d ∧ common T d = dual T L t := by
  obtain ⟨h₀, h₁⟩ := inUnit T ht.1
  rcases h₀.eq_or_lt with h | a
  · subst t
    obtain ⟨d, hd, eq, hle⟩ := rightFace T hL ht zero_lt_one
    exact ⟨d, hd, by simpa only [common, min_eq_right hle, weighted, zero_mul,
      one_mul, sub_zero, zero_add] using eq⟩
  rcases h₁.eq_or_lt with h | b
  · subst t
    obtain ⟨d, hd, eq, hle⟩ := leftFace T hL ht zero_lt_one
    exact ⟨d, hd, by simpa only [common, min_eq_left hle, weighted, zero_mul,
      one_mul, sub_self, add_zero] using eq⟩
  obtain ⟨d, hd, m, n⟩ := interior T hL ht a b
  exact ⟨d, hd, by rw [common, m, n, min_self]⟩

/-- Every minimizing knot certifies both extrema over the full domains. -/
theorem certificate {L t : ℝ} (hL : 0 ≤ L) (ht : leastKnot T L t) :
    IsGreatest {v | ∃ d, allowed L d ∧ common T d = v} (dual T L t) ∧
    IsLeast {v | ∃ s, unit s ∧ dual T L s = v} (dual T L t) := by
  have h := inUnit T ht.1
  obtain ⟨d, hd, he⟩ := realize T hL ht
  constructor
  · refine ⟨⟨d, hd, he⟩, ?_⟩
    rintro _ ⟨e, he', rfl⟩
    exact weakDuality T h he'
  · refine ⟨⟨t, h, rfl⟩, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rw [← he]
    exact weakDuality T hs hd

/-- Sharp minimax equality, attained in the box and at a finite candidate. -/
theorem minimax {L : ℝ} (hL : 0 ≤ L) :
    ∃ t ∈ knots T,
      IsGreatest {v | ∃ d, allowed L d ∧ common T d = v} (dual T L t) ∧
      IsLeast {v | ∃ s, unit s ∧ dual T L s = v} (dual T L t) := by
  obtain ⟨t, ht, hm⟩ := Finset.exists_min_image (knots T) (dual T L) ⟨0, zeroKnot T⟩
  exact ⟨t, ht, certificate T hL ⟨ht, hm⟩⟩

theorem possible {L t : ℝ} (hL : 0 ≤ L) (ht : leastKnot T L t) :
    (∃ d, allowed L d ∧ 0 < first T d ∧ 0 < second T d) ↔ 0 < dual T L t := by
  constructor
  · rintro ⟨d, hd, h, k⟩
    exact (lt_min h k).trans_le (weakDuality T (inUnit T ht.1) hd)
  · intro h
    obtain ⟨d, hd, he⟩ := realize T hL ht
    rw [← he, common, lt_min_iff] at h
    exact ⟨d, hd, h⟩

theorem contact {L t : ℝ} (hL : 0 ≤ L) (ht : leastKnot T L t) (hz : dual T L t = 0) :
    ∃ d, allowed L d ∧ 0 ≤ first T d ∧ 0 ≤ second T d ∧
      (first T d = 0 ∨ second T d = 0) := by
  obtain ⟨d, hd, he⟩ := realize T hL ht
  rw [common, hz, min_eq_iff] at he
  rcases he with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨d, hd, a.ge, a.ge.trans b, Or.inl a⟩
  · exact ⟨d, hd, a.ge.trans b, a.ge, Or.inr a⟩

theorem single (p r : FiniteLaw I) (b : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    (∀ d, allowed L d → 0 < b + delta p r d) ↔ 0 < b - L * tv p r := by
  have mass := p.sum_one.trans r.sum_one.symm
  constructor
  · intro h
    obtain ⟨d, hd, hv⟩ := attain p r (-L) mass
    rw [abs_neg, abs_of_nonneg hL] at hd
    simpa only [hv, neg_mul, ← sub_eq_add_neg] using h d hd
  · intro h d hd
    have bound := oscillation _ _ d 0 L mass hd
    rw [sub_zero, abs_le] at bound
    linarith only [h, bound.1]

/-- Universal quantification, unlike existence, distributes over conjunction. -/
theorem uniform {L : ℝ} (hL : 0 ≤ L) :
    (∀ d, allowed L d → 0 < first T d ∧ 0 < second T d) ↔
      0 < min (T.b₀ - L * tv T.p T.r) (T.b₁ - L * tv T.q T.r) := by
  rw [lt_min_iff, ← single T.p T.r T.b₀ hL, ← single T.q T.r T.b₁ hL]
  exact ⟨fun h => ⟨fun d hd => (h d hd).1, fun d hd => (h d hd).2⟩,
    fun ⟨h, k⟩ d hd => ⟨h d hd, k d hd⟩⟩

/-- Pairwise form of the span constraint, without a preferred zero. -/
def boundedSpan (L : ℝ) (d : I → ℝ) := ∀ i j, d i - d j ≤ L

omit [Fintype I] in
theorem boxSpan {L : ℝ} {d : I → ℝ} (hd : allowed L d) : boundedSpan L d := by
  intro i j
  exact (sub_le_self (d i) (hd j).1).trans (hd i).2

theorem translation (p r : FiniteLaw I) (d : I → ℝ) (c : ℝ) :
    delta p r (fun i => d i - c) = delta p r d := by
  simp only [delta, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, p.sum_one, r.sum_one]
  ring

/-- Subtracting a common minimum preserves both margins simultaneously. -/
theorem center {L : ℝ} {d : I → ℝ} (hd : boundedSpan L d) :
    ∃ e, allowed L e ∧ common T e = common T d := by
  have hn : (Finset.univ : Finset I).Nonempty := by
    by_contra hempty
    have h := T.r.sum_one
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at h
    exact zero_ne_one h
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ d hn
  exact ⟨fun i => d i - d j,
    fun i => ⟨sub_nonneg.mpr (hj i (Finset.mem_univ _)), hd i j⟩,
    by rw [common, common, first, first, second, second, translation, translation]⟩

theorem spanRange (L : ℝ) :
    {v | ∃ d, boundedSpan L d ∧ common T d = v} =
    {v | ∃ d, allowed L d ∧ common T d = v} := by
  ext v
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact center T hd
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d, boxSpan hd, rfl⟩

theorem uniformSpan {L : ℝ} (hL : 0 ≤ L) :
    (∀ d, boundedSpan L d → 0 < common T d) ↔
      0 < min (T.b₀ - L * tv T.p T.r) (T.b₁ - L * tv T.q T.r) := by
  rw [← uniform T hL]
  constructor
  · exact fun h d hd => lt_min_iff.mp (h d (boxSpan hd))
  · intro h d hd
    obtain ⟨e, he, eq⟩ := center T hd
    rw [← eq]
    exact lt_min_iff.mpr (h e he)

section Scientific

variable {S : Type*} [Fintype S] (A : FiniteKernel S I)
  (x z y : FiniteLaw S) (d₀ : I → ℝ)

/-- Fixed next-state laws x,z and the already selected next-state law y.
Each ambiguity uses that law and the shared observation kernel. -/
def experiment : Trial I where
  p := A.predictive x
  q := A.predictive z
  r := A.predictive y
  b₀ := score A x d₀ - score A y d₀
  b₁ := score A z d₀ - score A y d₀

def advantage (d : I → ℝ) :=
  min (score A x (d₀ + d) - score A y (d₀ + d))
    (score A z (d₀ + d) - score A y (d₀ + d))

/-- Both scores omit the same log partition, so differences need only
the predictive masses with the sign selected minus fixed. -/
theorem shift (d : I → ℝ) :
    score A x (d₀ + d) - score A y (d₀ + d) =
      score A x d₀ - score A y d₀ + delta (A.predictive x) (A.predictive y) d := by
  simp only [score, cost, delta, Pi.add_apply, add_mul, mul_sub, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  ring

theorem comparison (d : I → ℝ) :
    advantage A x z y d₀ d = common (experiment A x z y d₀) d := by
  rw [advantage, shift, shift]
  rfl

/-- Exact one-step expected-free-energy comparison for fixed predictive
experiments, with no policy penalty or past variational cost. -/
theorem scientific {L : ℝ} (hL : 0 ≤ L) :
    let U := experiment A x z y d₀
    ∃ t ∈ knots U,
      IsGreatest {v | ∃ d, boundedSpan L d ∧ advantage A x z y d₀ d = v} (dual U L t) ∧
      IsLeast {v | ∃ s, unit s ∧ dual U L s = v} (dual U L t) := by
  dsimp only
  simp_rw [comparison]
  rw [spanRange]
  exact minimax _ hL

variable {X : Type*} [Fintype X] (prior : FiniteLaw X)
  (P Q : FiniteKernel X S) (w : X → ℝ) (hw : ∀ a, unit (w a))

/-- Mix rows before marginalizing the initial state. Deterministic choices
are included. Neither fixed action conditions the prior on that choice. -/
def choose : FiniteKernel X S where
  mass a s := w a * P a s + (1 - w a) * Q a s
  nonneg a s := add_nonneg (mul_nonneg (hw a).1 (P.nonneg _ _))
    (mul_nonneg (sub_nonneg.mpr (hw a).2) (Q.nonneg _ _))
  sum_one a := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, P.sum_one, Q.sum_one]
    ring

theorem selector {L : ℝ} (hL : 0 ≤ L) :
    let a := P.predictive prior
    let b := Q.predictive prior
    let c := (choose P Q w hw).predictive prior
    let U := experiment A a b c d₀
    ∃ t ∈ knots U,
      IsGreatest {v | ∃ d, boundedSpan L d ∧ advantage A a b c d₀ d = v} (dual U L t) ∧
      IsLeast {v | ∃ s, unit s ∧ dual U L s = v} (dual U L t) :=
  scientific A _ _ _ d₀ hL

end Scientific

section Independent

open HiddenTransition (Weight mix wins gain lower upper gap radius)

variable {S X : Type*} [Fintype S] [Fintype X] (w : Weight) (A : FiniteKernel S I)
  (x z y : FiniteLaw S) (d₀ : I → ℝ)

theorem independent (prior : FiniteLaw X) (P Q : FiniteKernel X S) :
    (choose P Q (fun _ => w.val) (fun _ => ⟨w.pos.le, w.lt.le⟩)).predictive prior =
      mix w (P.predictive prior) (Q.predictive prior) := by
  apply FiniteLaw.ext_mass
  funext s
  change (∑ a, prior a * (w.val * P a s + (1 - w.val) * Q a s)) =
    w.val * (∑ a, prior a * P a s) + (1 - w.val) * (∑ a, prior a * Q a s)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

def ambiguity := ∑ s, FiniteInformation.entropy (A.row s) * x s

/-- Matching predictive masses alone would omit the second premise. -/
def linearCase :=
  A.predictive y = mix w (A.predictive x) (A.predictive z) ∧
    ambiguity A y = w.val * ambiguity A x + (1 - w.val) * ambiguity A z

theorem hiddenCoin : linearCase w A x z (mix w x z) :=
  ⟨HiddenTransition.predictive w x z A, HiddenTransition.linear w x z _⟩

theorem sameScore (h : linearCase w A x z y) (d : I → ℝ) :
    score A y d = score A (mix w x z) d := by
  obtain ⟨m, n⟩ := hiddenCoin w A x z
  have hm := h.1.trans m.symm
  have hn := h.2.trans n.symm
  unfold ambiguity at hn
  rw [score, score, hm, cost, cost, hn]

theorem sameWin (h : linearCase w A x z y) (d : I → ℝ) :
    (0 < first (experiment A x z y d₀) d ∧ 0 < second (experiment A x z y d₀) d) ↔
    wins w A x z (d₀ + d) := by
  rw [← lt_min_iff]
  change 0 < common (experiment A x z y d₀) d ↔ _
  rw [← comparison, advantage, sameScore w A x z y h, lt_min_iff, sub_pos, sub_pos]
  rfl

/-- The optimum is positive exactly on the independent-coin possibility
window when both the mixed outcomes and the mixed ambiguity agree. -/
theorem coin (h : linearCase w A x z y) {L t : ℝ} (hL : 0 ≤ L)
    (ht : leastKnot (experiment A x z y d₀) L t) :
    0 < dual (experiment A x z y d₀) L t ↔
      lower w A x z < upper w A x z ∧
      lower w A x z < gap A x z d₀ + radius A x z L ∧
      gap A x z d₀ - radius A x z L < upper w A x z := by
  rw [← possible _ hL ht, ← HiddenTransition.possible w A x z d₀ L hL]
  simp_rw [sameWin w A x z y d₀ h]

theorem coinUniform (h : linearCase w A x z y) {L : ℝ} (hL : 0 ≤ L) :
    let U := experiment A x z y d₀
    0 < min (U.b₀ - L * tv U.p U.r) (U.b₁ - L * tv U.q U.r) ↔
      lower w A x z < gap A x z d₀ - radius A x z L ∧
      gap A x z d₀ + radius A x z L < upper w A x z := by
  dsimp only
  rw [← uniform _ hL, ← HiddenTransition.uniform w A x z d₀ L hL]
  simp_rw [sameWin w A x z y d₀ h]

end Independent

end
end SelectorMargin
