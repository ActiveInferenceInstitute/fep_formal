import SelectorExample

/-!
# Thresholds, sensitivity and plateaus of the common preference margin

All laws, expected ambiguities and baseline logits remain fixed as the
permitted span changes. The dual weight is a comparison variable.
-/

open FEP Robustness SelectorMargin
open HiddenTransition (allowed)

namespace Frontier
noncomputable section

variable {I : Type*} [Fintype I] (T : Trial I)

def intercept (t : ℝ) := t * T.b₀ + (1 - t) * T.b₁
def variation (t : ℝ) := tv (blend T t) T.r

theorem line (L t : ℝ) : dual T L t = intercept T t + L * variation T t := rfl

def wins (L : ℝ) :=
  ∃ d, boundedSpan L d ∧ 0 < first T d ∧ 0 < second T d

theorem least_exists (L : ℝ) : ∃ t, leastKnot T L t :=
  Finset.exists_min_image (knots T) (dual T L) ⟨0, zeroKnot T⟩

/-- The lower envelope is defined even for negative arguments. Only
nonnegative arguments have the budget interpretation. -/
def rho (L : ℝ) := dual T L (least_exists T L).choose

theorem minimum (L : ℝ) : ∃ t, leastKnot T L t ∧ dual T L t = rho T L :=
  ⟨_, (least_exists T L).choose_spec, rfl⟩

theorem bound (L : ℝ) {u : ℝ} (hu : u ∈ knots T) : rho T L ≤ dual T L u :=
  (least_exists T L).choose_spec.2 u hu

theorem extremum {L : ℝ} (hL : 0 ≤ L) :
    IsGreatest {v | ∃ d, boundedSpan L d ∧ common T d = v} (rho T L) ∧
    IsLeast {v | ∃ t, unit t ∧ dual T L t = v} (rho T L) := by
  rw [spanRange]
  exact certificate T hL (least_exists T L).choose_spec

theorem wins_iff {L : ℝ} (hL : 0 ≤ L) : wins T L ↔ 0 < rho T L := by
  have top := (extremum T hL).1
  constructor
  · rintro ⟨d, hd, a, b⟩
    exact (show 0 < common T d from lt_min a b).trans_le (top.2 ⟨d, hd, rfl⟩)
  · intro h
    obtain ⟨d, hd, hv⟩ := top.1
    rw [← hv, common, lt_min_iff] at h
    exact ⟨d, hd, h⟩

theorem finite_test {L : ℝ} (hL : 0 ≤ L) :
    wins T L ↔ ∀ t ∈ knots T, 0 < dual T L t := by
  rw [wins_iff T hL]
  obtain ⟨t, ht, eq⟩ := minimum T L
  exact ⟨fun h _ hu => h.trans_le (bound T L hu), fun h => (h t ht.1).trans_eq eq⟩

theorem variation_nonneg (t : ℝ) : 0 ≤ variation T t :=
  div_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (by norm_num)

theorem variation_bound {t : ℝ} (ht : unit t) : variation T t ≤ 1 := by
  have h : ∑ i, |T.r i - blend T t i| ≤ ∑ i, (T.r i + blend T t i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have p : 0 ≤ blend T t i := add_nonneg (mul_nonneg ht.1 (T.p.nonneg _))
      (mul_nonneg (sub_nonneg.mpr ht.2) (T.q.nonneg _))
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (T.r.nonneg i), abs_of_nonneg p])
  rw [Finset.sum_add_distrib, neutral, T.r.sum_one] at h
  unfold variation tv
  linarith

theorem variation_zero (t : ℝ) : variation T t = 0 ↔ ∀ i, T.r i = blend T t i := by
  unfold variation tv
  rw [div_eq_zero_iff, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)]
  simp [sub_eq_zero]

def blocked := ∃ t ∈ knots T, variation T t = 0 ∧ intercept T t ≤ 0
def clearFlats := ∀ t ∈ knots T, variation T t = 0 → 0 < intercept T t
def rising := (knots T).filter (fun t => 0 < variation T t)
def root (t : ℝ) := -intercept T t / variation T t

/-- A threshold must come from a strictly rising line. -/
def critical (t : ℝ) := clearFlats T ∧ t ∈ rising T ∧ ∀ u ∈ rising T, root T u ≤ root T t

theorem divide_margin {t : ℝ} (gt : 0 < variation T t) (L : ℝ) :
    dual T L t = variation T t * (L - root T t) := by
  rw [line, root, mul_sub, mul_div_cancel₀ _ gt.ne']
  ring

theorem first_contact {t : ℝ} (c : critical T t) :
    dual T (root T t) t = 0 ∧ ∀ u ∈ knots T, 0 ≤ dual T (root T t) u := by
  obtain ⟨clear, ht, best⟩ := c
  constructor
  · rw [divide_margin T (Finset.mem_filter.mp ht).2, sub_self, mul_zero]
  · intro u hu
    rcases (variation_nonneg T u).eq_or_lt with h | h
    · rw [line, ← h, mul_zero, add_zero]
      exact (clear u hu h.symm).le
    rw [divide_margin T h]
    exact mul_nonneg h.le (sub_nonneg.mpr (best u (Finset.mem_filter.mpr ⟨hu, h⟩)))

theorem exact_sign {t : ℝ} (c : critical T t) (L : ℝ) :
    (rho T L < 0 ↔ L < root T t) ∧
    (rho T L = 0 ↔ L = root T t) ∧
    (0 < rho T L ↔ root T t < L) := by
  obtain ⟨ct, gt⟩ := Finset.mem_filter.mp c.2.1
  obtain ⟨u, hu, eq⟩ := minimum T L
  have low (hl : L < root T t) : rho T L < 0 := by
    apply lt_of_le_of_lt (bound T L ct)
    rw [divide_margin T gt]
    exact mul_neg_of_pos_of_neg gt (sub_neg.mpr hl)
  have tie (he : L = root T t) : rho T L = 0 := by
    subst L
    obtain ⟨a, b⟩ := first_contact T c
    exact le_antisymm ((bound T _ ct).trans_eq a) ((b u hu.1).trans_eq eq)
  have high (hh : root T t < L) : 0 < rho T L := by
    rw [← eq]
    rcases (variation_nonneg T u).eq_or_lt with h | h
    · rw [line, ← h, mul_zero, add_zero]
      exact c.1 u hu.1 h.symm
    rw [divide_margin T h]
    exact mul_pos h (sub_pos.mpr ((c.2.2 u (Finset.mem_filter.mpr ⟨hu.1, h⟩)).trans_lt hh))
  rcases lt_trichotomy L (root T t) with h | h | h
  · specialize low h
    simp only [low, h, h.ne, low.ne, h.not_gt, low.not_gt, iff_self, and_self]
  · rw [tie h, h]
    simp
  · specialize high h
    simp only [high, h, h.ne', high.ne', h.not_gt, high.not_gt, iff_self, and_self]

theorem critical_tie {t : ℝ} (c : critical T t) (h : 0 ≤ root T t) :
    rho T (root T t) = 0 ∧ ¬wins T (root T t) ∧
      ∃ d, boundedSpan (root T t) d ∧ 0 ≤ first T d ∧ 0 ≤ second T d ∧
        (first T d = 0 ∨ second T d = 0) := by
  have hz := (exact_sign T c _).2.1.mpr rfl
  obtain ⟨u, hu, eq⟩ := minimum T (root T t)
  obtain ⟨d, hd, he⟩ := contact T h hu (eq.trans hz)
  exact ⟨hz, fun win => hz.not_gt ((wins_iff T h).mp win), d, boxSpan hd, he⟩

/-- Empty rising set and flat obstructions are decided before division. -/
theorem budget_frontier :
    (blocked T ∧ ∀ L, 0 ≤ L → ¬ wins T L) ∨
    ((∀ t ∈ knots T, variation T t = 0 ∧ 0 < intercept T t) ∧
      ∀ L, 0 ≤ L → wins T L) ∨
    ∃ t, critical T t ∧ ∀ L, 0 ≤ L → (wins T L ↔ root T t < L) := by
  by_cases hs : blocked T
  · left
    refine ⟨hs, ?_⟩
    obtain ⟨t, ht, zero, bad⟩ := hs
    intro L hL win
    have h := (finite_test T hL).mp win t ht
    rw [line, zero, mul_zero, add_zero] at h
    exact bad.not_gt h
  right
  have clear : clearFlats T := by
    intro t ht hz
    exact lt_of_not_ge (fun h => hs ⟨t, ht, hz, h⟩)
  by_cases hr : (rising T).Nonempty
  · right
    obtain ⟨t, ht, best⟩ := Finset.exists_max_image _ (root T) hr
    have c : critical T t := ⟨clear, ht, best⟩
    exact ⟨t, c, fun L h => (wins_iff T h).trans (exact_sign T c L).2.2⟩
  left
  have flat : ∀ t ∈ knots T, variation T t = 0 := by
    intro t ht
    exact le_antisymm (le_of_not_gt (fun h => hr ⟨t, Finset.mem_filter.mpr ⟨ht, h⟩⟩))
      (variation_nonneg T t)
  refine ⟨fun t ht => ⟨flat t ht, clear t ht (flat t ht)⟩, ?_⟩
  intro L hL
  rw [finite_test T hL]
  intro t ht
  rw [line, flat t ht, mul_zero, add_zero]
  exact clear t ht (flat t ht)

/-- Any optimal dual weight can support the curve, even off the grid. -/
def active (L t : ℝ) := unit t ∧ dual T L t = rho T L

theorem active_exists (L : ℝ) : ∃ t, active T L t := by
  obtain ⟨t, ht, eq⟩ := minimum T L
  exact ⟨t, inUnit T ht.1, eq⟩

theorem all_weights {L t : ℝ} (hL : 0 ≤ L) (ht : unit t) : rho T L ≤ dual T L t :=
  (extremum T hL).2.2 ⟨_, ht, rfl⟩

theorem sensitivity {L M t u : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (left : active T L t) (right : active T M u) :
    variation T u * (M - L) ≤ rho T M - rho T L ∧
    rho T M - rho T L ≤ variation T t * (M - L) := by
  obtain ⟨ht, a⟩ := left
  obtain ⟨hu, b⟩ := right
  have c := all_weights T hL hu
  have e := all_weights T hM ht
  rw [line] at a b c e
  constructor <;> linarith only [a, b, c, e]

theorem diminishing_slope {L M t u : ℝ} (hL : 0 ≤ L) (lt : L < M)
    (left : active T L t) (right : active T M u) : variation T u ≤ variation T t := by
  obtain ⟨a, b⟩ := sensitivity T hL (hL.trans lt.le) left right
  exact (mul_le_mul_iff_left₀ (sub_pos.mpr lt)).mp (a.trans b)

theorem monotone_lipschitz {L M : ℝ} (hL : 0 ≤ L) (le : L ≤ M) :
    0 ≤ rho T M - rho T L ∧ rho T M - rho T L ≤ M - L := by
  obtain ⟨t, left⟩ := active_exists T L
  obtain ⟨u, right⟩ := active_exists T M
  obtain ⟨a, b⟩ := sensitivity T hL (hL.trans le) left right
  refine ⟨(mul_nonneg (variation_nonneg T u) (sub_nonneg.mpr le)).trans a, b.trans ?_⟩
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (variation_bound T left.1) (sub_nonneg.mpr le)

theorem affine_budget (w L M t : ℝ) :
    dual T (w*L + (1-w)*M) t = w * dual T L t + (1-w) * dual T M t := by
  simp only [line]
  ring

theorem concavity {w : ℝ} (hw : unit w) (L M : ℝ) :
    w * rho T L + (1-w) * rho T M ≤ rho T (w*L + (1-w)*M) := by
  obtain ⟨t, ht, eq⟩ := minimum T (w*L + (1-w)*M)
  rw [← eq, affine_budget]
  exact add_le_add (mul_le_mul_of_nonneg_left (bound T L ht.1) hw.1)
    (mul_le_mul_of_nonneg_left (bound T M ht.1) (sub_nonneg.mpr hw.2))

theorem common_line {L M t w : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) (hw : unit w)
    (left : active T L t) (right : active T M t) :
    rho T (w*L + (1-w)*M) = w * rho T L + (1-w) * rho T M ∧
    active T (w*L + (1-w)*M) t := by
  have ok := add_nonneg (mul_nonneg hw.1 hL) (mul_nonneg (sub_nonneg.mpr hw.2) hM)
  have h := all_weights T ok left.1
  rw [affine_budget, left.2, right.2] at h
  have he := le_antisymm h (concavity T hw L M)
  exact ⟨he, left.1, by rw [affine_budget, left.2, right.2, he]⟩

def finalWeight (t : ℝ) :=
  t ∈ knots T ∧ (∀ u ∈ knots T, variation T t ≤ variation T u) ∧
    ∀ u ∈ knots T, variation T u = variation T t → intercept T t ≤ intercept T u

theorem final_choice : ∃ t, finalWeight T t := by
  obtain ⟨v, hv, least⟩ := Finset.exists_min_image (knots T) (variation T) ⟨0, zeroKnot T⟩
  obtain ⟨t, ht, best⟩ := Finset.exists_min_image
    ((knots T).filter (fun u => variation T u = variation T v)) (intercept T)
      ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
  obtain ⟨ht, eq⟩ := Finset.mem_filter.mp ht
  exact ⟨t, ht, fun u hu => eq.trans_le (least u hu),
    fun u hu h => best u (Finset.mem_filter.mpr ⟨hu, h.trans eq⟩)⟩

def overtake (t u : ℝ) :=
  (intercept T t - intercept T u) / (variation T u - variation T t)

/-- Include zero explicitly. Equal slopes need no division. -/
def crossovers (t : ℝ) :=
  insert (0 : ℝ) (((knots T).filter (fun u => variation T t < variation T u)).image
    (overtake T t))

theorem zero_cross (t : ℝ) : 0 ∈ crossovers T t := by simp [crossovers]

def onset (t : ℝ) := (crossovers T t).max' ⟨0, zero_cross T t⟩

theorem onset_nonneg (t : ℝ) : 0 ≤ onset T t :=
  Finset.le_max' _ _ (zero_cross T t)

theorem steeper {t u : ℝ} (h : variation T t < variation T u) (L : ℝ) :
    overtake T t u ≤ L ↔ dual T L t ≤ dual T L u := by
  rw [overtake, div_le_iff₀ (sub_pos.mpr h), line, line]
  constructor <;> intro a <;> linarith

theorem cutoff {t L : ℝ} (fin : finalWeight T t) (hL : 0 ≤ L) :
    onset T t ≤ L ↔ ∀ u ∈ knots T, dual T L t ≤ dual T L u := by
  constructor
  · intro h u hu
    rcases (fin.2.1 u hu).eq_or_lt with eq | gt
    · rw [line, line, eq]
      exact add_le_add_left (fin.2.2 u hu eq.symm) _
    apply (steeper T gt L).mp
    have hm : overtake T t u ∈ crossovers T t := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, gt⟩, rfl⟩)
    exact (Finset.le_max' _ _ hm).trans h
  · intro h
    refine Finset.max'_le (crossovers T t) ⟨0, zero_cross T t⟩ L ?_
    intro v hv
    simp only [crossovers, Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at hv
    rcases hv with rfl | ⟨u, ⟨hu, gt⟩, rfl⟩
    · exact hL
    exact (steeper T gt L).mpr (h u hu)

theorem eventual_ray {t L : ℝ} (fin : finalWeight T t) (hL : 0 ≤ L) :
    onset T t ≤ L ↔ rho T L = dual T L t := by
  rw [cutoff T fin hL]
  obtain ⟨u, hu, eq⟩ := minimum T L
  exact ⟨fun h => le_antisymm (bound T L fin.1) ((h u hu.1).trans_eq eq),
    fun h v hv => h.ge.trans (bound T L hv)⟩

/-- Evaluate the same problem with zero intercepts and unit budget.
The optimum over knots is also the optimum over the full segment. -/
theorem closest_weight {t u : ℝ} (fin : finalWeight T t) (hu : unit u) :
    variation T t ≤ variation T u := by
  let U : Trial I := {T with b₀ := 0, b₁ := 0}
  obtain ⟨v, hv, eq⟩ := minimum U 1
  have h := eq.trans_le (all_weights U zero_le_one hu)
  have line₀ (s : ℝ) : dual U 1 s = variation T s := by
    simp only [U, dual, variation, mul_zero, zero_add, one_mul]
    rfl
  rw [line₀, line₀] at h
  exact (fin.2.1 v hv.1).trans h

def plateau := ∃ K y : ℝ, 0 ≤ K ∧ ∀ L, K ≤ L → rho T L = y

theorem plateau_iff :
    plateau T ↔ ∃ u, unit u ∧ ∀ i, T.r i = blend T u i := by
  obtain ⟨t, fin⟩ := final_choice T
  constructor
  · rintro ⟨M, y, hM, constant⟩
    let L := onset T t + M
    have a : onset T t ≤ L := le_add_of_nonneg_right hM
    have b : M ≤ L := le_add_of_nonneg_left (onset_nonneg T t)
    have c := hM.trans b
    have h := (eventual_ray T fin c).mp a
    have h' := (eventual_ray T fin (show 0 ≤ L+1 by linarith)).mp (by linarith)
    rw [constant _ b, line] at h
    rw [constant _ (by linarith), line] at h'
    exact ⟨t, inUnit T fin.1, (variation_zero T t).mp (by linarith only [h, h'])⟩
  · rintro ⟨u, hu, same⟩
    have h := closest_weight T fin hu
    have zero := le_antisymm (h.trans_eq ((variation_zero T u).mpr same)) (variation_nonneg T t)
    refine ⟨onset T t, intercept T t, onset_nonneg T t, ?_⟩
    intro L hL
    rw [(eventual_ray T fin ((onset_nonneg T t).trans hL)).mp hL, line, zero, mul_zero, add_zero]

theorem obstruction_iff :
    (¬∃ L, 0 ≤ L ∧ wins T L) ↔ ∃ u, unit u ∧
      (∀ i, T.r i = blend T u i) ∧ intercept T u ≤ 0 := by
  constructor
  · intro none
    rcases budget_frontier T with ⟨⟨u, hu, hz, bad⟩, _⟩ | ⟨_, all⟩ | ⟨t, _, rule⟩
    · exact ⟨u, inUnit T hu, (variation_zero T u).mp hz, bad⟩
    · exact (none ⟨0, le_rfl, all 0 le_rfl⟩).elim
    have h := le_max_left 0 (root T t)
    have hL : 0 ≤ max 0 (root T t) + 1 := by linarith
    exact (none ⟨_, hL, (rule _ hL).mpr (by linarith [le_max_right 0 (root T t)])⟩).elim
  · rintro ⟨u, hu, same, bad⟩ ⟨L, hL, win⟩
    have h := ((wins_iff T hL).mp win).trans_le (all_weights T hL hu)
    rw [line, (variation_zero T u).mpr same, mul_zero, add_zero] at h
    exact bad.not_gt h

theorem sensor_threshold {L : ℝ} (hL : 0 ≤ L) :
    wins physical L ↔ Real.log (27/4) < L := SelectorMargin.threshold hL

/-- An algebraic pair of disjoint fixed forecasts with a midpoint selector.
The offsets in this example are free parameters. -/
def midpoint (b c : ℝ) : Trial (Fin 2) where
  p := FiniteLaw.pointMass 0
  q := FiniteLaw.pointMass 1
  r := initial
  b₀ := b
  b₁ := c

theorem mid_variation (b c : ℝ) : variation (midpoint b c) (1/2) = 0 := by
  rw [variation_zero]
  intro i
  fin_cases i <;> norm_num [blend, midpoint, initial, FiniteLaw.pointMass]

theorem mid_bound (b c : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    rho (midpoint b c) L ≤ min (b + L/2) ((b+c)/2) := by
  have ht := all_weights (midpoint b c) hL (show unit 1 by norm_num [unit])
  have hm := all_weights (midpoint b c) hL (show unit (1/2) by norm_num [unit])
  rw [line, mid_variation, mul_zero, add_zero, intercept] at hm
  norm_num [dual, tv, blend, midpoint, initial, FiniteLaw.pointMass, Fin.sum_univ_two] at ht
  simp only [midpoint] at hm
  exact le_min (ht.trans_eq (by ring)) (hm.trans_eq (by ring))

/-- If b ≤ c, raise only the second outcome logit up to the first tie.
Additional budget cannot improve the common margin after that point. -/
theorem midpoint_curve {b c L : ℝ} (h : b ≤ c) (hL : 0 ≤ L) :
    rho (midpoint b c) L = min (b + L/2) ((b+c)/2) := by
  let d : Fin 2 → ℝ := ![0, min L (c-b)]
  have hd : allowed L d := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hL⟩
    · exact ⟨le_min hL (sub_nonneg.mpr h), min_le_left _ _⟩
  refine le_antisymm (mid_bound b c hL) ?_
  have lb : common (midpoint b c) d ≤ rho (midpoint b c) L :=
    (extremum (midpoint b c) hL).1.2 ⟨d, boxSpan hd, rfl⟩
  refine le_trans ?_ lb
  have h₀ : first (midpoint b c) d = b + min L (c-b) / 2 := by
    norm_num [first, midpoint, delta, initial, FiniteLaw.pointMass, Fin.sum_univ_two, d]
    ring
  have h₁ : second (midpoint b c) d = c - min L (c-b) / 2 := by
    norm_num [second, midpoint, delta, initial, FiniteLaw.pointMass, Fin.sum_univ_two, d]
    ring
  rw [common, h₀, h₁]
  rcases le_total L (c-b) with le | le
  · rw [min_eq_left le]
    refine (min_le_left (b + L/2) ((b+c)/2)).trans ?_
    exact le_min le_rfl (by linarith)
  · rw [min_eq_right le]
    refine (min_le_right (b + L/2) ((b+c)/2)).trans ?_
    exact le_min (by linarith) (by linarith)

theorem midpoint_plateau {L : ℝ} (hL : 0 ≤ L) :
    rho (midpoint 0 2) L = min (L/2) 1 := by
  rw [midpoint_curve (show (0 : ℝ) ≤ 2 by norm_num) hL]
  norm_num

theorem permanent_tie : ¬∃ L, 0 ≤ L ∧ wins (midpoint (-2) 2) L := by
  apply (obstruction_iff _).mpr
  refine ⟨1/2, by norm_num [unit], (variation_zero _ _).mp (mid_variation _ _), ?_⟩
  norm_num [intercept, midpoint]

/-- Coincident laws give no positive-slope candidates. Feasibility is
determined solely by both offsets, including at zero budget. -/
theorem empty_rising (p : FiniteLaw I) (b c : ℝ) :
    let U : Trial I := ⟨p, p, p, b, c⟩
    rising U = ∅ ∧ ∀ L, 0 ≤ L → (wins U L ↔ 0 < b ∧ 0 < c) := by
  intro U
  have flat (t : ℝ) : variation U t = 0 := by
    rw [variation_zero]
    intro i
    dsimp [U, blend]
    ring
  constructor
  · ext t
    simp [rising, flat]
  · intro L hL
    simp only [wins, U, first, second, delta, sub_self, mul_zero, Finset.sum_const_zero,
      add_zero]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨0, boxSpan (fun _ => ⟨le_rfl, hL⟩), h⟩⟩

theorem no_least_winner {t L : ℝ} (c : critical T t) (nonneg : 0 ≤ root T t)
    (hL : 0 ≤ L) (win : wins T L) : ∃ M, 0 ≤ M ∧ M < L ∧ wins T M := by
  have above := (exact_sign T c L).2.2.mp ((wins_iff T hL).mp win)
  have h : 0 ≤ (L + root T t)/2 := by linarith
  exact ⟨_, h, by linarith, (wins_iff T h).mpr ((exact_sign T c _).2.2.mpr (by linarith))⟩

/-- No positive-slope knot is equivalent to all forecasts coinciding. -/
theorem empty_rising_iff : rising T = ∅ ↔ T.r = T.p ∧ T.r = T.q := by
  constructor
  · intro empty
    have flat (t) (ht : t ∈ knots T) : ∀ i, T.r i = blend T t i := by
      apply (variation_zero T t).mp
      apply le_antisymm _ (variation_nonneg T t)
      apply le_of_not_gt
      intro gt
      have mem : t ∈ rising T := Finset.mem_filter.mpr ⟨ht, gt⟩
      simp [empty] at mem
    constructor
    · apply FiniteLaw.ext_mass
      funext i
      simpa only [blend, one_mul, sub_self, zero_mul, add_zero] using flat 1 (oneKnot T) i
    · apply FiniteLaw.ext_mass
      funext i
      simpa only [blend, zero_mul, zero_add, sub_zero, one_mul] using flat 0 (zeroKnot T) i
  · rintro ⟨hp, hq⟩
    have flat (t) : variation T t = 0 := by
      rw [variation_zero]
      intro i
      rw [blend, ← hp, ← hq]
      ring
    ext t
    simp [rising, flat]

/-- The least TV distance to the forecast segment is an optimal global
lower slope bound. Equality occurs on the final ray. -/
theorem sharp_lower_slope {t : ℝ} (fin : finalWeight T t) :
    IsGreatest {v : ℝ | ∀ L M, 0 ≤ L → L ≤ M →
      v * (M-L) ≤ rho T M - rho T L} (variation T t) := by
  constructor
  · intro L M hL le
    obtain ⟨u, au⟩ := active_exists T L
    obtain ⟨v, av⟩ := active_exists T M
    exact (mul_le_mul_of_nonneg_right (closest_weight T fin av.1) (sub_nonneg.mpr le)).trans
      (sensitivity T hL (hL.trans le) au av).1
  · intro v h
    have hK := onset_nonneg T t
    have ge : onset T t ≤ onset T t + 1 := by linarith
    have lo := h _ _ hK ge
    rw [(eventual_ray T fin hK).mp le_rfl, (eventual_ray T fin (hK.trans ge)).mp ge,
      line, line] at lo
    linarith only [lo]

/-- A single knot realizes the least baseline over *all* matching mixtures.
The final line reaches that level for the first time at its computed onset. -/
theorem plateau_level {t : ℝ} (fin : finalWeight T t) (hp : plateau T) :
    IsLeast {v | ∃ u, unit u ∧ (∀ i, T.r i = blend T u i) ∧ intercept T u = v}
      (intercept T t) ∧
    ∀ L, 0 ≤ L → (rho T L = intercept T t ↔ onset T t ≤ L) := by
  obtain ⟨u, hu, same⟩ := (plateau_iff T).mp hp
  have zero : variation T t = 0 := le_antisymm
    ((closest_weight T fin hu).trans_eq ((variation_zero T u).mpr same)) (variation_nonneg T t)
  have level (L) (hL : 0 ≤ L) : rho T L = intercept T t ↔ onset T t ≤ L := by
    rw [eventual_ray T fin hL, line, zero, mul_zero, add_zero]
  refine ⟨⟨⟨t, inUnit T fin.1, (variation_zero T t).mp zero, rfl⟩, ?_⟩, level⟩
  rintro _ ⟨s, hs, eq, rfl⟩
  have h := all_weights T (onset_nonneg T t) hs
  rw [(level _ (onset_nonneg T t)).mpr le_rfl, line, (variation_zero T s).mpr eq,
    mul_zero, add_zero] at h
  exact h

/-- Off the forecast segment every extra unit of budget increases the
optimal common margin, which eventually exceeds any prescribed target. -/
theorem off_segment (h : ¬∃ u, unit u ∧ ∀ i, T.r i = blend T u i) :
    (∀ L M, 0 ≤ L → L < M → rho T L < rho T M) ∧
    ∀ y : ℝ, ∃ K : ℝ, 0 ≤ K ∧ ∀ L, K ≤ L → y < rho T L := by
  obtain ⟨t, fin⟩ := final_choice T
  have gt : 0 < variation T t :=
    (variation_nonneg T t).lt_of_ne (fun hz =>
      h ⟨t, inUnit T fin.1, (variation_zero T t).mp hz.symm⟩)
  constructor
  · intro L M hL lt
    exact sub_pos.mp ((mul_pos gt (sub_pos.mpr lt)).trans_le
      ((sharp_lower_slope T fin).1 L M hL lt.le))
  intro y
  let a := (y - intercept T t) / variation T t
  refine ⟨max (onset T t) (a + 1), (onset_nonneg T t).trans (le_max_left _ _), ?_⟩
  intro L hL
  obtain ⟨hK, ha⟩ := max_le_iff.mp hL
  have above : a < L := by linarith only [ha]
  have lt := (div_lt_iff₀ gt).mp above
  rw [(eventual_ray T fin ((onset_nonneg T t).trans hK)).mp hK, line]
  linarith only [lt]

/-- A zero objective is attainable at zero budget, yet replacing strict
success by a nonnegative comparison accepts this tie. -/
theorem inclusive_failure :
    rho (midpoint 0 2) 0 = 0 ∧ ¬ wins (midpoint 0 2) 0 := by
  rw [wins_iff _ le_rfl, midpoint_plateau le_rfl]
  norm_num

/-- The active TV slope can drop strictly. It need not be increasing. -/
theorem strict_drop :
    active (midpoint 0 2) 0 1 ∧ active (midpoint 0 2) 3 (1/2) ∧
    variation (midpoint 0 2) (1/2) < variation (midpoint 0 2) 1 := by
  have a : variation (midpoint 0 2) 1 = 1/2 := by
    norm_num [variation, tv, blend, midpoint, initial, FiniteLaw.pointMass, Fin.sum_univ_two]
  have b := mid_variation 0 2
  unfold active
  rw [line, line, midpoint_plateau le_rfl, midpoint_plateau (by norm_num : (0 : ℝ) ≤ 3), a, b]
  norm_num [unit, intercept, midpoint]

/-- At six nats, all positive-slope comparisons pass for these offsets.
The flat comparison is exactly tied, so the joint strict test fails. -/
theorem flat_failure :
    let U := midpoint (-2) 2
    (∀ t, unit t → 0 < variation U t → 0 < dual U 6 t) ∧
    rho U 6 = 0 ∧ ¬wins U 6 := by
  intro U
  have eq : rho U 6 = 0 := by
    unfold U
    rw [midpoint_curve (by norm_num) (by norm_num)]
    norm_num
  refine ⟨?_, eq, fun h => permanent_tie ⟨6, by norm_num, h⟩⟩
  intro t _ hp
  have h : variation U t = |t - 1/2| := by
    simp only [variation, tv, blend, U, midpoint, initial, FiniteLaw.pointMass, Fin.sum_univ_two]
    norm_num
    rw [abs_sub_comm (1/2 : ℝ) t, show (1/2 : ℝ) - (1-t) = t-1/2 by ring]
    ring
  have hi : intercept U t = 2 - 4*t := by
    simp only [intercept, U, midpoint]
    ring
  rw [line, hi]
  have lo : t - 1/2 ≤ variation U t := by rw [h]; exact le_abs_self _
  linarith only [lo, hp]

end
end Frontier
