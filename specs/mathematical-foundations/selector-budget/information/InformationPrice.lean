import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The value of a binary sensor with an information price

All logarithms are natural. The reference probability in every binary divergence
is strictly between zero and one. Observed probabilities include both endpoints.
At zero mass the entire weighted summand vanishes. No logarithm identity requiring
a positive numerator is used on a zero numerator.
-/

namespace InformationPrice
noncomputable section
open Real

def h : ℝ := log 2
def binaryH (x : ℝ) : ℝ := -(x * log x + (1-x) * log (1-x))
def term (x y : ℝ) : ℝ := x * log (x / y)
def kl (x y : ℝ) : ℝ := term x y + term (1-x) (1-y)
def w (t : ℝ) : ℝ := 1 / (1 + exp (h / t))
def value (t : ℝ) : ℝ := h / 2 + t * log ((1 + exp (-h / t)) / 2)
def rowGain (t x : ℝ) : ℝ := h * (1/2 - x) - t * (h - binaryH x)

theorem term_split {x y : ℝ} (hy : 0 < y) :
    term x y = x * (log x - log y) := by
  by_cases hx : x = 0
  · simp [term, hx]
  · rw [term, log_div hx hy.ne']

theorem term_strict {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hne : x ≠ y) :
    x - y < term x y := by
  have hne' : x / y ≠ 1 := fun he => hne ((div_eq_one_iff_eq hy.ne').mp he)
  have hb := mul_lt_mul_of_pos_left
    (self_sub_one_lt_mul_log (div_nonneg hx hy.le) hne') hy
  rw [mul_sub, mul_one, ← mul_assoc, mul_div_cancel₀ _ hy.ne'] at hb
  exact hb

theorem term_ge {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : x - y ≤ term x y := by
  rcases eq_or_ne x y with rfl | hne
  · simp [term]
  · exact (term_strict hx hy hne).le

theorem kl_self (x : ℝ) : kl x x = 0 := by simp [kl, term]

theorem kl_pos {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 < y) (hy' : y < 1) (hne : x ≠ y) : 0 < kl x y := by
  unfold kl
  linarith only [term_strict hx hy hne, term_ge (sub_nonneg.mpr hx') (sub_pos.mpr hy')]

theorem kl_nonneg {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 < y) (hy' : y < 1) : 0 ≤ kl x y := by
  rcases eq_or_ne x y with rfl | hne
  · exact (kl_self x).ge
  · exact (kl_pos hx hx' hy hy' hne).le

theorem kl_zero_iff {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 < y) (hy' : y < 1) : kl x y = 0 ↔ x = y := by
  constructor
  · exact fun he => by_contra fun hne => (kl_pos hx hx' hy hy' hne).ne' he
  · intro he
    rw [he, kl_self]

theorem w_bounds (t : ℝ) : 0 < w t ∧ w t < 1 := by
  have hpos := exp_pos (h / t)
  unfold w
  constructor
  · positivity
  · exact (div_lt_one (by positivity)).mpr (by linarith)

theorem w_ratio (t : ℝ) : w t = exp (-h / t) / (1 + exp (-h / t)) := by
  rw [w, neg_div, exp_neg]
  have hp := exp_pos (h / t)
  field_simp
  ring

theorem logs (t : ℝ) :
    log (w t) = -h / t - log (1 + exp (-h / t)) ∧
    log (1 - w t) = -log (1 + exp (-h / t)) := by
  have hz : 0 < 1 + exp (-h / t) := by positivity
  have hb : 1 - w t = 1 / (1 + exp (-h / t)) := by
    rw [w_ratio]
    field_simp
    ring
  constructor
  · rw [w_ratio, log_div (exp_pos _).ne' hz.ne', log_exp]
  · rw [hb, log_div one_ne_zero hz.ne', log_one, zero_sub]

/-- The exact difference from the optimum includes deterministic rows. -/
theorem row_identity {t : ℝ} (ht : 0 < t) (x : ℝ) :
    rowGain t x = value t - t * kl x (w t) := by
  obtain ⟨hp, hp'⟩ := w_bounds t
  obtain ⟨ha, hb⟩ := logs t
  have hz : 0 < 1 + exp (-h / t) := by positivity
  rw [rowGain, binaryH, value, kl, term_split hp, term_split (sub_pos.mpr hp'),
    ha, hb, log_div hz.ne' (by norm_num : (2:ℝ) ≠ 0), ← h]
  field_simp
  ring

theorem row_bound {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    rowGain t x ≤ value t ∧ (rowGain t x = value t ↔ x = w t) := by
  obtain ⟨hp, hp'⟩ := w_bounds t
  rw [row_identity ht]
  exact ⟨sub_le_self _ (mul_nonneg ht.le (kl_nonneg hx hx' hp hp')), by
    simp only [sub_eq_self, mul_eq_zero, ht.ne', false_or, kl_zero_iff hx hx' hp hp']⟩

/-- Parameters are P(A=0 | S=0) and P(A=0 | S=1), with fair S. -/
structure Channel where
  a : ℝ
  b : ℝ
  ha : 0 ≤ a
  ha' : a ≤ 1
  hb : 0 ≤ b
  hb' : b ≤ 1

/-- Action-zero mass and the two error masses. -/
def p (c : Channel) : ℝ := (c.a + c.b) / 2
def e0 (c : Channel) : ℝ := c.b / 2
def e1 (c : Channel) : ℝ := (1 - c.a) / 2
def error (c : Channel) : ℝ := e0 c + e1 c

/-- A zero-probability action is assigned conditional error zero by real division. -/
def x0 (c : Channel) : ℝ := e0 c / p c
def x1 (c : Channel) : ℝ := e1 c / (1 - p c)

def condH (c : Channel) : ℝ :=
  p c * binaryH (x0 c) + (1-p c) * binaryH (x1 c)

/-- Four cells of KL(P(S,A) ∥ P(S) P(A)), grouped by action. -/
def info (c : Channel) : ℝ :=
  (term (c.a / 2) (p c / 2) + term (c.b / 2) (p c / 2)) +
  (term ((1-c.a) / 2) ((1-p c) / 2) + term ((1-c.b) / 2) ((1-p c) / 2))

def condKL (t : ℝ) (c : Channel) : ℝ :=
  p c * kl (x0 c) (w t) + (1-p c) * kl (x1 c) (w t)

theorem mass_bounds (c : Channel) :
    (0 ≤ e0 c ∧ e0 c ≤ p c) ∧ (0 ≤ e1 c ∧ e1 c ≤ 1 - p c) := by
  unfold e0 e1 p
  exact ⟨⟨by linarith [c.hb], by linarith [c.ha]⟩,
    ⟨by linarith [c.ha'], by linarith [c.hb']⟩⟩

theorem p_bounds (c : Channel) : 0 ≤ p c ∧ p c ≤ 1 := by
  obtain ⟨⟨a, b⟩, ⟨d, e⟩⟩ := mass_bounds c
  exact ⟨a.trans b, sub_nonneg.mp (d.trans e)⟩

theorem ratio_bounds {m q : ℝ} (hm : 0 ≤ m) (hmq : m ≤ q) :
    (0 ≤ m / q ∧ m / q ≤ 1) ∧ q * (m / q) = m := by
  rcases (hm.trans hmq).eq_or_lt with hq | hq
  · have hm0 : m = 0 := by linarith
    simp [hm0]
  · exact ⟨⟨div_nonneg hm hq.le, (div_le_one hq).mpr hmq⟩, mul_div_cancel₀ m hq.ne'⟩

theorem rows (c : Channel) :
    ((0 ≤ x0 c ∧ x0 c ≤ 1) ∧ p c * x0 c = e0 c) ∧
    ((0 ≤ x1 c ∧ x1 c ≤ 1) ∧ (1 - p c) * x1 c = e1 c) := by
  obtain ⟨⟨a, b⟩, ⟨d, e⟩⟩ := mass_bounds c
  exact ⟨ratio_bounds a b, ratio_bounds d e⟩

theorem cell_info (m x : ℝ) :
    term (m * x) (m / 2) = m * (x * (log x + h)) := by
  by_cases hm : m = 0
  · simp [hm, term]
  by_cases hx : x = 0
  · simp [hx, term]
  have hratio : m * x / (m / 2) = x * 2 := by field_simp
  rw [term, hratio, log_mul hx (by norm_num : (2:ℝ) ≠ 0), h]
  ring

theorem info_identity (c : Channel) : info c = h - condH c := by
  obtain ⟨⟨_, u⟩, ⟨_, v⟩⟩ := rows c
  unfold e0 at u
  unfold e1 at v
  have a : p c * (1-x0 c) = c.a / 2 := by
    rw [mul_sub, mul_one, u, p]
    ring
  have b : (1-p c) * (1-x1 c) = (1-c.b) / 2 := by
    rw [mul_sub, mul_one, v, p]
    ring
  rw [info, ← a, ← u, ← v, ← b, cell_info, cell_info, cell_info, cell_info,
    condH, binaryH, binaryH]
  ring

theorem weighted_kl (c : Channel) {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    0 ≤ p c * kl (x0 c) q ∧ 0 ≤ (1-p c) * kl (x1 c) q := by
  obtain ⟨⟨⟨u,v⟩, _⟩, ⟨⟨s,r⟩, _⟩⟩ := rows c
  obtain ⟨hp, hp'⟩ := p_bounds c
  exact ⟨mul_nonneg hp (kl_nonneg u v hq hq'),
    mul_nonneg (sub_nonneg.mpr hp') (kl_nonneg s r hq hq')⟩

theorem kl_half (x : ℝ) : kl x (1/2) = h - binaryH x := by
  have hp : 0 < (1:ℝ)/2 := by norm_num
  rw [kl, show 1-(1:ℝ)/2 = 1/2 by norm_num, term_split hp, term_split hp,
    log_div one_ne_zero (by norm_num : (2:ℝ) ≠ 0), log_one, h, binaryH]
  ring

theorem info_nonneg (c : Channel) : 0 ≤ info c := by
  obtain ⟨ha, hb⟩ := weighted_kl c (q := 1/2) (by norm_num) (by norm_num)
  rw [kl_half] at ha hb
  rw [info_identity, condH]
  linarith only [ha, hb]

theorem condKL_nonneg (t : ℝ) (c : Channel) : 0 ≤ condKL t c := by
  obtain ⟨u,v⟩ := w_bounds t
  obtain ⟨a,b⟩ := weighted_kl c u v
  exact add_nonneg a b

/-- A zero-weight row contributes no constraint on its conditional probability. -/
theorem condKL_zero_iff (t : ℝ) (c : Channel) :
    condKL t c = 0 ↔
      (p c = 0 ∨ x0 c = w t) ∧ (1 - p c = 0 ∨ x1 c = w t) := by
  obtain ⟨u,v⟩ := w_bounds t
  obtain ⟨a,b⟩ := weighted_kl c u v
  obtain ⟨⟨⟨s,r⟩, _⟩, ⟨⟨i,j⟩, _⟩⟩ := rows c
  rw [condKL]
  constructor
  · intro he
    have ha : p c * kl (x0 c) (w t) = 0 := by linarith only [a,b,he]
    have hb : (1 - p c) * kl (x1 c) (w t) = 0 := by linarith only [a,b,he]
    rw [mul_eq_zero, kl_zero_iff s r u v] at ha
    rw [mul_eq_zero, kl_zero_iff i j u v] at hb
    exact ⟨ha,hb⟩
  · rintro ⟨ha,hb⟩
    rw [← kl_zero_iff s r u v, ← mul_eq_zero] at ha
    rw [← kl_zero_iff i j u v, ← mul_eq_zero] at hb
    rw [ha,hb,add_zero]

theorem channel_identity {t : ℝ} (ht : 0 < t) (c : Channel) :
    h * (1/2 - error c) - t * info c = value t - t * condKL t c := by
  obtain ⟨⟨_, u⟩, ⟨_, v⟩⟩ := rows c
  calc
    _ = p c * rowGain t (x0 c) + (1-p c) * rowGain t (x1 c) := by
      rw [info_identity, condH, error, ← u, ← v, rowGain, rowGain]
      ring
    _ = _ := by
      rw [row_identity ht, row_identity ht, condKL]
      ring

/-- Clear states emit their own bit. A mismatch emits a fair bit. -/
def forecast (c : Channel) : ℝ := c.a / 2 + error c / 2

theorem forecast_identity (c : Channel) : forecast c = 1/4 + p c / 2 := by
  unfold forecast error e0 e1 p
  ring

theorem forecast_bounds (c : Channel) : 1/4 ≤ forecast c ∧ forecast c ≤ 3/4 := by
  obtain ⟨ha,hb⟩ := p_bounds c
  rw [forecast_identity]
  constructor <;> linarith

/-- Expected entropy of the emission row averaged over the joint law. -/
def ambiguity (c : Channel) : ℝ :=
  (c.a / 2) * binaryH 1 + ((1-c.a)/2) * binaryH (1/2) +
  (c.b / 2) * binaryH (1/2) + ((1-c.b)/2) * binaryH 0

theorem ambiguity_identity (c : Channel) : ambiguity c = error c * h := by
  have half : binaryH (1/2) = h := by
    have e := kl_half (1/2)
    rw [kl_self] at e
    linarith
  rw [ambiguity, half, show binaryH 1 = 0 by simp [binaryH],
    show binaryH 0 = 0 by simp [binaryH], error, e0, e1]
  ring

/-- Outcome divergence plus expected observation ambiguity and information cost. -/
def cost (q t : ℝ) (c : Channel) : ℝ :=
  kl (forecast c) q + ambiguity c + t * info c

/-- A blind channel plays action zero with probability r in either state. -/
def blind (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) : Channel :=
  ⟨r, r, hr, hr', hr, hr'⟩

theorem blind_info {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) : info (blind r hr hr') = 0 := by
  have hp : p (blind r hr hr') = r := by
    simp [p, blind]
  rw [info,hp]
  simp [blind,term]

theorem blind_cost {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (q t : ℝ) :
    cost q t (blind r hr hr') = kl (1/4 + r/2) q + h/2 := by
  have hp : p (blind r hr hr') = r := by
    change (r + r) / 2 = r
    ring
  rw [cost, forecast_identity, hp, ambiguity_identity, blind_info]
  simp only [error, e0, e1, blind]
  ring

/-- Projection of a preference probability onto the attainable forecast interval. -/
def best (q : ℝ) : ℝ := if q < 1/4 then 1/4 else if 3/4 < q then 3/4 else q

theorem best_bounds (q : ℝ) : 1/4 ≤ best q ∧ best q ≤ 3/4 := by
  unfold best
  split
  · norm_num
  · split
    · norm_num
    · constructor <;> linarith

theorem three_point {y q : ℝ} (hy : 0 < y) (hy' : y < 1)
    (hq : 0 < q) (hq' : q < 1) (x : ℝ) :
    kl x q - kl y q = kl x y +
      (x-y) * ((log y - log q) - (log (1-y) - log (1-q))) := by
  simp only [kl, term_split hy, term_split (sub_pos.mpr hy'), term_split hq,
    term_split (sub_pos.mpr hq')]
  ring

/-- A sharper form of nearest-point optimality. -/
theorem projection_bound {x q : ℝ} (hx : 1/4 ≤ x) (hx' : x ≤ 3/4)
    (hq : 0 < q) (hq' : q < 1) :
    kl x (best q) ≤ kl x q - kl (best q) q := by
  obtain ⟨u,v⟩ := best_bounds q
  rw [three_point (by linarith : 0 < best q) (by linarith : best q < 1) hq hq' x]
  apply le_add_of_nonneg_right
  unfold best
  split
  next hlo =>
    apply mul_nonneg (sub_nonneg.mpr hx)
    exact sub_nonneg.mpr (le_trans
      (sub_nonpos.mpr (log_le_log (by norm_num) (by linarith)))
      (sub_nonneg.mpr (log_le_log hq hlo.le)))
  next hge =>
    split
    next hhi =>
      apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx')
      exact sub_nonpos.mpr (le_trans
        (sub_nonpos.mpr (log_le_log (by norm_num) hhi.le))
        (sub_nonneg.mpr (log_le_log (sub_pos.mpr hq') (by linarith))))
    next hle => simp

theorem projection_optimal {x q : ℝ} (hx : 1/4 ≤ x) (hx' : x ≤ 3/4)
    (hq : 0 < q) (hq' : q < 1) :
    kl (best q) q ≤ kl x q ∧ (kl x q = kl (best q) q ↔ x = best q) := by
  obtain ⟨u,v⟩ := best_bounds q
  have a : 0 ≤ x := by linarith
  have b : x ≤ 1 := by linarith
  have c : 0 < best q := by linarith
  have d : best q < 1 := by linarith
  have hproj := projection_bound hx hx' hq hq'
  have hpos := kl_nonneg a b c d
  constructor
  · linarith only [hpos,hproj]
  constructor
  · intro he
    apply (kl_zero_iff a b c d).mp
    linarith only [hpos,hproj,he]
  · intro he
    rw [he]

def benchmark (q : ℝ) : ℝ := kl (best q) q + h / 2

theorem blind_benchmark {q : ℝ} (hq : 0 < q) (hq' : q < 1) (t : ℝ) :
    (∀ (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1),
      benchmark q ≤ cost q t (blind r hr hr')) ∧
    (∃ (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1),
      cost q t (blind r hr hr') = benchmark q) := by
  constructor
  · intro r hr hr'
    rw [benchmark, blind_cost]
    exact add_le_add_left (projection_optimal
      (by linarith : 1/4 ≤ 1/4 + r/2) (by linarith) hq hq').1 _
  · obtain ⟨a,b⟩ := best_bounds q
    refine ⟨2 * best q - 1/2, by linarith, by linarith, ?_⟩
    rw [blind_cost, benchmark, show 1/4 + (2 * best q - 1/2) / 2 = best q by ring]

def gap (q : ℝ) (c : Channel) : ℝ := kl (forecast c) q - kl (best q) q
def gain (q t : ℝ) (c : Channel) : ℝ := benchmark q - cost q t c

theorem gap_bounds {q : ℝ} (hq : 0 < q) (hq' : q < 1) (c : Channel) :
    0 ≤ gap q c ∧ (gap q c = 0 ↔ forecast c = best q) := by
  obtain ⟨u,v⟩ := forecast_bounds c
  obtain ⟨m,n⟩ := projection_optimal u v hq hq'
  exact ⟨sub_nonneg.mpr m, sub_eq_zero.trans n⟩

/-- Exact priced improvement over the best randomized blind action. -/
theorem sensor_identity {t : ℝ} (ht : 0 < t) (q : ℝ) (c : Channel) :
    gain q t c = value t - t * condKL t c - gap q c := by
  rw [gain, benchmark, cost, ambiguity_identity, gap, ← channel_identity ht]
  ring

theorem sensor_bound {q t : ℝ} (hq : 0 < q) (hq' : q < 1) (ht : 0 < t) (c : Channel) :
    gain q t c ≤ value t ∧
    (gain q t c = value t ↔ condKL t c = 0 ∧ forecast c = best q) := by
  obtain ⟨hg, hg0⟩ := gap_bounds hq hq' c
  have hv := mul_nonneg ht.le (condKL_nonneg t c)
  rw [sensor_identity ht, ← hg0]
  constructor
  · linarith only [hg,hv]
  constructor
  · intro he
    have hz : t * condKL t c = 0 := by linarith only [hg,hv,he]
    exact ⟨(mul_eq_zero.mp hz).resolve_left ht.ne', by linarith only [hg,hv,he]⟩
  · rintro ⟨ha,hb⟩
    simp [ha,hb]

theorem w_lt_half {t : ℝ} (ht : 0 < t) : w t < 1/2 := by
  have hp : 1 < exp (h/t) := one_lt_exp_iff.mpr
    (div_pos (log_pos (by norm_num : (1:ℝ) < 2)) ht)
  rw [w, div_lt_iff₀ (by linarith : 0 < 1 + exp (h/t))]
  linarith

theorem value_pos {t : ℝ} (ht : 0 < t) : 0 < value t := by
  have hh := kl_half (1/2)
  rw [kl_self] at hh
  have hrow : rowGain t (1/2) = 0 := by
    rw [rowGain, ← hh]
    ring
  obtain ⟨u,v⟩ := row_bound ht (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [← hrow]
  exact lt_of_le_of_ne u (fun he => (w_lt_half ht).ne' (v.mp he))

/-- The fair source forces balanced actions whenever all supported error rows match. -/
theorem condKL_match {t : ℝ} (ht : 0 < t) (c : Channel) :
    condKL t c = 0 ↔ c.a = 1 - w t ∧ c.b = w t := by
  rw [condKL_zero_iff]
  constructor
  · rintro ⟨ha,hb⟩
    obtain ⟨⟨_, u⟩, ⟨_, v⟩⟩ := rows c
    have u' : e0 c = p c * w t := by
      rw [← u]
      rcases ha with hu | hu
      · simp [hu]
      · rw [hu]
    have v' : e1 c = (1-p c) * w t := by
      rw [← v]
      rcases hb with hv | hv
      · rw [hv, zero_mul, zero_mul]
      · rw [hv]
    have hf : p c - e0 c + e1 c = 1/2 := by unfold p e0 e1; ring
    rw [u',v'] at hf
    have hz : (2*p c - 1) * (1-2*w t) = 0 := by linarith only [hf]
    have hu : 1-2*w t ≠ 0 := by linarith [w_lt_half ht]
    have ph : p c = 1/2 := by linarith only [(mul_eq_zero.mp hz).resolve_right hu]
    rw [ph, e0] at u'
    rw [ph, e1] at v'
    exact ⟨by linarith only [v'], by linarith only [u']⟩
  · rintro ⟨ha,hb⟩
    have ph : p c = 1/2 := by rw [p,ha,hb]; ring
    refine ⟨Or.inr ?_, Or.inr ?_⟩
    · rw [x0, e0, hb, ph]
      ring
    · rw [x1, e1, ha, ph]
      ring

theorem best_half (q : ℝ) : best q = 1/2 ↔ q = 1/2 := by
  unfold best
  split
  · constructor <;> intro <;> linarith
  · split
    · constructor <;> intro <;> linarith
    · rfl

/-- Equality is possible only at neutral preference and the symmetric noisy channel. -/
theorem sharp {q t : ℝ} (hq : 0 < q) (hq' : q < 1) (ht : 0 < t) (c : Channel) :
    gain q t c = value t ↔ q = 1/2 ∧ c.a = 1 - w t ∧ c.b = w t := by
  rw [(sensor_bound hq hq' ht c).2, condKL_match ht]
  constructor
  · rintro ⟨⟨ha,hb⟩,he⟩
    refine ⟨(best_half q).mp ?_,ha,hb⟩
    rw [← he, forecast_identity, p, ha, hb]
    ring
  · rintro ⟨hq0,ha,hb⟩
    refine ⟨⟨ha,hb⟩, ?_⟩
    rw [forecast_identity, p, ha, hb, (best_half q).mpr hq0]
    ring

def symmetric (t : ℝ) : Channel :=
  ⟨1 - w t, w t, sub_nonneg.mpr (w_bounds t).2.le,
    sub_le_self _ (w_bounds t).1.le, (w_bounds t).1.le, (w_bounds t).2.le⟩

theorem symmetric_gain {t : ℝ} (ht : 0 < t) :
    gain (1/2) t (symmetric t) = value t :=
  (sharp (by norm_num) (by norm_num) ht _).mpr ⟨rfl, rfl, rfl⟩

theorem neutral_optimum {t : ℝ} (ht : 0 < t) (c : Channel) :
    cost (1/2) t (symmetric t) ≤ cost (1/2) t c ∧
    (cost (1/2) t c = cost (1/2) t (symmetric t) ↔ c = symmetric t) := by
  have he := symmetric_gain ht
  have hu := (sensor_bound (by norm_num : (0:ℝ) < 1/2) (by norm_num) ht c).1
  unfold gain at he hu
  constructor
  · linarith only [he,hu]
  constructor
  · intro hcost
    have hv : gain (1/2) t c = value t := by unfold gain; rw [hcost]; exact he
    obtain ⟨_,ha,hb⟩ := (sharp (by norm_num) (by norm_num) ht c).mp hv
    cases c with
    | mk a b _ _ _ _ =>
      change a = _ at ha
      change b = _ at hb
      subst a
      subst b
      rfl
  · intro hc
    rw [hc]

/-- Preference mass of outcome zero for finite logits (v,0). -/
def preference (v : ℝ) : ℝ := exp v / (1 + exp v)

theorem preference_bounds (v : ℝ) : 0 < preference v ∧ preference v < 1 := by
  unfold preference
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

theorem preference_half (v : ℝ) : preference v = 1/2 ↔ v = 0 := by
  rw [preference, div_eq_iff (by positivity : 1 + exp v ≠ 0)]
  constructor
  · intro he
    apply exp_injective
    rw [exp_zero]
    linarith only [he]
  · intro hv
    rw [hv,exp_zero]
    norm_num

theorem priced_sensor (v : ℝ) {t : ℝ} (ht : 0 < t) (c : Channel) :
    gain (preference v) t c = value t - t * condKL t c - gap (preference v) c ∧
    0 ≤ condKL t c ∧ 0 ≤ gap (preference v) c ∧
    gain (preference v) t c ≤ value t ∧
    (gain (preference v) t c = value t ↔ v = 0 ∧ c.a = 1-w t ∧ c.b = w t) := by
  obtain ⟨u,v'⟩ := preference_bounds v
  refine ⟨sensor_identity ht _ c, condKL_nonneg t c, (gap_bounds u v' c).1,
    (sensor_bound u v' ht c).1, ?_⟩
  rw [sharp u v' ht, preference_half]

end
end InformationPrice
