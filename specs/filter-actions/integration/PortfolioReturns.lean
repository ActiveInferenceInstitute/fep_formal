import PortfolioPanel

/-!
# Simple return prediction on the frozen 2024 ECB panel

Use the same chronological overlapping triples and USD lag as PortfolioPanel.
A gross return z/y is an unreduced ratio of two positive quote integers.
The observed simple return and its forecast each subtract one. For a pair of
forecasts the squared observation cancels from the score difference, so only
group sizes and sums of gross returns enter the exact arithmetic.
-/

namespace FilterActions.PortfolioReturns

open FilterActions.PortfolioPanel

noncomputable section

structure Ratio where
  num : ℕ
  den : ℕ
  pos : 0 < den

def val (r : Ratio) : ℝ := r.num / (r.den : ℝ)

def whole (n : ℕ) : Ratio := ⟨n, 1, Nat.zero_lt_one⟩

def plus (x y : Ratio) : Ratio :=
  ⟨x.num * y.den + x.den * y.num, x.den * y.den, Nat.mul_pos x.pos y.pos⟩

def times (x y : Ratio) : Ratio :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.pos y.pos⟩

def total : List Ratio → Ratio
  | [] => whole 0
  | x :: xs => plus x (total xs)

def fit (xs : List Ratio) : Ratio :=
  times (total xs) ⟨1, max 1 xs.length, Nat.zero_lt_one.trans_le (le_max_left _ _)⟩

theorem den_pos (x : Ratio) : 0 < (x.den : ℝ) := by exact_mod_cast x.pos

theorem val_whole (n : ℕ) : val (whole n) = n := by simp [whole, val]

theorem val_plus (x y : Ratio) : val (plus x y) = val x + val y := by
  simp only [plus, val, Nat.cast_add, Nat.cast_mul]
  rw [div_add_div _ _ (den_pos x).ne' (den_pos y).ne']

theorem val_times (x y : Ratio) : val (times x y) = val x * val y := by
  simp only [times, val, Nat.cast_mul, div_mul_div_comm]

def simple (x : Ratio) : ℝ := val x - 1

theorem fit_eq (xs : List Ratio) (hx : 0 < xs.length) :
    simple (fit xs) = (xs.map simple).sum / xs.length := by
  have hsum (ys : List Ratio) : (ys.map simple).sum = val (total ys) - ys.length := by
    induction ys with
    | nil => simp [total, val_whole]
    | cons y ys ih =>
      simp only [List.map_cons, List.sum_cons, ih, simple, total, val_plus,
        List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
  rw [hsum, simple, fit, val_times]
  have hn : 0 < (xs.length : ℝ) := by exact_mod_cast hx
  simp only [val, max_eq_right (show 1 ≤ xs.length from hx), Nat.cast_one]
  field_simp

def rate (isUSD : Bool) (y : Quote) := if isUSD then y.2.1 else y.2.2

def gross (isUSD : Bool) (y z : Quote) : Ratio :=
  ⟨rate isUSD z, max 1 (rate isUSD y), Nat.zero_lt_one.trans_le (le_max_left _ _)⟩

theorem panel_positive (isUSD : Bool) :
    panel.all (fun y ↦ decide (0 < rate isUSD y)) = true := by
  cases isUSD <;> decide +kernel

theorem gross_eq (isUSD : Bool) (y z : Quote) (hy : y ∈ panel) :
    simple (gross isUSD y z) = rate isUSD z / (rate isUSD y : ℝ) - 1 := by
  have h : 1 ≤ rate isUSD y :=
    of_decide_eq_true (List.all_eq_true.mp (panel_positive isUSD) y hy)
  simp [simple, val, gross, max_eq_right h]

def rows (isUSD : Bool) : List Quote → List (Bool × Ratio)
  | x :: y :: z :: rest =>
    (decide (x.2.1 < y.2.1), gross isUSD y z) :: rows isUSD (y :: z :: rest)
  | _ => []

def branch (lag : Bool) (xs : List (Bool × Ratio)) : List Ratio :=
  (xs.filter (fun e ↦ e.1 == lag)).map Prod.snd

def training (isUSD : Bool) := (rows isUSD panel).take 160

def heldout (isUSD : Bool) := (rows isUSD panel).drop 160

def pooledFit (isUSD : Bool) := fit ((training isUSD).map Prod.snd)

def branchFit (isUSD lag : Bool) := fit (branch lag (training isUSD))

def pooled (isUSD : Bool) := simple (pooledFit isUSD)

def conditional (isUSD lag : Bool) := simple (branchFit isUSD lag)

theorem sizes (isUSD : Bool) :
    (training isUSD).length = 160 ∧
    (branch true (training isUSD)).length = 87 ∧
    (branch false (training isUSD)).length = 73 ∧
    (heldout isUSD).length = 94 ∧
    (branch true (heldout isUSD)).length = 43 ∧
    (branch false (heldout isUSD)).length = 51 := by
  cases isUSD <;> decide +kernel

theorem lag_alignment (isUSD : Bool) :
    (training isUSD).map Prod.fst = train.map Event.lag ∧
    (heldout isUSD).map Prod.fst = test.map Event.lag := by
  cases isUSD <;> decide +kernel

theorem pooled_eq (isUSD : Bool) :
    pooled isUSD = (((training isUSD).map Prod.snd).map simple).sum / 160 := by
  have hn := (sizes isUSD).1
  rw [pooled, pooledFit, fit_eq _ (by rw [List.length_map, hn]; decide),
    List.length_map, hn, Nat.cast_ofNat]

theorem conditional_eq (isUSD lag : Bool) :
    conditional isUSD lag =
      ((branch lag (training isUSD)).map simple).sum / (if lag then 87 else 73) := by
  have hn : (branch lag (training isUSD)).length = (if lag then 87 else 73) := by
    cases lag
    · exact (sizes isUSD).2.2.1
    · exact (sizes isUSD).2.1
  rw [conditional, branchFit, fit_eq _ (by rw [hn]; cases lag <;> decide), hn]
  cases lag <;> simp

def below (x y : Ratio) := x.num * y.den < y.num * x.den

instance (x y : Ratio) : Decidable (below x y) := by unfold below; infer_instance

theorem below_iff (x y : Ratio) : below x y ↔ val x < val y := by
  unfold below val
  rw [div_lt_div_iff₀ (den_pos x) (den_pos y)]
  norm_cast

def scaled (n : ℕ) : Ratio := ⟨n, 10^20, by decide⟩

def bracket (x y : Ratio) (n : ℕ) :=
  below (plus (scaled n) y) x ∧ below x (plus (scaled (n+1)) y)

instance (x y : Ratio) (n : ℕ) : Decidable (bracket x y n) := by
  unfold bracket
  infer_instance

theorem bracket_sound (x y : Ratio) (n : ℕ) (h : bracket x y n) :
    (n : ℝ) / 10^20 < val x - val y ∧ val x - val y < ((n : ℝ)+1) / 10^20 := by
  have hs (m : ℕ) : val (scaled m) = m / (10:ℝ)^20 := by norm_num [val, scaled]
  simp only [bracket, below_iff, val_plus, hs, Nat.cast_add, Nat.cast_one] at h
  exact ⟨lt_sub_iff_add_lt.mpr h.1, sub_lt_iff_lt_add.mpr h.2⟩

theorem usd_pooled :
    7536118573586737 / 10^20 < pooled true ∧
    pooled true < 7536118573586738 / 10^20 := by
  have h := bracket_sound (pooledFit true) (whole 1) 7536118573586737 (by decide +kernel)
  rw [val_whole, Nat.cast_one] at h
  unfold pooled simple
  constructor <;> linarith only [h.1, h.2]

theorem gbp_pooled :
    -8673939713716764 / 10^20 < pooled false ∧
    pooled false < -8673939713716763 / 10^20 := by
  have h := bracket_sound (whole 1) (pooledFit false) 8673939713716763 (by decide +kernel)
  rw [val_whole, Nat.cast_one] at h
  unfold pooled simple
  constructor <;> linarith only [h.1, h.2]

theorem usd_up :
    -20912477228164498 / 10^20 < conditional true true ∧
    conditional true true < -20912477228164497 / 10^20 := by
  have h := bracket_sound (whole 1) (branchFit true true) 20912477228164497 (by decide +kernel)
  rw [val_whole, Nat.cast_one] at h
  unfold conditional simple
  constructor <;> linarith only [h.1, h.2]

theorem gbp_up :
    -30121800338341199 / 10^20 < conditional false true ∧
    conditional false true < -30121800338341198 / 10^20 := by
  have h := bracket_sound (whole 1) (branchFit false true) 30121800338341198 (by decide +kernel)
  rw [val_whole, Nat.cast_one] at h
  unfold conditional simple
  constructor <;> linarith only [h.1, h.2]

theorem usd_other :
    41440609460605332 / 10^20 < conditional true false ∧
    conditional true false < 41440609460605333 / 10^20 := by
  have h := bracket_sound (branchFit true false) (whole 1) 41440609460605332 (by decide +kernel)
  rw [val_whole, Nat.cast_one] at h
  unfold conditional simple
  constructor <;> linarith only [h.1, h.2]

theorem gbp_other :
    16887209249876741 / 10^20 < conditional false false ∧
    conditional false false < 16887209249876742 / 10^20 := by
  have h := bracket_sound (branchFit false false) (whole 1) 16887209249876741 (by decide +kernel)
  rw [val_whole, Nat.cast_one] at h
  unfold conditional simple
  constructor <;> linarith only [h.1, h.2]

/-- The held-out score sums the squared simple-return forecast errors
for every target in chronological order. -/
def score (xs : List (Bool × Ratio)) (p : Bool → ℝ) :=
  (xs.map (fun e ↦ (p e.1 - simple e.2)^2)).sum

def sse (xs : List Ratio) (p : ℝ) := (xs.map (fun x ↦ (p - simple x)^2)).sum

theorem score_eq (xs : List (Bool × Ratio)) (p : Bool → ℝ) :
    score xs p = sse (branch true xs) (p true) + sse (branch false xs) (p false) := by
  unfold score sse branch
  induction xs with
  | nil => simp
  | cons e xs ih =>
    cases h : e.1 <;> simp [h, ih, add_assoc, add_left_comm]

/-- Two nonnegative terms suffice for each difference of sums of squares.
The first uses the squared forecast, the second uses the other forecast. -/
def moment (xs : List Ratio) (p q : Ratio) :=
  plus (times (whole xs.length) (times p p))
       (times (whole 2) (times q (total xs)))

theorem difference (xs : List Ratio) (p q : Ratio) :
    sse xs (simple p) - sse xs (simple q) =
      val (moment xs p q) - val (moment xs q p) := by
  simp only [sse, simple, moment, val_plus, val_times, val_whole, Nat.cast_ofNat]
  induction xs with
  | nil => simp [total, val_whole]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, total, val_plus, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    linarith only [ih]

def sides (isUSD : Bool) (p q : Bool → Ratio) :=
  plus (moment (branch true (heldout isUSD)) (p true) (q true))
       (moment (branch false (heldout isUSD)) (p false) (q false))

def left (isUSD : Bool) := sides isUSD (fun _ ↦ pooledFit isUSD) (branchFit isUSD)

def right (isUSD : Bool) := sides isUSD (branchFit isUSD) (fun _ ↦ pooledFit isUSD)

/-- Positive when fitting two means improved the held-out sum of squared errors. -/
def saved (isUSD : Bool) :=
  score (heldout isUSD) (fun _ ↦ pooled isUSD) -
  score (heldout isUSD) (conditional isUSD)

theorem saved_eq (isUSD : Bool) : saved isUSD = val (left isUSD) - val (right isUSD) := by
  simp only [saved, score_eq, pooled, conditional, left, right, sides, val_plus]
  linarith only [
    difference (branch true (heldout isUSD)) (pooledFit isUSD) (branchFit isUSD true),
    difference (branch false (heldout isUSD)) (pooledFit isUSD) (branchFit isUSD false)]

theorem usd_saved :
    -3748314815124710 / 10^20 < saved true ∧
    saved true < -3748314815124709 / 10^20 := by
  have h := bracket_sound (right true) (left true) 3748314815124709 (by decide +kernel)
  rw [saved_eq]
  constructor <;> linarith only [h.1, h.2]

theorem gbp_saved :
    390244040658691 / 10^20 < saved false ∧
    saved false < 390244040658692 / 10^20 := by
  have h := bracket_sound (left false) (right false) 390244040658691 (by decide +kernel)
  rw [saved_eq]
  constructor <;> linarith only [h.1, h.2]

theorem opposite_signs : saved true < 0 ∧ 0 < saved false := by
  have sign (x y : ℝ)
      (hx : -3748314815124710 / 10^20 < x ∧ x < -3748314815124709 / 10^20)
      (hy : 390244040658691 / 10^20 < y ∧ y < 390244040658692 / 10^20) :
      x < 0 ∧ 0 < y := by
    constructor <;> linarith
  exact sign (saved true) (saved false) usd_saved gbp_saved

end

end FilterActions.PortfolioReturns
