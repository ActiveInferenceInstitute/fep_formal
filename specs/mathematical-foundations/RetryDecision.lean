import FeedbackTesting
import RetryCounts

/-!
# Connecting the retry counts to the report sequence law

A test may use every report, including all misses. The count reduction
is proved for this model. Competing tests have access to the full record.
-/
namespace FEP.RetryDecision
open FEP.FeedbackPaths FEP.FeedbackLoop FEP.FeedbackTesting
  FEP.RetryCounts FEP.VariationalDuality Finset

noncomputable section

def bin (n : ℕ) (f : ℕ → ℕ → ℕ) := ∑ i ∈ range (n+1), n.choose i * f i (n-i)

theorem bin_step (n : ℕ) (f : ℕ → ℕ → ℕ) :
    bin (n+1) f = bin n (fun i j => f (i+1) j) + bin n (fun i j => f i (j+1)) := by
  have split : (∑ i ∈ range (n+1), n.choose (i+1) * f (i+1) (n-i)) =
      ∑ i ∈ range n, n.choose (i+1) * f (i+1) (n-(i+1)+1) := by
    rw [sum_range_succ]
    simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), zero_mul, add_zero]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [show n - i = n - (i+1) + 1 by omega]
  unfold bin
  rw [sum_range_succ' _ (n+1)]
  simp only [Nat.choose_succ_succ, Nat.succ_sub_succ_eq_sub, add_mul, sum_add_distrib,
    split, Nat.choose_zero_right, one_mul, tsub_zero]
  rw [sum_range_succ' (fun i => n.choose i * f i (n-i+1)) n]
  simp only [Nat.choose_zero_right, one_mul, tsub_zero, add_assoc]

def left (c : Bool) : ℕ := if c then 8 else 5
def right (c : Bool) : ℕ := if c then 2 else 5

def inner (c : Bool) (k : ℕ) (g : ℕ → ℕ) :=
  bin k fun j h => left c ^ j * right c ^ h * g j

def count (c : Bool) (n : ℕ) (f : ℕ → ℕ → ℕ) :=
  bin n fun k r => 30^r * inner c k (f k)

theorem inner_step (c : Bool) (k : ℕ) (g : ℕ → ℕ) :
    inner c (k+1) g = left c * inner c k (fun j => g (j+1)) + right c * inner c k g := by
  rw [inner, bin_step]
  unfold inner bin
  rw [mul_sum, mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intros <;> simp only [pow_succ] <;> ring

theorem count_step (c : Bool) (n : ℕ) (f : ℕ → ℕ → ℕ) :
    count c (n+1) f =
      30 * count c n f +
      left c * count c n (fun i j => f (i+1) (j+1)) +
      right c * count c n (fun i j => f (i+1) j) := by
  rw [count, bin_step]
  unfold count bin
  simp only [inner_step, pow_succ, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  ring

theorem fact_eq (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fact, ih, Nat.factorial_succ]

theorem through_eq (n : ℕ) (f : ℕ → ℕ) : through n f = ∑ i ∈ range (n+1), f i := by
  induction n with
  | zero => simp [through]
  | succ n ih =>
    change through n f + f (n+1) = _
    rw [ih, sum_range_succ _ (n+1)]

def x (k j : ℕ) := 8^j * 2^(k-j) * 5^15
def y (k : ℕ) := 5^k * 2^35
def mark (select : ℕ → ℕ → Bool) (k j : ℕ) := if select (x k j) (y k) then 1 else 0

theorem tally_eq (n : ℕ) (c : Bool) (select : ℕ → ℕ → Bool) :
    tally n c select = count c n (mark select) := by
  simp only [tally, through_eq, count, inner, bin]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  have he : copies n k j = n.choose k * k.choose j := by
    simp only [copies, fact_eq, Nat.choose_eq_factorial_div_factorial (Nat.le_of_lt_succ hk),
      Nat.choose_eq_factorial_div_factorial (Nat.le_of_lt_succ hj)]
  simp only [numerator, he, mark, x, y]
  by_cases hh : select (8^j * 2^(k-j) * 5^15) (5^k * 2^35) = true
  · simp only [hh, ↓reduceIte, mul_one]
    cases c
    · simp only [left, right, Bool.false_eq_true, ↓reduceIte]
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ hj)]
      ring
    · simp only [left, right, ↓reduceIte]
      ring
  · simp only [hh, Bool.false_eq_true, ↓reduceIte, mul_zero]

abbrev Episode := Tape (Option Bool) 2

def action (c : Bool) : FiniteLaw Bool where
  mass a := if a then right c / (10:ℝ) else left c / (10:ℝ)
  nonneg a := by split <;> positivity
  sum_one := by cases c <;> norm_num [Fintype.sum_bool, left, right]

def law (c : Bool) : FiniteLaw Episode :=
  observedRetry (action c) (action false) (1/2) (by norm_num)

def tag (z : Episode) : Option Bool := if z.1.isNone then z.2.1 else none

theorem law_mass (c : Bool) (a o : Option Bool) :
    law c (a, o, PUnit.unit) =
      (if a.isNone then (1/2 : ℝ) else 1/4) *
      (match o with
       | none => 1/2
       | some b => (if a.isNone then action c b else action false b)/2) := by
  rw [law, observedRetry, marginal _ _ (fun _ o => o.isNone) (fun _ _ _ => rfl)]
  let m := link Bool (1/2) (by norm_num)
  let v := retry (action c) (action false)
  change emitted m v 1 false a * (emitted m v 0 a.isNone o * (1:ℝ)) = _
  have he (i : ℕ) (u : Bool) (b : Option Bool) :
      emitted m v i u b = match b with
        | none => (1/2 : ℝ)
        | some x => (1/2 : ℝ) * v i u x := by
    change (logger (fun _ => 1/2) (fun _ => by norm_num)).predictive (v i u) b = _
    cases b with
    | none => rw [none_mass, missing, ← sum_mul, (v i u).sum_one]; norm_num
    | some x => exact some_mass _ _ _ _
  change emitted m v 1 false a * (emitted m v 0 a.isNone o * (1:ℝ)) = _
  rw [he, he]
  cases a with
  | none => cases o <;> simp [v, retry]; ring
  | some a => cases o <;> cases a <;> norm_num [v, retry, action, left, right]

theorem tag_mean (c : Bool) (f : Option Bool → ℝ) :
    expectation (law c) (fun z => f (tag z)) * 40 =
      30 * f none + left c * f (some false) + right c * f (some true) := by
  have hm (z : Episode) : law c z = law c (z.1, z.2.1, PUnit.unit) := by
    rcases z with ⟨a, o, ⟨⟩⟩
    rfl
  have hm' (z : Episode) := (hm z).trans (law_mass c _ _)
  simp only [expectation, hm']
  change (∑ z : Option Bool × (Option Bool × PUnit),
    ((if z.1.isNone then (1/2 : ℝ) else 1/4) *
      (match z.2.1 with
       | none => 1/2
       | some b => (if z.1.isNone then action c b else action false b)/2)) *
        f (if z.1.isNone then z.2.1 else none)) * 40 = _
  cases c <;>
    simp [Fintype.sum_prod_type, Fintype.sum_option, action, left, right] <;> ring

def num : Option Bool → ℕ
  | none => 1
  | some false => 8
  | some true => 2

def den : Option Bool → ℕ
  | none => 1
  | some _ => 5

theorem local_ratio (z : Episode) :
    den (tag z) * law true z = num (tag z) * law false z := by
  rcases z with ⟨a, o, u⟩
  cases u
  cases a with
  | none =>
    cases o with
    | none => simp [tag, den, num, law_mass]
    | some b => cases b <;> norm_num [tag, den, num, law_mass, action, left, right]
  | some a =>
    cases o <;> simp [tag, den, num, law_mass]

def addTag : Option Bool → ℕ → ℕ → ℕ × ℕ
  | none, i, j => (i, j)
  | some false, i, j => (i+1, j+1)
  | some true, i, j => (i+1, j)

def stats : (n : ℕ) → Tape Episode n → ℕ × ℕ
  | 0, _ => (0, 0)
  | n+1, z => addTag (tag z.1) (stats n z.2).1 (stats n z.2).2

def observe (n : ℕ) (f : ℕ → ℕ → ℕ) (z : Tape Episode n) : ℝ :=
  f (stats n z).1 (stats n z).2

theorem cons_mean (c : Bool) (n : ℕ) (f : ℕ → ℕ → ℕ) :
    expectation (sample (law c) (n+1)) (observe (n+1) f) =
      expectation (law c) (fun a =>
        expectation (sample (law c) n) (observe n (fun i j =>
          f (addTag (tag a) i j).1 (addTag (tag a) i j).2))) := by
  change (∑ z : Episode × Tape Episode n, law c z.1 *
    sample (law c) n z.2 * observe (n+1) f z) = _
  rw [Fintype.sum_prod_type]
  simp only [expectation, mul_sum, ← mul_assoc]
  rfl

/-- Reduction of any nonnegative integer-valued count statistic. The
outer sum chooses the retries. The inner sum assigns their commands. -/
theorem count_mean (c : Bool) (n : ℕ) (f : ℕ → ℕ → ℕ) :
    expectation (sample (law c) n) (observe n f) * 40^n = count c n f := by
  induction n generalizing f with
  | zero =>
    rw [show observe 0 f = (fun _ => (f 0 0:ℝ)) by rfl, FEP.AdaptiveValue.Dynamic.mean_const]
    simp [count, bin, inner]
  | succ n ih =>
    let g (v : Option Bool) := expectation (sample (law c) n)
      (observe n (fun i j => f (addTag v i j).1 (addTag v i j).2))
    rw [cons_mean, pow_succ', ← mul_assoc, tag_mean c g, count_step]
    simp only [g, addTag, mul_assoc, add_mul, ih, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

/-- Pointwise likelihood identity on the full reports. The statistic
is computed from reports alone, even on the uninformative branches. -/
theorem likelihood (n : ℕ) (z : Tape Episode n) :
    (stats n z).2 ≤ (stats n z).1 ∧
    (5:ℝ)^(stats n z).1 * sample (law true) n z =
    (8:ℝ)^(stats n z).2 * 2^((stats n z).1-(stats n z).2) * sample (law false) n z := by
  induction n with
  | zero => simp [sample, stats]
  | succ n ih =>
    obtain ⟨hj, he⟩ := ih z.2
    have joint := congrArg₂ (fun a b : ℝ => a*b) (local_ratio z.1) he
    have extend (c : Bool) : sample (law c) (n+1) z =
        law c z.1 * sample (law c) n z.2 := by rw [sample]; rfl
    rw [extend, extend]
    cases hh : tag z.1 with
    | none =>
      simp only [stats, hh, addTag]
      refine ⟨hj, ?_⟩
      simp only [hh, den, num, Nat.cast_one] at joint
      convert joint using 1 <;> ring
    | some a =>
      cases a <;> simp only [stats, hh, addTag] <;> refine ⟨by omega, ?_⟩
      · simp only [hh, den, num, Nat.cast_ofNat] at joint
        rw [Nat.succ_sub_succ_eq_sub, pow_succ, pow_succ]
        convert joint using 1 <;> ring
      · simp only [hh, den, num, Nat.cast_ofNat] at joint
        rw [Nat.succ_sub hj, pow_succ, pow_succ]
        convert joint using 1 <;> ring

def bet (n : ℕ) (z : Tape Episode n) : ℝ :=
  observe n (mark (fun a b => decide (b < a))) z +
  observe n (mark (fun a b => a == b)) z * ((coinTop n:ℝ) / coinBottom n)

theorem bet_unit (n : ℕ) (hv : valid n) (z : Tape Episode n) :
    0 ≤ bet n z ∧ bet n z ≤ 1 := by
  have hb : 0 < (coinBottom n:ℝ) := by
    exact_mod_cast lt_of_lt_of_le hv.2.2.1 hv.2.2.2.1
  have ht : (coinTop n:ℝ)/coinBottom n ≤ 1 := by
    rw [div_le_one hb]
    exact_mod_cast hv.2.2.2.1
  rcases lt_trichotomy (x (stats n z).1 (stats n z).2) (y (stats n z).1) with h|h|h
  · simp [bet, observe, mark, h.not_gt, h.ne]
  · simp [bet, observe, mark, h, ht, div_nonneg (Nat.cast_nonneg _) hb.le]
  · simp [bet, observe, mark, h, h.ne']

theorem cutoff (n : ℕ) :
    Threshold (sample (law true) n) (sample (law false) n) (bet n) (2^35/5^15) := by
  intro z
  let k := (stats n z).1
  let j := (stats n z).2
  let q := ((2:ℝ)^35 / 5^15) * sample (law false) n z
  have hq : 0 ≤ q := mul_nonneg (by positivity) (FiniteLaw.nonneg _ _)
  have hy : 0 < (y k:ℝ) := by unfold y; positivity
  have he : (y k:ℝ) * sample (law true) n z = (x k j:ℝ) * q := by
    unfold y x q
    push_cast
    rw [mul_right_comm, (likelihood n z).2]
    unfold k j
    ring
  constructor
  · intro h
    have hyx : y k < x k j := by
      by_contra! e
      exact (mul_lt_mul_of_pos_left h hy).not_ge
        (he.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast e) hq))
    simp [bet, observe, mark, k, j] at hyx ⊢
    simp [hyx, hyx.ne']
  · intro h
    have hxy : x k j < y k := by
      by_contra! e
      exact (mul_lt_mul_of_pos_left h hy).not_ge
        ((mul_le_mul_of_nonneg_right (by exact_mod_cast e) hq).trans_eq he.symm)
    simp [bet, observe, mark, k, j] at hxy ⊢
    simp [hxy.not_gt, hxy.ne]

/-- The executable integer expression evaluates an actual randomized
test on the uncompressed observation space. -/
theorem payoff (n : ℕ) (hv : valid n) (c : Bool) :
    expectation (sample (law c) n) (bet n) * denominator n = accepted n c := by
  have hb : 0 < (coinBottom n:ℝ) := by
    exact_mod_cast lt_of_lt_of_le hv.2.2.1 hv.2.2.2.1
  have ha : expectation (sample (law c) n)
      (observe n (mark (fun a b => decide (b < a)))) * 40^n = (above n c:ℝ) := by
    rw [above, tally_eq]
    exact count_mean c n _
  have ht : expectation (sample (law c) n)
      (observe n (mark (fun a b => a == b))) * 40^n = (tied n c:ℝ) := by
    rw [tied, tally_eq]
    exact count_mean c n _
  have ev : expectation (sample (law c) n) (bet n) =
      expectation (sample (law c) n) (observe n (mark (fun a b => decide (b < a)))) +
      expectation (sample (law c) n) (observe n (mark (fun a b => a == b))) *
        ((coinTop n:ℝ) / coinBottom n) := by
    simp only [bet, expectation, mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul]
  rw [ev, denominator, accepted]
  push_cast
  rw [← ha,← ht]
  field_simp

theorem at_size (n : ℕ) (hv : valid n) :
    expectation (sample (law false) n) (bet n) = 1/10 := by
  have hd : 0 < (denominator n:ℝ) := by exact_mod_cast hv.2.2.2.2.1
  have he : 10 * (accepted n false:ℝ) = denominator n := by exact_mod_cast hv.2.2.2.2.2
  apply mul_right_cancel₀ hd.ne'
  rw [payoff n hv false]
  linarith

/-- At any certified sample size, the exact power bound applies to all
randomized functions on the original reports. -/
theorem feasible_iff (n : ℕ) (hv : valid n) (β : ℝ) :
    Possible (law true) (law false) n (1/10) β ↔
      β * denominator n ≤ accepted n true := by
  have hd : 0 < (denominator n:ℝ) := by exact_mod_cast hv.2.2.2.2.1
  rw [← payoff n hv true, mul_le_mul_iff_left₀ hd]
  exact threshold_certificate _ _ (bet n) _ _ (by positivity)
    (bet_unit n hv) (cutoff n) (at_size n hv) β

/-- Known 80/20 versus fair retry, success probability 1/2, independent
two-report episodes. The decision may randomize even at a tied atom. -/
theorem exact_minimum (l : ℕ) :
    Possible (law true) (law false) l (1/10) (9/10) ↔ 64 ≤ l := by
  have limit (n : ℕ) (hv : valid n) :
      Possible (law true) (law false) n (1/10) (9/10) ↔
        9 * denominator n ≤ 10 * accepted n true := by
    rw [feasible_iff n hv]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0:ℝ) < 10), mul_comm _ (10:ℝ)]
    exact_mod_cast Iff.rfl
  constructor
  · intro h
    by_contra! hlt
    have bad := possible_mono _ _ _ _ (show l ≤ 63 by omega) h
    exact below.2.1.not_ge ((limit 63 below.1).mp bad)
  · intro h
    exact possible_mono _ _ _ _ h ((limit 64 above_target.1).mpr above_target.2.1)

/-- Certified rounding intervals for the optimal powers. The lower
endpoint is attainable and the upper endpoint is impossible. -/
theorem power_interval (n a b : ℕ) (hv : valid n)
    (hl : a * denominator n ≤ 10000000 * accepted n true)
    (hu : 10000000 * accepted n true < b * denominator n) :
    Possible (law true) (law false) n (1/10) (a/10000000) ∧
    ¬ Possible (law true) (law false) n (1/10) (b/10000000) := by
  rw [feasible_iff n hv, feasible_iff n hv, not_le]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_le_iff₀ (by norm_num : (0:ℝ) < 10000000),
    lt_div_iff₀ (by norm_num : (0:ℝ) < 10000000), mul_comm _ (10000000:ℝ)]
  exact_mod_cast And.intro hl hu

theorem power_63 :
    Possible (law true) (law false) 63 (1/10) (8965605/10000000) ∧
    ¬ Possible (law true) (law false) 63 (1/10) (8965615/10000000) :=
  power_interval 63 8965605 8965615 below.1 below.2.2.1 below.2.2.2

theorem power_64 :
    Possible (law true) (law false) 64 (1/10) (9003575/10000000) ∧
    ¬ Possible (law true) (law false) 64 (1/10) (9003585/10000000) :=
  power_interval 64 9003575 9003585 above_target.1 above_target.2.2.1 above_target.2.2.2

end
end FEP.RetryDecision
