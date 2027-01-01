module
public import FepSketches.inventory_control

@[expose] public section

/-!
# A binary quote move with proportional round-trip fees

Starting from zero inventory, open a signed quantity and close it after a
unit quote move in either direction. Each fill pays half the stated fee per
unit. The objective adds a quadratic exposure penalty to negative expected
profit. Quotes are exogenous and the penalty coefficient is fixed at one.
-/

namespace FEPComposed.MarketHedge

open FEP FEP.InventoryControl

noncomputable section

def loss (f x q : ℝ) : ℝ := q^2 + f * |q| - (2*x - 1) * q

def position (f x : ℝ) : ℝ :=
  (max 0 (2*x - 1 - f) - max 0 (-(2*x - 1) - f)) / 2

def net (f x : ℝ) : ℝ := loss f x (position f x)

/-- Each leg pays the same nonnegative fee per unit of absolute quantity. -/
def leg (f q mark : ℝ) (hf : 0 ≤ f) : Fill :=
  ⟨q, f/2, div_nonneg hf zero_le_two, mark⟩

def roundTrip (f q mark : ℝ) (hf : 0 ≤ f) : List Fill :=
  [leg f q mark hf, leg f (-q) mark hf]

theorem close_flat (f q cash entry mark : ℝ) (hf : 0 ≤ f) :
    (execute (execute ⟨cash, 0⟩ entry (leg f q mark hf)) mark (leg f (-q) mark hf)).units = 0 := by
  simp [execute, leg]

theorem total_fee (f q mark : ℝ) (hf : 0 ≤ f) :
    ((roundTrip f q mark hf).map charge).sum = f * |q| := by
  simp [roundTrip, charge, leg]
  ring

theorem round_trip_pnl (f q cash entry mark : ℝ) (hf : 0 ≤ f) :
    terminal ⟨cash, 0⟩ entry (roundTrip f q mark hf) - cash = pnl q f entry mark := by
  have h := pathwise_attribution ⟨cash, 0⟩ entry (roundTrip f q mark hf)
  rw [total_fee] at h
  simpa only [wealth, zero_mul, add_zero, roundTrip, exposure, leg, zero_add,
    sub_self, mul_zero, pnl] using h

def realized (f cash entry : ℝ) (hf : 0 ≤ f) (up : Bool) (q : ℝ) : ℝ :=
  q^2 - (terminal ⟨cash, 0⟩ entry
    (roundTrip f q (if up then entry + 1 else entry - 1) hf) - cash)

/-- The model's probability is the mass of the upward move. The inventory
account leaves no terminal exposure, including for short positions. -/
theorem expected_loss (p : FiniteLaw Bool) (f q cash entry : ℝ) (hf : 0 ≤ f) :
    AdaptiveValue.cost p (realized f cash entry hf) q = loss f (p true) q := by
  have hp : p false = 1 - p true := by
    have h := p.sum_one
    rw [Fintype.sum_bool] at h
    linarith
  simp only [AdaptiveValue.cost, Fintype.sum_bool, hp, realized, round_trip_pnl, pnl,
    Bool.false_eq_true, ite_false, ite_true, loss]
  ring

theorem long (f x : ℝ) (hf : 0 ≤ f) (h : f ≤ 2*x - 1) :
    position f x = (2*x - 1 - f)/2 := by
  rw [position, max_eq_right (by linarith), max_eq_left (by linarith), sub_zero]

theorem short (f x : ℝ) (hf : 0 ≤ f) (h : 2*x - 1 ≤ -f) :
    position f x = (2*x - 1 + f)/2 := by
  rw [position, max_eq_left (by linarith), max_eq_right (by linarith)]
  ring

theorem flat (f x : ℝ) (h : |2*x - 1| ≤ f) : position f x = 0 := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  rw [position, max_eq_left (by linarith), max_eq_left (by linarith), sub_self, zero_div]

theorem position_abs (f x : ℝ) (hf : 0 ≤ f) :
    |position f x| = max 0 (|2*x - 1| - f) / 2 := by
  rcases le_total f (2*x - 1) with hl | hl
  · rw [long f x hf hl, abs_of_nonneg (by linarith), abs_of_nonneg (hf.trans hl),
      max_eq_right (by linarith)]
  rcases le_total (2*x - 1) (-f) with hs | hs
  · rw [short f x hf hs, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
      max_eq_right (by linarith)]
    ring
  rw [flat f x (abs_le.mpr ⟨hs, hl⟩), abs_zero,
    max_eq_left (sub_nonpos.mpr (abs_le.mpr ⟨hs, hl⟩)), zero_div]

theorem no_trade (f x : ℝ) (hf : 0 ≤ f) : position f x = 0 ↔ |2*x - 1| ≤ f := by
  refine ⟨fun h ↦ ?_, flat f x⟩
  have hu := position_abs f x hf
  rw [h, abs_zero] at hu
  linarith only [hu, le_max_right 0 (|2*x - 1| - f)]

/-- At the optimum, the residual quote drift belongs to the fee interval
and supports the absolute-value cost at the chosen exposure. -/
theorem support (f x : ℝ) (hf : 0 ≤ f) :
    |2*x - 1 - 2*position f x| ≤ f ∧
    (2*x - 1 - 2*position f x) * position f x = f * |position f x| := by
  rcases le_total f (2*x - 1) with hl | hl
  · rw [long f x hf hl, show 2*x - 1 - 2*((2*x - 1 - f)/2) = f by ring,
      abs_of_nonneg hf, abs_of_nonneg (by linarith)]
    exact ⟨le_rfl, rfl⟩
  rcases le_total (2*x - 1) (-f) with hs | hs
  · rw [short f x hf hs, show 2*x - 1 - 2*((2*x - 1 + f)/2) = -f by ring,
      abs_neg, abs_of_nonneg hf, abs_of_nonpos (by linarith)]
    exact ⟨le_rfl, by ring⟩
  have h := abs_le.mpr ⟨hs, hl⟩
  simp [flat f x h, h]

theorem net_eq (f x : ℝ) (hf : 0 ≤ f) : net f x = -(position f x)^2 := by
  unfold net loss
  linarith only [(support f x hf).2]

theorem net_formula (f x : ℝ) (hf : 0 ≤ f) :
    net f x = -(max 0 (|2*x - 1| - f))^2 / 4 := by
  rw [net_eq f x hf, ← sq_abs, position_abs f x hf]
  ring

theorem net_zero (x : ℝ) : net 0 x = x*(1-x) - 1/4 := by
  rw [net_formula 0 x le_rfl, sub_zero, max_eq_right (abs_nonneg _), sq_abs]
  ring

theorem strong_gap (f x q : ℝ) (hf : 0 ≤ f) :
    (q - position f x)^2 ≤ loss f x q - net f x := by
  have h := mul_le_mul_of_nonneg_right (support f x hf).1 (abs_nonneg q)
  rw [← abs_mul] at h
  rw [net_eq f x hf, loss]
  linarith only [(le_abs_self _).trans h]

theorem minimum (f x q : ℝ) (hf : 0 ≤ f) : net f x ≤ loss f x q :=
  sub_nonneg.mp ((sq_nonneg _).trans (strong_gap f x q hf))

theorem unique (f x q : ℝ) (hf : 0 ≤ f) : loss f x q = net f x ↔ q = position f x := by
  refine ⟨fun h ↦ ?_, by rintro rfl; rfl⟩
  have hs := strong_gap f x q hf
  rw [h, sub_self] at hs
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hs (sq_nonneg _)))

theorem position_zero (x : ℝ) : position 0 x = x - 1/2 := by
  rcases le_total 0 (2*x - 1) with h | h
  · rw [long 0 x le_rfl h]
    ring
  rw [short 0 x le_rfl (by linarith)]
  ring

theorem position_bound (f x : ℝ) (hf : 0 ≤ f) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |position f x| ≤ 1/2 := by
  have h : |2*x - 1| ≤ 1 := abs_le.mpr (by constructor <;> linarith [hx.1, hx.2])
  rw [position_abs f x hf]
  exact div_le_div_of_nonneg_right (max_le zero_le_one (by linarith)) zero_le_two

theorem fee_blocks_trade (f x : ℝ) (hf : 1 ≤ f) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    position f x = 0 ∧ net f x = 0 := by
  have h := flat f x (abs_le.mpr (by constructor <;> linarith [hx.1, hx.2]))
  exact ⟨h, by simp [net, h, loss]⟩

theorem position_mono (f x y : ℝ) (hxy : x ≤ y) : position f x ≤ position f y := by
  unfold position
  apply div_le_div_of_nonneg_right _ zero_le_two
  exact sub_le_sub (max_le_max le_rfl (by linarith)) (max_le_max le_rfl (by linarith))

/-- The two losses share the fee term, so adding the optimality bounds
in opposite directions eliminates the absolute values. -/
theorem firm (f x y : ℝ) (hf : 0 ≤ f) :
    (position f x - position f y)^2 ≤ (x - y) * (position f x - position f y) := by
  have hx := strong_gap f x (position f y) hf
  have hy := strong_gap f y (position f x) hf
  unfold net loss at hx hy
  linarith only [hx, hy]

theorem position_lipschitz (f x y : ℝ) (hf : 0 ≤ f) :
    |position f x - position f y| ≤ |x - y| := by
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs, sq_abs]
  linarith only [firm f x y hf, sq_nonneg ((x - y) - (position f x - position f y))]

theorem net_lipschitz (f x y : ℝ) (hf : 0 ≤ f)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    |net f x - net f y| ≤ |x - y| := by
  have he : net f x - net f y =
      (position f x - position f y) * (-(position f x + position f y)) := by
    rw [net_eq f x hf, net_eq f y hf]
    ring
  rw [he, abs_mul, abs_neg]
  apply le_trans _ (position_lipschitz f x y hf)
  exact mul_le_of_le_one_right (abs_nonneg _) ((abs_add_le _ _).trans
    (by linarith only [position_bound f x hf hx, position_bound f y hf hy]))

/-- The optimal loss is concave in the up probability, since each fixed
exposure has an affine expected loss. -/
theorem concave (f x y t : ℝ) (hf : 0 ≤ f) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (1-t) * net f x + t * net f y ≤ net f ((1-t)*x + t*y) := by
  let q := position f ((1-t)*x + t*y)
  apply (add_le_add (mul_le_mul_of_nonneg_left (minimum f x q hf) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (minimum f y q hf) ht.1)).trans_eq
  change _ = loss f ((1-t)*x + t*y) q
  unfold loss
  ring

/-- A forecast error costs at most its square, even when it changes the
decision between a short position, a flat account and a long position. -/
theorem forecast_gap (f x y : ℝ) (hf : 0 ≤ f) :
    loss f x (position f y) - net f x ≤ (x - y)^2 := by
  have h := strong_gap f y (position f x) hf
  unfold net loss at h ⊢
  linarith only [h, sq_nonneg ((x - y) - (position f x - position f y))]

theorem free_gap (x y : ℝ) : loss 0 x (position 0 y) - net 0 x = (x - y)^2 := by
  rw [position_zero, net_zero, loss, zero_mul]
  ring

theorem position_fee_antitone (f g x : ℝ) (hf : 0 ≤ f) (hfg : f ≤ g) :
    |position g x| ≤ |position f x| := by
  rw [position_abs f x hf, position_abs g x (hf.trans hfg)]
  exact div_le_div_of_nonneg_right (max_le_max le_rfl (by linarith)) zero_le_two

theorem position_fee_lipschitz (f g x : ℝ) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    |position f x - position g x| ≤ |f - g| / 2 := by
  have h : |position f x - position g x| = |(|position f x| - |position g x|)| := by
    rcases le_total (1/2) x with hx | hx
    · have hz : ∀ a : ℝ, 0 ≤ a → 0 ≤ position a x := by
        intro a ha
        have hm := position_mono a (1/2) x hx
        rwa [flat a (1/2) (by simpa using ha)] at hm
      rw [abs_of_nonneg (hz f hf), abs_of_nonneg (hz g hg)]
    have hz : ∀ a : ℝ, 0 ≤ a → position a x ≤ 0 := by
      intro a ha
      have hm := position_mono a x (1/2) hx
      rwa [flat a (1/2) (by simpa using ha)] at hm
    rw [abs_of_nonpos (hz f hf), abs_of_nonpos (hz g hg), neg_sub_neg, abs_sub_comm]
  rw [h, position_abs f x hf, position_abs g x hg, ← sub_div, abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply div_le_div_of_nonneg_right _ zero_le_two
  exact (abs_max_sub_max_le_max _ _ _ _).trans
    (by rw [sub_self, abs_zero, sub_sub_sub_cancel_left, abs_sub_comm g f,
      max_eq_right (abs_nonneg _)])

theorem net_fee_mono (f g x : ℝ) (hf : 0 ≤ f) (hfg : f ≤ g) : net f x ≤ net g x := by
  rw [net_eq f x hf, net_eq g x (hf.trans hfg), neg_le_neg_iff]
  exact sq_le_sq.mpr (position_fee_antitone f g x hf hfg)

/-- The old and new absolute quantities bound the cost of a fee change.
The bounds allow a complete exit at the higher price. -/
theorem fee_bounds (f g x : ℝ) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    (g - f) * |position g x| ≤ net g x - net f x ∧
    net g x - net f x ≤ (g - f) * |position f x| := by
  have h := minimum f x (position g x) hf
  have k := minimum g x (position f x) hg
  unfold net loss at h k ⊢
  constructor <;> linarith only [h, k]

theorem net_fee_lipschitz (f g x : ℝ) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hx : x ∈ Set.Icc (0:ℝ) 1) : |net f x - net g x| ≤ |f - g| / 2 := by
  have h (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : net a x - net b x ≤ |a - b| / 2 := by
    apply (fee_bounds b a x hb ha).2.trans
    apply (mul_le_mul (le_abs_self _) (position_bound b x hb hx) (abs_nonneg _)
      (abs_nonneg _)).trans_eq
    ring
  rw [abs_sub_le_iff]
  exact ⟨h f g hf hg, by rw [abs_sub_comm]; exact h g f hg hf⟩

end

end FEPComposed.MarketHedge
