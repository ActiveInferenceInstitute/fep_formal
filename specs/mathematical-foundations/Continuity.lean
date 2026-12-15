import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite observation experiments. Time in the filter counts observations. -/
open Matrix
open scoped Matrix
noncomputable section
namespace Observation
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
variable (P : Matrix X X ℝ) (H : Matrix Y X ℝ) (R : Matrix Y Y ℝ)

def innovation := H * P * Hᵀ + R

def joseph (K : Matrix X Y ℝ) :=
  (1 - K * H) * P * (1 - K * H)ᵀ + K * R * Kᵀ

theorem expand (K : Matrix X Y ℝ) :
    joseph P H R K =
      P - K * H * P - P * Hᵀ * Kᵀ + K * innovation P H R * Kᵀ := by
  simp only [joseph, innovation, transpose_sub, transpose_one, transpose_mul,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  abel

/-- The normal equations alone suffice, even without an invertible innovation matrix. -/
theorem reduction (K : Matrix X Y ℝ) (gain : K * innovation P H R = P * Hᵀ) :
    joseph P H R K = P - K * H * P := by
  rw [expand, gain]
  abel

/-- The excess error covariance for a competing gain is a congruence. -/
theorem excess (K L : Matrix X Y ℝ) (symP : Pᵀ = P) (symR : Rᵀ = R)
    (gain : K * innovation P H R = P * Hᵀ) :
    joseph P H R L - joseph P H R K = (L - K) * innovation P H R * (L - K)ᵀ := by
  have mirror : innovation P H R * Kᵀ = H * P := by
    have a := congrArg Matrix.transpose gain
    simpa only [innovation, transpose_mul, transpose_add, transpose_transpose, symP, symR,
      Matrix.mul_assoc] using a
  have cross : K * H * P = P * Hᵀ * Kᵀ := by
    rw [Matrix.mul_assoc K, ← mirror, ← Matrix.mul_assoc, gain]
  rw [expand, reduction P H R K gain, transpose_sub, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.sub_mul, gain, Matrix.mul_assoc L _ Kᵀ, mirror, ← Matrix.mul_assoc, cross]
  abel

theorem minimal (K L : Matrix X Y ℝ) (symP : Pᵀ = P) (symR : Rᵀ = R)
    (gain : K * innovation P H R = P * Hᵀ) (pos : (innovation P H R).PosSemidef) :
    (joseph P H R L - joseph P H R K).PosSemidef := by
  rw [excess P H R K L symP symR gain]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    pos.mul_mul_conjTranspose_same (L - K)
end Observation

namespace Directed
/-- For one realized path, x and y are marginal prefix masses and j is the joint prefix mass.
    At stage t the joint prefix extends first with the next state (mass b t) and then the report.
    The reverse term uses the earlier reports only. -/
def back (x j b : ℕ → ℝ) (t : ℕ) :=
  Real.log ((b t / j t) / (x (t+1) / x t))

def sense (y j b : ℕ → ℝ) (t : ℕ) :=
  Real.log ((j (t+1) / b t) / (y (t+1) / y t))

def information (x y j : ℕ → ℝ) (t : ℕ) :=
  Real.log (j t / (x t * y t))

theorem split (x y j b : ℕ → ℝ) (N : ℕ)
    (initial : j 0 = x 0 * y 0)
    (positive : ∀ t ≤ N, 0 < x t ∧ 0 < y t ∧ 0 < j t)
    (bridge : ∀ t < N, 0 < b t) :
    information x y j N =
      (∑ t ∈ Finset.range N, sense y j b t) + ∑ t ∈ Finset.range N, back x j b t := by
  have zero : information x y j 0 = 0 := by
    have h := (positive 0 (Nat.zero_le N)).2.2
    rw [information, ← initial, div_self h.ne', Real.log_one]
  rw [← Finset.sum_add_distrib, ← sub_zero (information x y j N), ← zero,
    ← Finset.sum_range_sub]
  apply Finset.sum_congr rfl
  intro t ht
  have h := Finset.mem_range.mp ht
  obtain ⟨x0, y0, j0⟩ := positive t h.le
  obtain ⟨x1, y1, j1⟩ := positive (t+1) h
  have bt := bridge t h
  unfold information sense back
  rw [Real.log_div j1.ne' (mul_pos x1 y1).ne', Real.log_mul x1.ne' y1.ne',
      Real.log_div j0.ne' (mul_pos x0 y0).ne', Real.log_mul x0.ne' y0.ne',
      Real.log_div (div_pos j1 bt).ne' (div_pos y1 y0).ne',
      Real.log_div (div_pos bt j0).ne' (div_pos x1 x0).ne',
      Real.log_div j1.ne' bt.ne', Real.log_div y1.ne' y0.ne',
      Real.log_div bt.ne' j0.ne', Real.log_div x1.ne' x0.ne']
  ring
end Directed
#print axioms Observation.minimal
#print axioms Directed.split

namespace Robustness
variable {I : Type*} [Fintype I]

def tv (p q : I → ℝ) := (∑ i, |q i - p i|) / 2

def delta (p q f : I → ℝ) := ∑ i, f i * (q i - p i)

def negEntropy (p : I → ℝ) := ∑ i, p i * Real.log (p i)

/-- Centering the test function saves a factor of two and removes common shifts. -/
theorem oscillation (p q f : I → ℝ) (a b : ℝ)
    (mass : ∑ i, p i = ∑ i, q i) (bounds : ∀ i, a ≤ f i ∧ f i ≤ b) :
    |delta p q f| ≤ (b - a) * tv p q := by
  let c := (a + b) / 2
  have center : delta p q f = ∑ i, (f i - c) * (q i - p i) := by
    simp only [delta, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, mass]
    ring
  rw [center]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, (b - a) / 2 * |q i - p i| := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      obtain ⟨l,u⟩ := bounds i
      dsimp [c]
      apply abs_le.mpr
      constructor <;> linarith
    _ = _ := by rw [← Finset.mul_sum, tv]; ring

theorem tangent (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    y * Real.log y - x * Real.log x ≤ (1 + Real.log y) * (y - x) := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [Real.log_div hy.ne' hx.ne', mul_sub, mul_sub, mul_div_cancel₀ _ hx.ne'] at h
  linarith

theorem entropyUpper (p q : I → ℝ) (m M : ℝ) (hm : 0 < m)
    (mass : ∑ i, p i = ∑ i, q i) (pos : ∀ i, 0 < p i)
    (bounds : ∀ i, m ≤ q i ∧ q i ≤ M) :
    negEntropy q - negEntropy p ≤ (Real.log M - Real.log m) * tv p q := by
  let f := fun i => 1 + Real.log (q i)
  have limits : ∀ i, 1 + Real.log m ≤ f i ∧ f i ≤ 1 + Real.log M := by
    intro i
    obtain ⟨l,u⟩ := bounds i
    exact ⟨add_le_add_right (Real.log_le_log hm l) 1,
      add_le_add_right (Real.log_le_log (hm.trans_le l) u) 1⟩
  have h := oscillation p q f _ _ mass limits
  rw [add_sub_add_left_eq_sub] at h
  refine le_trans ?_ ((le_abs_self _).trans h)
  rw [negEntropy, negEntropy, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => tangent _ _ (pos i) (hm.trans_le (bounds i).1)

/-- Both distributions stay in the same positive box. No first-order approximation. -/
theorem entropyBound (p q : I → ℝ) (m M : ℝ) (hm : 0 < m)
    (mass : ∑ i, p i = ∑ i, q i)
    (bp : ∀ i, m ≤ p i ∧ p i ≤ M) (bq : ∀ i, m ≤ q i ∧ q i ≤ M) :
    |negEntropy q - negEntropy p| ≤ (Real.log M - Real.log m) * tv p q := by
  have up := entropyUpper p q m M hm mass (fun i => hm.trans_le (bp i).1) bq
  have down := entropyUpper q p m M hm mass.symm (fun i => hm.trans_le (bq i).1) bp
  have swap : tv q p = tv p q := by simp only [tv, abs_sub_comm]
  rw [swap] at down
  exact abs_le.mpr ⟨by linarith,up⟩
end Robustness
#print axioms Robustness.entropyBound

namespace Robustness
variable {I J : Type*} [Fintype I] [Fintype J]

/-- One-step risk plus ambiguity, omitting the shared log partition function.
    Here y is the outcome law, x is the predicted state law, a is the vector
    of likelihood row entropies and d is a shared vector of preference logits. -/
def cost (y : I → ℝ) (x a : J → ℝ) (d : I → ℝ) :=
  negEntropy y + (∑ j, a j * x j) - ∑ i, d i * y i

/-- Two actions, possibly different ambiguity vectors. The logit change from
    uniform preferences incurs one oscillation penalty on the *new* forecast gap. -/
theorem joint (p q u v d : I → ℝ) (x x' z z' a b : J → ℝ)
    (m M l h c e : ℝ) (pos : 0 < m)
    (mp : ∑ i, p i = ∑ i, q i) (mu : ∑ i, u i = ∑ i, v i)
    (mq : ∑ i, q i = ∑ i, v i)
    (mx : ∑ j, x j = ∑ j, x' j) (mz : ∑ j, z j = ∑ j, z' j)
    (bp : ∀ i, m ≤ p i ∧ p i ≤ M) (bq : ∀ i, m ≤ q i ∧ q i ≤ M)
    (bu : ∀ i, m ≤ u i ∧ u i ≤ M) (bv : ∀ i, m ≤ v i ∧ v i ≤ M)
    (ba : ∀ j, l ≤ a j ∧ a j ≤ h) (bb : ∀ j, l ≤ b j ∧ b j ≤ h)
    (bd : ∀ i, c ≤ d i ∧ d i ≤ e) :
    |(cost q x' a d - cost v z' b d) - (cost p x a 0 - cost u z b 0)| ≤
      (Real.log M - Real.log m) * (tv p q + tv u v) +
      (h - l) * (tv x x' + tv z z') + (e - c) * tv q v := by
  have decomp :
      (cost q x' a d - cost v z' b d) - (cost p x a 0 - cost u z b 0) =
      (negEntropy q - negEntropy p) - (negEntropy v - negEntropy u) +
      (delta x x' a - delta z z' b) + delta q v d := by
    simp only [cost, delta, mul_sub, Finset.sum_sub_distrib, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero]
    ring
  rw [decomp, mul_add, mul_add (h - l)]
  refine (abs_add_le _ _).trans (add_le_add ?_ (oscillation q v d c e mq bd))
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (abs_sub _ _).trans (add_le_add (entropyBound p q m M pos mp bp bq)
      (entropyBound u v m M pos mu bu bv))
  · exact (abs_sub _ _).trans (add_le_add (oscillation x x' a l h mx ba)
      (oscillation z z' b l h mz bb))
end Robustness
#print axioms Robustness.joint

namespace Filtering
variable {S : Type*} [Fintype S]

/-- A row of weights at time t comprises the transition selected by the
    realized control and the likelihood of the realized observation. -/
def extend (w : S → S → ℝ) (x : S → ℝ) (j : S) := ∑ i, x i * w i j

def mass (x : S → ℝ) := ∑ i, x i

def normalized (x : S → ℝ) (j : S) := x j / mass x

def forward (w : ℕ → S → S → ℝ) (p : S → ℝ) : ℕ → S → ℝ
  | 0 => p
  | t+1 => extend (w t) (forward w p t)

def recursive (w : ℕ → S → S → ℝ) (p : S → ℝ) : ℕ → S → ℝ
  | 0 => p
  | t+1 => normalized (extend (w t) (recursive w p t))

/-- Normalizing at each observed prefix or just once at the end gives the same
    vector. The same realized sequence of weights is used on both sides. -/
theorem agree (w : ℕ → S → S → ℝ) (p : S → ℝ) (N : ℕ)
    (unit : mass p = 1) (support : ∀ t ≤ N, 0 < mass (forward w p t)) :
    recursive w p N = normalized (forward w p N) := by
  induction N with
  | zero =>
    funext j
    simp [recursive, forward, normalized, unit]
  | succ n ih =>
    have live := (support n (Nat.le_succ _)).ne'
    have scale (j : S) :
        extend (w n) (normalized (forward w p n)) j =
        extend (w n) (forward w p n) j / mass (forward w p n) := by
      simp only [extend, normalized, div_eq_mul_inv, Finset.sum_mul, mul_right_comm]
    rw [recursive, forward, ih (fun t ht => support t (ht.trans (Nat.le_succ _)))]
    funext j
    rw [normalized, normalized, scale]
    have total : mass (extend (w n) (normalized (forward w p n))) =
        mass (extend (w n) (forward w p n)) / mass (forward w p n) := by
      unfold mass
      rw [div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ => by rw [scale, div_eq_mul_inv, mass])
    rw [total, div_div_div_cancel_right₀ live]
end Filtering
#print axioms Filtering.agree

namespace Robustness
variable {I J : Type*} [Fintype I] [Fintype J]

/-- A two-level common score attains either direction of the oscillation bound. -/
theorem attain (p q : I → ℝ) (r : ℝ) (mass : ∑ i, p i = ∑ i, q i) :
    ∃ d : I → ℝ, (∀ i, 0 ≤ d i ∧ d i ≤ |r|) ∧ delta p q d = r * tv p q := by
  let d := fun i => if p i ≤ q i then (|r| + r) / 2 else (|r| - r) / 2
  refine ⟨d, ?_, ?_⟩
  · intro i
    dsimp [d]
    split <;> constructor <;> linarith [le_abs_self r, neg_le_abs r]
  have point : ∀ i, d i * (q i - p i) =
      |r| / 2 * (q i - p i) + r / 2 * |q i - p i| := by
    intro i
    dsimp [d]
    split
    · next h => rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring
    · next h => rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]; ring
  simp only [delta, point, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, mass, tv]
  ring

/-- Shift a baseline gap by any value within the bound, including zero distance. -/
theorem shiftRange (p q : I → ℝ) (L g t : ℝ) (budget : 0 ≤ L)
    (mass : ∑ i, p i = ∑ i, q i) :
    (∃ d : I → ℝ, (∀ i, 0 ≤ d i ∧ d i ≤ L) ∧ g + delta p q d = t) ↔
      |t - g| ≤ L * tv p q := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    simpa using oscillation p q d 0 L mass hd
  · intro h
    by_cases H : 0 < tv p q
    · obtain ⟨d, hd, eq⟩ := attain p q ((t - g) / tv p q) mass
      have bound : |(t - g) / tv p q| ≤ L := by
        rw [abs_div, abs_of_pos H]
        exact (div_le_iff₀ H).mpr h
      refine ⟨d, fun i => ⟨(hd i).1, (hd i).2.trans bound⟩, ?_⟩
      rw [eq, div_mul_cancel₀ _ H.ne']
      ring
    · have zero := abs_nonpos_iff.mp (h.trans (mul_nonpos_of_nonneg_of_nonpos budget (le_of_not_gt H)))
      exact ⟨0, fun _ => ⟨le_rfl, budget⟩, by simp [delta, sub_eq_zero.mp zero]⟩

/-- At fixed forecasts and ambiguities, any common baseline logits are allowed. -/
theorem costRange (p q : I → ℝ) (x z a b : J → ℝ) (d₀ : I → ℝ) (L t : ℝ)
    (budget : 0 ≤ L) (mass : ∑ i, p i = ∑ i, q i) :
    (∃ d : I → ℝ, (∀ i, 0 ≤ d i ∧ d i ≤ L) ∧
      cost p x a (d₀ + d) - cost q z b (d₀ + d) = t) ↔
    |t - (cost p x a d₀ - cost q z b d₀)| ≤ L * tv p q := by
  have shift (d : I → ℝ) : cost p x a (d₀ + d) - cost q z b (d₀ + d) =
      (cost p x a d₀ - cost q z b d₀) + delta p q d := by
    simp only [cost, delta, Pi.add_apply, add_mul, mul_sub, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    ring
  simp_rw [shift]
  exact shiftRange p q L _ t budget mass

/-- Strict sign reversal is possible only past the tie boundary. -/
theorem reversal (p q : I → ℝ) (L g : ℝ) (budget : 0 ≤ L)
    (mass : ∑ i, p i = ∑ i, q i) (strict : g ≠ 0) :
    (∃ d : I → ℝ, (∀ i, 0 ≤ d i ∧ d i ≤ L) ∧ g * (g + delta p q d) < 0) ↔
      |g| < L * tv p q := by
  constructor
  · rintro ⟨d, hd, flip⟩
    have bound := oscillation p q d 0 L mass hd
    rw [sub_zero] at bound
    rcases mul_neg_iff.mp flip with ⟨pos,h⟩ | ⟨neg,h⟩
    · rw [abs_of_pos pos]
      linarith [neg_le_abs (delta p q d)]
    · rw [abs_of_neg neg]
      linarith [le_abs_self (delta p q d)]
  · intro h
    rcases lt_or_gt_of_ne strict with neg | pos
    · obtain ⟨d, hd, eq⟩ := attain p q L mass
      rw [abs_of_nonneg budget] at hd
      rw [abs_of_neg neg] at h
      exact ⟨d, hd, mul_neg_of_neg_of_pos neg (by linarith)⟩
    · obtain ⟨d, hd, eq⟩ := attain p q (-L) mass
      rw [abs_neg, abs_of_nonneg budget] at hd
      rw [abs_of_pos pos] at h
      exact ⟨d, hd, mul_neg_of_pos_of_neg pos (by linarith)⟩
end Robustness
#print axioms Robustness.costRange
#print axioms Robustness.reversal
