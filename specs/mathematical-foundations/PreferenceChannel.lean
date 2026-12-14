import FepSketches.finite_information

/-!
# The noisy parity channel

A fair hidden bit X selects a law on a pair of reports Y and Z. Given X,
Y is fair and Z is the exclusive or of X and Y flipped with probability 1/4.
Every atom of the conditional law therefore has mass 3/8 or 1/8.
All logarithms use nats. The separate report preferences remain uniform.
-/

namespace PreferenceChannel
open FEP FEP.FiniteInformation
noncomputable section

def fair : FiniteLaw Bool where
  mass _ := 1 / 2
  nonneg _ := by norm_num
  sum_one := by norm_num [Fintype.sum_bool]

def reports (x : Bool) : FiniteLaw (Bool × Bool) where
  mass yz := if (yz.1 == yz.2) = (!x) then 3 / 8 else 1 / 8
  nonneg _ := by split <;> norm_num
  sum_one := by cases x <;> norm_num [Fintype.sum_prod_type, Fintype.sum_bool]

theorem fair_first (x : Bool) : (reports x).fstMarginal = fair := by
  apply FiniteLaw.ext_mass
  funext y
  cases x <;> cases y <;> norm_num [FiniteLaw.fstMarginal, Fintype.sum_bool, reports, fair]

theorem fair_second (x : Bool) : (reports x).sndMarginal = fair := by
  apply FiniteLaw.ext_mass
  funext z
  cases x <;> cases z <;> norm_num [FiniteLaw.sndMarginal, Fintype.sum_bool, reports, fair]

def kernel {S : Type} [Fintype S] (q : Bool → FiniteLaw S) : FiniteKernel Bool S where
  mass x := (q x).mass
  nonneg x := (q x).nonneg
  sum_one x := (q x).sum_one

def forecast {S : Type} [Fintype S] (q : Bool → FiniteLaw S) : FiniteLaw S :=
  (kernel q).predictive fair

theorem uniform_pair (yz : Bool × Bool) : forecast reports yz = 1 / 4 := by
  obtain ⟨y, z⟩ := yz
  unfold forecast
  rw [FiniteKernel.predictive_mass]
  cases y <;> cases z <;> norm_num [kernel, fair, reports, Fintype.sum_bool]

def cost {S : Type} [Fintype S] (q : Bool → FiniteLaw S) (f : FiniteLaw S) : ℝ :=
  finiteKL (forecast q) f + ∑ x, fair x * entropy (q x)

def delta (e : FiniteLaw (Bool × Bool)) : ℝ :=
  cost (fun x => (reports x).fstMarginal) fair +
  cost (fun x => (reports x).sndMarginal) fair - cost reports e

def preference (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hs : a+b+c+d=4) : FiniteLaw (Bool × Bool) where
  mass yz := (if yz.1 then (if yz.2 then d else c) else (if yz.2 then b else a)) / 4
  nonneg yz := by
    obtain ⟨y, z⟩ := yz
    cases y <;> cases z <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> positivity
  sum_one := by simp [Fintype.sum_prod_type]; linarith

private theorem single : cost (fun _ => fair) fair = entropy fair := by
  have H : forecast (fun _ => fair) = fair := by
    apply FiniteLaw.ext_mass
    funext y
    change FiniteKernel.predictive fair (kernel (fun _ => fair)) y = fair y
    rw [FiniteKernel.predictive_mass]
    norm_num [kernel, fair, Fintype.sum_bool]
  rw [cost,H,finiteKL_self]
  simp only [zero_add, ← Finset.sum_mul, fair.sum_one, one_mul]

theorem four_delta (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hs : a+b+c+d=4) :
    4 * delta (preference a b c d ha hb hc hd hs) = Real.log (27 / 16 * (a*b*c*d)) := by
  have hp : ∀ u, 0 < preference a b c d ha hb hc hd hs u := by
    rintro ⟨y,z⟩
    cases y <;> cases z <;> simp only [preference, Bool.false_eq_true, ↓reduceIte] <;> positivity
  simp only [delta, fair_first, fair_second, single]
  rw [cost, finiteKL_eq_crossEntropy_sub_entropy _ _ hp]
  simp only [crossEntropy, entropy, Real.negMulLog_eq_neg, Fintype.sum_prod_type,
    Fintype.sum_bool, uniform_pair, reports, fair, preference, Bool.false_eq_true,
    Bool.not_false, Bool.not_true, ↓reduceIte]
  simp only [Real.log_mul (by positivity : (27:ℝ)/16 ≠ 0) (by positivity : a*b*c*d ≠ 0),
    Real.log_mul (by positivity : a*b*c ≠ 0) hd.ne', Real.log_mul (by positivity : a*b ≠ 0) hc.ne',
    Real.log_mul ha.ne' hb.ne', Real.log_div ha.ne' (by norm_num : (4:ℝ) ≠ 0),
    Real.log_div hb.ne' (by norm_num : (4:ℝ) ≠ 0), Real.log_div hc.ne' (by norm_num : (4:ℝ) ≠ 0),
    Real.log_div hd.ne' (by norm_num : (4:ℝ) ≠ 0)]
  norm_num [Real.log_div, Real.log_inv]
  have l8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8:ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have l27 : Real.log 27 = 3 * Real.log 3 := by
    rw [show (27:ℝ) = 3 ^ 3 by norm_num, Real.log_pow]; norm_num
  have l16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16:ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  rw [l8, l16, l27]
  ring

/-- Recover the normalized ratios from an arbitrary report preference. -/
theorem table_sum (e : FiniteLaw (Bool × Bool)) :
    4 * e (false,false) + 4 * e (false,true) + 4 * e (true,false) + 4 * e (true,true) = 4 := by
  have h := e.sum_one
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at h
  linarith

/-- Uniform preference marginals constrain both rows and both columns. -/
theorem uniform_marginals_iff (e : FiniteLaw (Bool × Bool)) :
    e.fstMarginal = fair ∧ e.sndMarginal = fair ↔
    4 * e (false,false) + 4 * e (false,true) = 2 ∧
    4 * e (true,false) + 4 * e (true,true) = 2 ∧
    4 * e (false,false) + 4 * e (true,false) = 2 ∧
    4 * e (false,true) + 4 * e (true,true) = 2 := by
  constructor
  · rintro ⟨h,k⟩
    have row (y : Bool) := congrArg (fun p : FiniteLaw Bool => p y) h
    have col (z : Bool) := congrArg (fun p : FiniteLaw Bool => p z) k
    simp only [FiniteLaw.fstMarginal, FiniteLaw.sndMarginal, Fintype.sum_bool, fair] at row col
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith [row false]
    · linarith [row true]
    · linarith [col false]
    · linarith [col true]
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    constructor
    · apply FiniteLaw.ext_mass
      funext y
      cases y <;> simp only [FiniteLaw.fstMarginal, Fintype.sum_bool, fair] <;> linarith
    · apply FiniteLaw.ext_mass
      funext z
      cases z <;> simp only [FiniteLaw.sndMarginal, Fintype.sum_bool, fair] <;> linarith

/-- The positive normalized parametrization loses no supported preference law. -/
theorem reconstruct (e : FiniteLaw (Bool × Bool)) (hp : ∀ u, 0 < e u) :
    preference (4 * e (false,false)) (4 * e (false,true)) (4 * e (true,false)) (4 * e (true,true))
      (mul_pos (by norm_num) (hp _)) (mul_pos (by norm_num) (hp _))
      (mul_pos (by norm_num) (hp _)) (mul_pos (by norm_num) (hp _)) (table_sum e) = e := by
  apply FiniteLaw.ext_mass
  funext u
  obtain ⟨y,z⟩ := u
  cases y <;> cases z <;> simp [preference]

/-- Signed gap, without requiring an explicit parametrization of the reference law. -/
theorem four_delta_law (e : FiniteLaw (Bool × Bool)) (hp : ∀ u, 0 < e u) :
    4 * delta e = Real.log (27 / 16 *
      (4 * e (false,false) * (4 * e (false,true)) * (4 * e (true,false)) * (4 * e (true,true)))) := by
  have h := four_delta _ _ _ _ (mul_pos (by norm_num) (hp _)) (mul_pos (by norm_num) (hp _))
    (mul_pos (by norm_num) (hp _)) (mul_pos (by norm_num) (hp _)) (table_sum e)
  rw [reconstruct e hp] at h
  exact h

end
end PreferenceChannel

#print axioms PreferenceChannel.fair_first
#print axioms PreferenceChannel.fair_second
#print axioms PreferenceChannel.uniform_pair
#print axioms PreferenceChannel.four_delta
#print axioms PreferenceChannel.table_sum
#print axioms PreferenceChannel.uniform_marginals_iff
#print axioms PreferenceChannel.reconstruct
#print axioms PreferenceChannel.four_delta_law
