import MathlibApproximateSimulation
import Mathlib.Data.Fin.VecNotation
import Lean.Data.Json

/-!
# Replaying a deficiency certificate

The verifier computes both certificate values over ℚ. The final theorem
transfers those finite computations to real kernels and quantifies over every
stochastic postprocessor, including those with irrational entries.
-/

namespace FEP.DeficiencyCertificate

open FEP FEP.ApproximateSimulation FEP.FiniteMarkovDynamics
open scoped BigOperators

/-- Integer rows with one common positive denominator for this matrix. -/
structure TicketRows (n k : ℕ) where
  tickets : Fin n → Fin k → ℕ
  denominator : ℕ
  positive : 0 < denominator
  row_sum : ∀ i, ∑ j, tickets i j = denominator

variable {n m k : ℕ}

private def jsonMatrix (cells : Fin n → Fin k → ℕ) : Lean.Json :=
  Lean.toJson (Array.ofFn (fun i => Array.ofFn (cells i)))

/-- The v1 certificate encoded from the same typed objects as the optimality
theorem. A row's normalization proof already fixes its denominator to its sum. -/
def certificateJson (source : TicketRows n m) (target : TicketRows n k) (post : TicketRows m k)
    (reward : Fin n → Fin k → ℕ) (distance : ℚ) : Lean.Json :=
  Lean.Json.mkObj [
    ("schema", Lean.toJson "fep-formal.channel-deficiency/v1"),
    ("source", jsonMatrix source.tickets),
    ("target", jsonMatrix target.tickets),
    ("postprocessor", jsonMatrix post.tickets),
    ("payoffs", jsonMatrix reward),
    ("distance", Lean.Json.mkObj [
      ("numerator", Lean.toJson distance.num),
      ("denominator", Lean.toJson distance.den)])]

/-- Compilation-time input binding. Decode the original bytes as UTF-8 and parse
them with Lean's JSON parser. Compare every field against the typed certificate.
The generated module evaluates this guard before kernel-checking its theorems.
The v1 reader separately enforces the original integer-token and unique-key
requirements before the document reaches Lean. -/
def matchesDocument (document : ByteArray) (source : TicketRows n m) (target : TicketRows n k)
    (post : TicketRows m k) (reward : Fin n → Fin k → ℕ) (distance : ℚ) : Bool :=
  match String.fromUTF8? document with
  | none => false
  | some text =>
    match Lean.Json.parse text with
    | .error _ => false
    | .ok value => value == certificateJson source target post reward distance

/-- Exact value of a normalized ticket probability. -/
def TicketRows.prob (s : TicketRows n k) (i : Fin n) (j : Fin k) : ℚ :=
  (s.tickets i j : ℚ) / s.denominator

private theorem prob_sum (s : TicketRows n k) (i : Fin n) : ∑ j, s.prob i j = 1 := by
  simp only [TicketRows.prob, ← Finset.sum_div, ← Nat.cast_sum, s.row_sum]
  exact div_self (by exact_mod_cast s.positive.ne')

/-- The concrete rational channel embedded in the existing real kernel type. -/
noncomputable def TicketRows.kernel (s : TicketRows n k) : FiniteKernel (Fin n) (Fin k) where
  mass i j := (s.prob i j : ℝ)
  nonneg i j := by unfold TicketRows.prob; positivity
  sum_one i := by exact_mod_cast prob_sum s i

/-- Half the ℓ¹ row error after the proposed postprocessor. -/
def rowTVQ (source : TicketRows n m) (target : TicketRows n k) (post : TicketRows m k)
    (i : Fin n) : ℚ :=
  (1 / 2) * ∑ j, |(∑ x, source.prob i x * post.prob x j) - target.prob i j|

private def maxQ {l : ℕ} [NeZero l] (f : Fin l → ℚ) : ℚ :=
  Finset.univ.sup' Finset.univ_nonempty f

private def minQ {l : ℕ} [NeZero l] (f : Fin l → ℚ) : ℚ :=
  Finset.univ.inf' Finset.univ_nonempty f

/-- Sum the target's payoff directly; maximize a source report at each output.
Divide their difference by the sum of the input payoff ranges, clamping below
at zero. Rational division by zero returns zero for a row-constant table. -/
def payoffLowerQ [NeZero k] (source : TicketRows n m) (target : TicketRows n k)
    (reward : Fin n → Fin k → ℕ) : ℚ :=
  let r i j : ℚ := reward i j
  let best x := maxQ (fun j => ∑ i, r i j * source.prob i x)
  let width i := maxQ (r i) - minQ (r i)
  max 0 (((∑ i, ∑ j, r i j * target.prob i j) - ∑ x, best x) / ∑ i, width i)

/-- A serialized certificate passes exactly when the supplied postprocessor
and payoff table both certify the reported rational distance. -/
def check [NeZero n] [NeZero k] (source : TicketRows n m) (target : TicketRows n k)
    (post : TicketRows m k) (reward : Fin n → Fin k → ℕ) (distance : ℚ) : Bool :=
  decide (maxQ (rowTVQ source target post) = distance ∧ payoffLowerQ source target reward = distance)

/-- True worst-input error for an arbitrary real stochastic postprocessor. -/
noncomputable def worstRowError [NeZero n] (source : TicketRows n m) (target : TicketRows n k)
    (post : FiniteKernel (Fin m) (Fin k)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i =>
    totalVariation ((FiniteKernel.comp post source.kernel).row i) (target.kernel.row i)

/-- Set of actually attained worst-row errors over all real stochastic postprocessors. -/
noncomputable def errorSet [NeZero n] (source : TicketRows n m) (target : TicketRows n k) : Set ℝ :=
  Set.range (worstRowError source target)

private theorem cast_maxQ {l : ℕ} [NeZero l] (f : Fin l → ℚ) :
    (maxQ f : ℝ) = Finset.univ.sup' Finset.univ_nonempty (fun i => (f i : ℝ)) := by
  exact Finset.apply_sup'_eq_sup'_comp _ (fun q : ℚ => (q : ℝ)) Rat.cast_max

private theorem cast_minQ {l : ℕ} [NeZero l] (f : Fin l → ℚ) :
    (minQ f : ℝ) = Finset.univ.inf' Finset.univ_nonempty (fun i => (f i : ℝ)) := by
  exact Finset.apply_inf'_eq_inf'_comp _ (fun q : ℚ => (q : ℝ)) Rat.cast_min

theorem rowTVQ_cast (source : TicketRows n m) (target : TicketRows n k) (post : TicketRows m k)
    (i : Fin n) : (rowTVQ source target post i : ℝ) =
      totalVariation ((FiniteKernel.comp post.kernel source.kernel).row i) (target.kernel.row i) := by
  unfold rowTVQ totalVariation
  push_cast
  rfl

theorem payoffLowerQ_cast [NeZero k] (source : TicketRows n m) (target : TicketRows n k)
    (reward : Fin n → Fin k → ℕ) : (payoffLowerQ source target reward : ℝ) =
      payoffLowerBound source.kernel target.kernel (fun i j => (reward i j : ℝ)) := by
  unfold payoffLowerQ payoffLowerBound
  simp only [Rat.cast_max, Rat.cast_zero, Rat.cast_div, Rat.cast_sub, Rat.cast_sum,
    Rat.cast_mul, Rat.cast_natCast, cast_maxQ, cast_minQ]
  rfl

/-- The particular ticket matrix carried in the certificate realizes its
reported worst-input error after embedding into the real channel space. -/
theorem checked_post_attains [NeZero n] [NeZero k]
    (source : TicketRows n m) (target : TicketRows n k) (post : TicketRows m k)
    (reward : Fin n → Fin k → ℕ) (distance : ℚ) (h : check source target post reward distance = true) :
    worstRowError source target post.kernel = (distance : ℝ) := by
  obtain ⟨upper, _⟩ := of_decide_eq_true h
  rw [← upper, cast_maxQ]
  simp only [rowTVQ_cast, worstRowError]

/-- A passing certificate proves its claimed distance is attained, and is a
lower bound for every real stochastic postprocessor. -/
theorem optimal_of_certificate [NeZero n] [NeZero k]
    (source : TicketRows n m) (target : TicketRows n k) (post : TicketRows m k)
    (reward : Fin n → Fin k → ℕ) (distance : ℚ) (h : check source target post reward distance = true) :
    IsLeast (errorSet source target) (distance : ℝ) := by
  obtain ⟨_, lower⟩ := of_decide_eq_true h
  constructor
  · exact ⟨post.kernel, checked_post_attains source target post reward distance h⟩
  · rintro _ ⟨candidate, rfl⟩
    rw [← lower, payoffLowerQ_cast]
    apply payoffLowerBound_le source.kernel candidate target.kernel _ (worstRowError source target candidate)
    intro i
    apply Finset.le_sup' _ (Finset.mem_univ i)

#print axioms rowTVQ_cast
#print axioms payoffLowerQ_cast
#print axioms checked_post_attains
#print axioms optimal_of_certificate

end FEP.DeficiencyCertificate
