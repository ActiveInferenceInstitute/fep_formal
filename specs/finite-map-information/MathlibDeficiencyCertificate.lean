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

private def jsonFraction (value : ℚ) : Lean.Json :=
  Lean.Json.mkObj [("numerator", Lean.toJson value.num), ("denominator", Lean.toJson value.den)]

private def witnessFields (source : TicketRows n m) (target : TicketRows n k) (post : TicketRows m k)
    (reward : Fin n → Fin k → ℕ) : List (String × Lean.Json) :=
  [("source", jsonMatrix source.tickets), ("target", jsonMatrix target.tickets),
   ("postprocessor", jsonMatrix post.tickets), ("payoffs", jsonMatrix reward)]

/-- The exact v1 certificate encoded from the typed objects in the optimality
theorem. A row's normalization proof fixes its denominator to its sum. -/
def certificateJson (source : TicketRows n m) (target : TicketRows n k) (post : TicketRows m k)
    (reward : Fin n → Fin k → ℕ) (distance : ℚ) : Lean.Json :=
  Lean.Json.mkObj ([("schema", Lean.toJson "fep-formal.channel-deficiency/v1"),
    ("distance", jsonFraction distance)] ++ witnessFields source target post reward)

/-- The interval format binds two claims to the same two witnesses. -/
def intervalJson (source : TicketRows n m) (target : TicketRows n k) (post : TicketRows m k)
    (reward : Fin n → Fin k → ℕ) (lower upper : ℚ) : Lean.Json :=
  Lean.Json.mkObj ([("schema", Lean.toJson "fep-formal.channel-deficiency-interval/v1"),
    ("lower_bound", jsonFraction lower), ("upper_bound", jsonFraction upper)] ++
    witnessFields source target post reward)

private def matchesJson (document : ByteArray) (expected : Lean.Json) : Bool :=
  match String.fromUTF8? document with
  | none => false
  | some text =>
    match Lean.Json.parse text with
    | .error _ => false
    | .ok value => value == expected

/-- Compilation-time input binding. Decode the original bytes as UTF-8 and parse
them with Lean's JSON parser. Compare every field against the typed certificate.
The generated module evaluates this guard before kernel-checking its theorems.
The v1 reader separately enforces the original integer-token and unique-key
requirements before the document reaches Lean. -/
def matchesDocument (document : ByteArray) (source : TicketRows n m) (target : TicketRows n k)
    (post : TicketRows m k) (reward : Fin n → Fin k → ℕ) (distance : ℚ) : Bool :=
  matchesJson document (certificateJson source target post reward distance)

/-- Compare the original UTF-8 interval document with both typed endpoints and witnesses. -/
def matchesIntervalDocument (document : ByteArray) (source : TicketRows n m) (target : TicketRows n k)
    (post : TicketRows m k) (reward : Fin n → Fin k → ℕ) (lower upper : ℚ) : Bool :=
  matchesJson document (intervalJson source target post reward lower upper)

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

/-- Recompute the upper endpoint from the proposed postprocessor and the lower
endpoint from the payoff. A strict gap is allowed. -/
def checkInterval [NeZero n] [NeZero k] (source : TicketRows n m) (target : TicketRows n k)
    (post : TicketRows m k) (reward : Fin n → Fin k → ℕ) (lower upper : ℚ) : Bool :=
  decide (maxQ (rowTVQ source target post) = upper ∧ payoffLowerQ source target reward = lower)

/-- A serialized certificate passes exactly when the supplied postprocessor
and payoff table both certify the reported rational distance. -/
def check [NeZero n] [NeZero k] (source : TicketRows n m) (target : TicketRows n k)
    (post : TicketRows m k) (reward : Fin n → Fin k → ℕ) (distance : ℚ) : Bool :=
  checkInterval source target post reward distance distance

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

/-- The supplied rational postprocessor realizes the upper endpoint of an interval. -/
theorem interval_post_attains [NeZero n] [NeZero k]
    (source : TicketRows n m) (target : TicketRows n k) (post : TicketRows m k)
    (reward : Fin n → Fin k → ℕ) (lower upper : ℚ)
    (h : checkInterval source target post reward lower upper = true) :
    worstRowError source target post.kernel = (upper : ℝ) := by
  obtain ⟨hu, _⟩ := of_decide_eq_true h
  rw [← hu, cast_maxQ]
  simp only [rowTVQ_cast, worstRowError]

/-- The lower endpoint applies to every real stochastic postprocessor,
including candidates with irrational entries. -/
theorem interval_lower_le [NeZero n] [NeZero k]
    (source : TicketRows n m) (target : TicketRows n k) (post : TicketRows m k)
    (reward : Fin n → Fin k → ℕ) (lower upper : ℚ)
    (h : checkInterval source target post reward lower upper = true)
    (candidate : FiniteKernel (Fin m) (Fin k)) : (lower : ℝ) ≤ worstRowError source target candidate := by
  obtain ⟨_, hl⟩ := of_decide_eq_true h
  rw [← hl, payoffLowerQ_cast]
  apply payoffLowerBound_le source.kernel candidate target.kernel _ (worstRowError source target candidate)
  intro i
  apply Finset.le_sup' _ (Finset.mem_univ i)

/-- The infimum of the achievable worst-row errors lies in the checked interval.
The supplied postprocessor exhibits a member of this set at the upper endpoint. -/
theorem interval_of_certificate [NeZero n] [NeZero k]
    (source : TicketRows n m) (target : TicketRows n k) (post : TicketRows m k)
    (reward : Fin n → Fin k → ℕ) (lower upper : ℚ)
    (h : checkInterval source target post reward lower upper = true) :
    sInf (errorSet source target) ∈ Set.Icc (lower : ℝ) (upper : ℝ) := by
  have attained : (upper : ℝ) ∈ errorSet source target :=
    ⟨post.kernel, interval_post_attains source target post reward lower upper h⟩
  have bound : (lower : ℝ) ∈ lowerBounds (errorSet source target) := by
    rintro _ ⟨candidate, rfl⟩
    exact interval_lower_le source target post reward lower upper h candidate
  exact ⟨le_csInf ⟨_, attained⟩ bound, csInf_le ⟨_, bound⟩ attained⟩

/-- When both witnesses give the same value, the infimum is a minimum attained by the proposal. -/
theorem interval_optimal_of_eq [NeZero n] [NeZero k]
    (source : TicketRows n m) (target : TicketRows n k) (post : TicketRows m k)
    (reward : Fin n → Fin k → ℕ) (lower upper : ℚ)
    (h : checkInterval source target post reward lower upper = true) (closed : lower = upper) :
    IsLeast (errorSet source target) (lower : ℝ) := by
  subst upper
  refine ⟨⟨post.kernel, interval_post_attains source target post reward lower lower h⟩, ?_⟩
  rintro _ ⟨candidate, rfl⟩
  exact interval_lower_le source target post reward lower lower h candidate

/-- The particular ticket matrix carried in the exact certificate realizes its reported error. -/
theorem checked_post_attains [NeZero n] [NeZero k]
    (source : TicketRows n m) (target : TicketRows n k) (post : TicketRows m k)
    (reward : Fin n → Fin k → ℕ) (distance : ℚ) (h : check source target post reward distance = true) :
    worstRowError source target post.kernel = (distance : ℝ) :=
  interval_post_attains source target post reward distance distance h

/-- A passing exact certificate proves its claimed distance is attained, and is a
lower bound for every real stochastic postprocessor. -/
theorem optimal_of_certificate [NeZero n] [NeZero k]
    (source : TicketRows n m) (target : TicketRows n k) (post : TicketRows m k)
    (reward : Fin n → Fin k → ℕ) (distance : ℚ) (h : check source target post reward distance = true) :
    IsLeast (errorSet source target) (distance : ℝ) :=
  interval_optimal_of_eq source target post reward distance distance h rfl

#print axioms rowTVQ_cast
#print axioms payoffLowerQ_cast
#print axioms interval_post_attains
#print axioms interval_lower_le
#print axioms interval_of_certificate
#print axioms interval_optimal_of_eq
#print axioms checked_post_attains
#print axioms optimal_of_certificate

end FEP.DeficiencyCertificate
