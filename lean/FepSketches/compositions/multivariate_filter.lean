module
public import FepSketches.temporal_inference
public import FepSketches.controlled_markov

@[expose] public section

/-!
# Filtering a time series of dependent sensor blocks

A single hidden transition precedes each multivariate reading. A second
coordinate of the same reading must condition on the first and must not
advance the hidden clock. A record can change transition, sensor and even
report alphabet at each step. Its weights remain defined for null records.
-/

namespace FEPComposed.MultivariateFilter

open FEP FEP.TemporalInference FEP.ControlledMarkov Finset

variable {S X Y Z : Type*} [Fintype S] [Fintype X] [Fintype Y] [Fintype Z]

/-- Retain the first block and sum out the other block. -/
def firstSensor (K : FiniteKernel S (X × Y)) : FiniteKernel S X where
  mass s x := ∑ y, K s (x, y)
  nonneg s x := sum_nonneg fun y _ ↦ K.nonneg s (x, y)
  sum_one s := by simpa only [Fintype.sum_prod_type] using K.sum_one s

/-- Conditional second block. The fallback is consulted only on rows
where the first reading has zero likelihood. -/
noncomputable def residualSensor (K : FiniteKernel S (X × Y)) (x : X)
    (fallback : S → FiniteLaw Y) : FiniteKernel S Y where
  mass s y := if 0 < firstSensor K s x then K s (x, y) / firstSensor K s x else fallback s y
  nonneg s y := by
    split
    · exact div_nonneg (K.nonneg s _) ((firstSensor K).nonneg s x)
    · exact (fallback s).nonneg y
  sum_one s := by
    by_cases h : 0 < firstSensor K s x
    · simp only [h, ↓reduceIte, ← sum_div]
      exact div_self h.ne'
    · simpa only [h, ↓reduceIte] using (fallback s).sum_one

theorem sensor_factor (K : FiniteKernel S (X × Y)) (x : X) (y : Y)
    (fallback : S → FiniteLaw Y) (s : S) :
    firstSensor K s x * residualSensor K x fallback s y = K s (x, y) := by
  by_cases h : 0 < firstSensor K s x
  · simp only [residualSensor, h, ↓reduceIte]
    exact mul_div_cancel₀ _ h.ne'
  have hz := le_antisymm (le_of_not_gt h) ((firstSensor K).nonneg s x)
  have le : K s (x, y) ≤ firstSensor K s x :=
    single_le_sum (fun i _ ↦ K.nonneg s (x, i)) (mem_univ y)
  rw [hz, zero_mul]
  exact le_antisymm (K.nonneg _ _) (le.trans_eq hz)

theorem first_evidence (p : FiniteLaw S) (T : FiniteKernel S S)
    (K : FiniteKernel S (X × Y)) (x : X) :
    forwardEvidence p T (firstSensor K) x = ∑ y, forwardEvidence p T K (x, y) := by
  simp only [forwardEvidence, FiniteKernel.predictive_mass, firstSensor, mul_sum]
  rw [sum_comm]

theorem first_possible (p : FiniteLaw S) (T : FiniteKernel S S)
    (K : FiniteKernel S (X × Y)) (x : X) (y : Y)
    (h : 0 < forwardEvidence p T K (x, y)) : 0 < forwardEvidence p T (firstSensor K) x := by
  rw [first_evidence]
  exact h.trans_le (single_le_sum (f := fun i ↦ forwardEvidence p T K (x, i))
    (fun i _ ↦ (K.predictive (T.predictive p)).nonneg (x, i)) (mem_univ y))

theorem split_evidence (p : FiniteLaw S) (T : FiniteKernel S S)
    (K : FiniteKernel S (X × Y)) (x : X) (y : Y) (fallback : S → FiniteLaw Y)
    (hx : 0 < forwardEvidence p T (firstSensor K) x) :
    forwardEvidence p T (firstSensor K) x *
      (residualSensor K x fallback).predictive (forwardFilter p T (firstSensor K) x hx) y =
      forwardEvidence p T K (x, y) := by
  rw [FiniteKernel.predictive_mass, mul_sum]
  change _ = ∑ s, forwardPrediction p T s * K s (x, y)
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← mul_assoc, mul_comm _ (forwardFilter _ _ _ _ _ s),
    forwardFilter_reconstruction, mul_assoc, sensor_factor]

/-- The conditional update has positive evidence whenever the joint
reading does. Its result agrees with the simultaneous Bayesian filter. -/
theorem split_filter (p : FiniteLaw S) (T : FiniteKernel S S)
    (K : FiniteKernel S (X × Y)) (x : X) (y : Y) (fallback : S → FiniteLaw Y)
    (h : 0 < forwardEvidence p T K (x, y)) :
    let q := forwardFilter p T (firstSensor K) x (first_possible p T K x y h)
    ∃ hy : 0 < (residualSensor K x fallback).predictive q y,
      (residualSensor K x fallback).posterior q y hy = forwardFilter p T K (x, y) h := by
  let hx := first_possible p T K x y h
  let q := forwardFilter p T (firstSensor K) x hx
  let R := residualSensor K x fallback
  have hz : forwardEvidence p T (firstSensor K) x * R.predictive q y =
      forwardEvidence p T K (x, y) := split_evidence p T K x y fallback hx
  have hy : 0 < R.predictive q y := pos_of_mul_pos_right (hz.trans_gt h) hx.le
  refine ⟨hy, FiniteLaw.ext_mass ?_⟩
  funext s
  apply mul_right_cancel₀ h.ne'
  rw [forwardFilter_reconstruction]
  change R.posterior q y hy s * _ = _
  rw [← hz, mul_left_comm, R.posterior_mul_predictive, ← mul_assoc, mul_comm _ (q s)]
  change forwardFilter _ _ _ _ hx s * _ * _ = _
  rw [forwardFilter_reconstruction, mul_assoc]
  exact congrArg (fun t ↦ forwardPrediction p T s * t) (sensor_factor K x y fallback s)

/-- Keep only the transition and the likelihood column used in this
record. In particular, several different alphabets can share one list. -/
structure Frame (S : Type*) [Fintype S] where
  move : FiniteKernel S S
  likelihood : S → ℝ
  valid : ∀ s, likelihood s ∈ Set.Icc (0 : ℝ) 1

def observe (T : FiniteKernel S S) (K : FiniteKernel S Y) (y : Y) : Frame S where
  move := T
  likelihood s := K s y
  valid s := (K.row s).mass_mem_Icc y

noncomputable def advance (w : S → ℝ) (f : Frame S) (s : S) : ℝ :=
  (∑ i, w i * f.move i s) * f.likelihood s

noncomputable def weights (w : S → ℝ) (xs : List (Frame S)) : S → ℝ :=
  xs.foldl advance w

noncomputable def evidence (p : FiniteLaw S) (xs : List (Frame S)) : ℝ :=
  ∑ s, weights p xs s

theorem weights_nonneg (w : S → ℝ) (hw : ∀ s, 0 ≤ w s) (xs : List (Frame S)) :
    ∀ s, 0 ≤ weights w xs s := by
  induction xs generalizing w with
  | nil => exact hw
  | cons f xs ih =>
    exact ih (advance w f) fun s ↦ mul_nonneg
      (sum_nonneg fun i _ ↦ mul_nonneg (hw i) (f.move.nonneg i s)) (f.valid s).1

noncomputable def filtered (p : FiniteLaw S) (xs : List (Frame S))
    (h : 0 < evidence p xs) : FiniteLaw S where
  mass s := weights p xs s / evidence p xs
  nonneg s := div_nonneg (weights_nonneg p p.nonneg xs s) h.le
  sum_one := by rw [← sum_div]; exact div_self h.ne'

theorem filtered_reconstruction (p : FiniteLaw S) (xs : List (Frame S))
    (h : 0 < evidence p xs) (s : S) :
    filtered p xs h s * evidence p xs = weights p xs s :=
  div_mul_cancel₀ _ h.ne'

theorem weights_append (w : S → ℝ) (xs ys : List (Frame S)) :
    weights w (xs ++ ys) = weights (weights w xs) ys := List.foldl_append

theorem weights_scale (w : S → ℝ) (xs : List (Frame S)) (c : ℝ) :
    weights (fun s ↦ w s * c) xs = fun s ↦ weights w xs s * c := by
  induction xs generalizing w with
  | nil => rfl
  | cons f xs ih =>
    have ha : advance (fun s ↦ w s * c) f = fun s ↦ advance w f s * c := by
      funext s
      unfold advance
      simp_rw [mul_right_comm (w _) c]
      rw [← sum_mul, mul_right_comm]
    change weights (advance _ f) xs = fun s ↦ weights (advance w f) xs s * c
    rw [ha, ih]

/-- Factor all terminal weights at any positive prefix. -/
theorem weights_cut (p : FiniteLaw S) (xs ys : List (Frame S)) (h : 0 < evidence p xs) :
    weights p (xs ++ ys) = fun s ↦ weights (filtered p xs h) ys s * evidence p xs := by
  rw [weights_append, ← weights_scale]
  exact congrArg (fun w ↦ weights w ys) (funext (filtered_reconstruction p xs h)).symm

theorem evidence_cut (p : FiniteLaw S) (xs ys : List (Frame S)) (h : 0 < evidence p xs) :
    evidence p (xs ++ ys) = evidence (filtered p xs h) ys * evidence p xs := by
  unfold evidence
  rw [weights_cut p xs ys h, ← sum_mul]
  rfl

/-- Splitting the time line and restarting from the normalized prefix
costs exactly its evidence factor. Null suffixes need no posterior. -/
theorem chronological_step (p : FiniteLaw S) (xs : List (Frame S)) (h : 0 < evidence p xs)
    (T : FiniteKernel S S) (K : FiniteKernel S Y) (y : Y) :
    evidence p (xs ++ [observe T K y]) =
      forwardEvidence (filtered p xs h) T K y * evidence p xs := by
  rw [evidence_cut p xs _ h]
  rfl

theorem chronological_filter (p : FiniteLaw S) (xs : List (Frame S)) (h : 0 < evidence p xs)
    (T : FiniteKernel S S) (K : FiniteKernel S Y) (y : Y)
    (hy : 0 < forwardEvidence (filtered p xs h) T K y) :
    ∃ hz : 0 < evidence p (xs ++ [observe T K y]),
      filtered p (xs ++ [observe T K y]) hz = forwardFilter (filtered p xs h) T K y hy := by
  have eq := chronological_step p xs h T K y
  have hz := eq.trans_gt (mul_pos hy h)
  refine ⟨hz, FiniteLaw.ext_mass ?_⟩
  funext s
  apply mul_right_cancel₀ hz.ne'
  rw [filtered_reconstruction, weights_cut p xs _ h, eq, ← mul_assoc,
    forwardFilter_reconstruction]
  rfl

/-- Replace a joint reading by two consecutive likelihoods with just
one hidden transition. The identity kernel fixes the clock. -/
theorem split_advance [DecidableEq S] (w : S → ℝ) (T : FiniteKernel S S)
    (K : FiniteKernel S (X × Y)) (x : X) (y : Y) (fallback : S → FiniteLaw Y) :
    advance (advance w (observe T (firstSensor K) x))
      (observe FiniteKernel.identity (residualSensor K x fallback) y) =
      advance w (observe T K (x, y)) := by
  funext s
  simp [advance, observe, FiniteKernel.identity, FiniteKernel.deterministic,
    mul_assoc, sensor_factor]

/-- Each paired reading can have its own dynamics and joint channel. -/
structure PairReading (S X Y : Type*) [Fintype S] [Fintype X] [Fintype Y] where
  move : FiniteKernel S S
  sensor : FiniteKernel S (X × Y)
  x : X
  y : Y

def together (b : PairReading S X Y) : Frame S :=
  observe b.move b.sensor (b.x, b.y)

noncomputable def apart [DecidableEq S] (fallback : S → FiniteLaw Y)
    (b : PairReading S X Y) : List (Frame S) :=
  [observe b.move (firstSensor b.sensor) b.x,
   observe FiniteKernel.identity (residualSensor b.sensor b.x fallback) b.y]

theorem split_record [DecidableEq S] (w : S → ℝ) (bs : List (PairReading S X Y))
    (fallback : S → FiniteLaw Y) :
    weights w (bs.flatMap (apart fallback)) = weights w (bs.map together) := by
  induction bs generalizing w with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatMap_cons, weights_append, ih, List.map_cons]
    change weights (advance (advance w _) _) _ =
      weights (advance w (observe b.move b.sensor (b.x, b.y))) _
    rw [split_advance]

/-- Equality of raw weights identifies both the likelihood of the whole
record and the normalized terminal belief when that likelihood is positive. -/
theorem same_record (p : FiniteLaw S) (xs ys : List (Frame S))
    (eq : weights p xs = weights p ys) :
    evidence p xs = evidence p ys ∧
    ∀ (hx : 0 < evidence p xs) (hy : 0 < evidence p ys), filtered p xs hx = filtered p ys hy := by
  have he : evidence p xs = evidence p ys := by unfold evidence; rw [eq]
  refine ⟨he, fun hx hy ↦ FiniteLaw.ext_mass ?_⟩
  funext s
  change weights p xs s / evidence p xs = weights p ys s / evidence p ys
  rw [he, eq]

/-- An invertible recoding can include exchanging sensor blocks or
permuting a vector of coordinates. It never permutes observation times. -/
def recode (K : FiniteKernel S Y) (e : Y ≃ Z) : FiniteKernel S Z where
  mass s z := K s (e.symm z)
  nonneg s z := K.nonneg s (e.symm z)
  sum_one s := (Equiv.sum_comp e.symm (K s)).trans (K.sum_one s)

theorem relabel_record (w : S → ℝ) (xs ys : List (Frame S))
    (T : FiniteKernel S S) (K : FiniteKernel S Y) (e : Y ≃ Z) (y : Y) :
    weights w (xs ++ observe T (recode K e) (e y) :: ys) =
      weights w (xs ++ observe T K y :: ys) := by
  have eq : observe T (recode K e) (e y) = observe T K y := by
    simp [observe, recode]
  rw [eq]

/-- A backward message carries a terminal test through the remaining
record. Use the constant one for the conditional likelihood of the suffix. -/
noncomputable def backward (v : S → ℝ) : List (Frame S) → S → ℝ
  | [] => v
  | f :: fs => fun i ↦ ∑ j, f.move i j * f.likelihood j * backward v fs j

theorem backward_step (v : S → ℝ) (fs : List (Frame S))
    (T : FiniteKernel S S) (K : FiniteKernel S Y) (y : Y) :
    backward v (observe T K y :: fs) = backwardMessageStep T K y (backward v fs) := rfl

theorem backward_nonneg (xs : List (Frame S)) :
    ∀ s, 0 ≤ backward (fun _ ↦ (1 : ℝ)) xs s := by
  induction xs with
  | nil => exact fun _ ↦ zero_le_one
  | cons f xs ih =>
    exact fun i ↦ sum_nonneg fun j _ ↦ mul_nonneg
      (mul_nonneg (f.move.nonneg i j) (f.valid j).1) (ih j)

/-- The two passes agree on every terminal readout, including signed costs. -/
theorem duality (w v : S → ℝ) (xs : List (Frame S)) :
    (∑ s, weights w xs s * v s) = ∑ s, w s * backward v xs s := by
  induction xs generalizing w with
  | nil => rfl
  | cons f xs ih =>
    change (∑ s, weights (advance w f) xs s * v s) = _
    rw [ih]
    simp only [advance, backward, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]

theorem cut_evidence (p : FiniteLaw S) (xs ys : List (Frame S)) :
    evidence p (xs ++ ys) = ∑ s, weights p xs s * backward (fun _ ↦ 1) ys s := by
  simpa only [evidence, weights_append, mul_one] using
    duality (weights p xs) (fun _ ↦ 1) ys

theorem prefix_positive (p : FiniteLaw S) (xs ys : List (Frame S))
    (h : 0 < evidence p (xs ++ ys)) : 0 < evidence p xs := by
  by_contra! hn
  have nn := weights_nonneg p p.nonneg xs
  have zero := (sum_eq_zero_iff_of_nonneg (s := univ) (fun s _ ↦ nn s)).mp
    (le_antisymm hn (sum_nonneg (fun s _ ↦ nn s)))
  rw [cut_evidence] at h
  exact h.ne' (sum_eq_zero fun s hs ↦ by rw [zero s hs, zero_mul])

/-- The ordinary normalized smoother at any cut reconstructs the
record-weighted state marginal. Positive evidence for the entire record
supplies both required denominators. -/
theorem cut_smoothing (p : FiniteLaw S) (xs ys : List (Frame S))
    (h : 0 < evidence p (xs ++ ys)) :
    let q := filtered p xs (prefix_positive p xs ys h)
    let b := backward (fun _ ↦ 1) ys
    ∃ hb : 0 < smoothingNormalizer q b, ∀ s,
      forwardBackwardSmoothing q b (backward_nonneg ys) hb s * evidence p (xs ++ ys) =
        weights p xs s * b s := by
  let hx := prefix_positive p xs ys h
  let q := filtered p xs hx
  let b := backward (fun _ ↦ 1) ys
  have eq : evidence p (xs ++ ys) = smoothingNormalizer q b * evidence p xs := by
    rw [cut_evidence, smoothingNormalizer, sum_mul]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [mul_right_comm, filtered_reconstruction]
  have hb := pos_of_mul_pos_left (eq ▸ h : 0 < smoothingNormalizer q b * evidence p xs) hx.le
  refine ⟨hb, fun s ↦ ?_⟩
  change forwardBackwardSmoothing q b _ hb s * _ = _
  rw [eq, ← mul_assoc, forwardBackwardSmoothing_factorization, mul_right_comm,
    filtered_reconstruction]

/-- Linearity preserves a sum over possible missing readings through all
later transitions and observations. -/
theorem weights_sum (w : Y → S → ℝ) (xs : List (Frame S)) (s : S) :
    weights (fun i ↦ ∑ y, w y i) xs s = ∑ y, weights (w y) xs s := by
  induction xs generalizing w with
  | nil => rfl
  | cons f xs ih =>
    have eq : advance (fun i ↦ ∑ y, w y i) f = fun j ↦ ∑ y, advance (w y) f j := by
      funext j
      simp only [advance, sum_mul]
      rw [sum_comm]
    change weights (advance _ f) xs s = ∑ y, weights (advance (w y) f) xs s
    rw [eq]
    exact ih (fun y ↦ advance (w y) f)

/-- Integrate out a missing coordinate at any interior time. The future
readings are retained, so the weights account for their dependence on it. -/
theorem missing_weights (w : S → ℝ) (xs ys : List (Frame S))
    (T : FiniteKernel S S) (K : FiniteKernel S (X × Y)) (x : X) (s : S) :
    weights w (xs ++ observe T (firstSensor K) x :: ys) s =
      ∑ y, weights w (xs ++ observe T K (x, y) :: ys) s := by
  simp_rw [weights_append]
  let u := weights w xs
  let a := fun y ↦ advance u (observe T K (x, y))
  have eq : advance u (observe T (firstSensor K) x) = fun i ↦ ∑ y, a y i := by
    funext i
    simp only [advance, observe, firstSensor, a, mul_sum]
  change weights (advance u _) ys s = ∑ y, weights (a y) ys s
  rw [eq, weights_sum]

theorem missing_evidence (p : FiniteLaw S) (xs ys : List (Frame S))
    (T : FiniteKernel S S) (K : FiniteKernel S (X × Y)) (x : X) :
    evidence p (xs ++ observe T (firstSensor K) x :: ys) =
      ∑ y, evidence p (xs ++ observe T K (x, y) :: ys) := by
  simp only [evidence, missing_weights]
  rw [sum_comm]

theorem evidence_nonneg (p : FiniteLaw S) (xs : List (Frame S)) : 0 ≤ evidence p xs :=
  sum_nonneg fun s _ ↦ weights_nonneg p p.nonneg xs s

/-- Totalize the posterior for sums over completions, some of which
may be impossible. A null completion will receive zero mixing weight. -/
noncomputable def posteriorOr (p : FiniteLaw S) (xs : List (Frame S))
    (fallback : FiniteLaw S) : FiniteLaw S :=
  if h : 0 < evidence p xs then filtered p xs h else fallback

theorem posteriorOr_mass (p : FiniteLaw S) (xs : List (Frame S))
    (fallback : FiniteLaw S) (s : S) :
    evidence p xs * posteriorOr p xs fallback s = weights p xs s := by
  unfold posteriorOr
  split
  · rw [mul_comm]
    exact filtered_reconstruction _ _ _ _
  · rename_i hn
    have hz := le_antisymm (le_of_not_gt hn) (evidence_nonneg p xs)
    have nn := weights_nonneg p p.nonneg xs
    rw [hz, zero_mul]
    exact le_antisymm (nn s)
      ((single_le_sum (s := univ) (fun i _ ↦ nn i) (mem_univ s)).trans_eq hz)

variable (p : FiniteLaw S) (xs ys : List (Frame S)) (T : FiniteKernel S S)
    (K : FiniteKernel S (X × Y)) (x : X)
    (h : 0 < evidence p (xs ++ observe T (firstSensor K) x :: ys))

/-- Law of the missing coordinate given the entire visible record. -/
noncomputable def completions : FiniteLaw Y where
  mass y := evidence p (xs ++ observe T K (x, y) :: ys) /
    evidence p (xs ++ observe T (firstSensor K) x :: ys)
  nonneg y := div_nonneg (evidence_nonneg p _) h.le
  sum_one := by rw [← sum_div, ← missing_evidence]; exact div_self h.ne'

noncomputable def recovered (fallback : Y → FiniteLaw S) (y : Y) : FiniteLaw S :=
  posteriorOr p (xs ++ observe T K (x, y) :: ys) (fallback y)

theorem missing_filter (fallback : Y → FiniteLaw S) (s : S) :
    filtered p (xs ++ observe T (firstSensor K) x :: ys) h s =
      ∑ y, completions p xs ys T K x h y * recovered p xs ys T K x fallback y s := by
  simp only [filtered, completions, recovered, div_mul_eq_mul_div, posteriorOr_mass, ← sum_div,
    missing_weights]

variable {A : Type*} (cost : A → S → ℝ)

noncomputable def risk (q : FiniteLaw S) (a : A) : ℝ := ∑ s, q s * cost a s

theorem missing_risk (fallback : Y → FiniteLaw S) (a : A) :
    risk cost (filtered p (xs ++ observe T (firstSensor K) x :: ys) h) a =
      ∑ y, completions p xs ys T K x h y * risk cost (recovered p xs ys T K x fallback y) a := by
  simp only [risk, missing_filter p xs ys T K x h fallback, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

variable [Fintype A] [Nonempty A]

noncomputable def bestRisk (q : FiniteLaw S) : ℝ :=
  risk cost q (finiteArgmin (risk cost q))

/-- Compare a terminal decision made now with one made after recovering
the missing coordinate. Both decisions use all other observations. -/
noncomputable def recoveryValue (fallback : Y → FiniteLaw S) : ℝ :=
  bestRisk cost (filtered p (xs ++ observe T (firstSensor K) x :: ys) h) -
    ∑ y, completions p xs ys T K x h y * bestRisk cost (recovered p xs ys T K x fallback y)

theorem recovery_nonneg (fallback : Y → FiniteLaw S) :
    0 ≤ recoveryValue p xs ys T K x h cost fallback := by
  unfold recoveryValue bestRisk
  rw [missing_risk p xs ys T K x h cost fallback]
  exact sub_nonneg.mpr (sum_le_sum fun y _ ↦
    mul_le_mul_of_nonneg_left (finiteArgmin_le _ _) ((completions p xs ys T K x h).nonneg y))

/-- Ties can be resolved jointly. Recovery is worthless exactly when a
single action is optimal at every completion of positive probability. -/
theorem recovery_zero_iff (fallback : Y → FiniteLaw S) :
    recoveryValue p xs ys T K x h cost fallback = 0 ↔
      ∃ a, ∀ y, 0 < completions p xs ys T K x h y → ∀ b,
        risk cost (recovered p xs ys T K x fallback y) a ≤
          risk cost (recovered p xs ys T K x fallback y) b := by
  let m := completions p xs ys T K x h
  let q := recovered p xs ys T K x fallback
  let r := filtered p (xs ++ observe T (firstSensor K) x :: ys) h
  let a := finiteArgmin (risk cost r)
  have hf (b : A) : risk cost r b = ∑ y, m y * risk cost (q y) b :=
    missing_risk p xs ys T K x h cost fallback b
  change risk cost r a - (∑ y, m y * bestRisk cost (q y)) = 0 ↔ _
  rw [sub_eq_zero]
  constructor
  · intro he
    rw [hf] at he
    have eq := (sum_eq_sum_iff_of_le (s := univ) (f := fun y ↦ m y * bestRisk cost (q y))
      (g := fun y ↦ m y * risk cost (q y) a)
      (fun y _ ↦ mul_le_mul_of_nonneg_left (finiteArgmin_le _ _) (m.nonneg y))).mp he.symm
    refine ⟨a, fun y hy b ↦ ?_⟩
    have hb : bestRisk cost (q y) = risk cost (q y) a :=
      mul_left_cancel₀ hy.ne' (eq y (mem_univ y))
    exact hb.symm.le.trans (finiteArgmin_le _ _)
  · rintro ⟨b, hb⟩
    apply le_antisymm
    · apply (finiteArgmin_le (risk cost r) b).trans
      rw [hf]
      refine sum_le_sum fun y _ ↦ ?_
      rcases (m.nonneg y).eq_or_lt with hz | hz
      · rw [← hz, zero_mul, zero_mul]
      exact mul_le_mul_of_nonneg_left (hb y hz _) hz.le
    · rw [hf]
      exact sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (finiteArgmin_le _ _) (m.nonneg y)

/-! ## Two individually uninformative sensors -/

noncomputable def bitPrior : FiniteLaw Bool where
  mass s := if s then 1 / 4 else 3 / 4
  nonneg s := by cases s <;> norm_num
  sum_one := by norm_num

noncomputable def bitTransition : FiniteKernel Bool Bool where
  mass s t := if s = t then 3 / 4 else 1 / 4
  nonneg s t := by split <;> norm_num
  sum_one s := by cases s <;> norm_num

noncomputable def correlated : FiniteKernel Bool (Bool × Bool) where
  mass s xy := if s then (if xy.1 = xy.2 then 1 / 8 else 3 / 8)
    else (if xy.1 = xy.2 then 1 / 2 else 0)
  nonneg s xy := by split <;> split <;> norm_num
  sum_one s := by cases s <;> norm_num [Fintype.sum_prod_type]

/-- The competing sensor has exactly the same two conditional marginals. -/
def independent (K : FiniteKernel S (X × Y)) : FiniteKernel S (X × Y) where
  mass s xy := ((K.row s).fstMarginal.product (K.row s).sndMarginal) xy
  nonneg s xy := ((K.row s).fstMarginal.product (K.row s).sndMarginal).nonneg xy
  sum_one s := ((K.row s).fstMarginal.product (K.row s).sndMarginal).sum_one

theorem same_marginals (J : FiniteKernel S (X × Y)) (s : S) :
    ((independent J).row s).fstMarginal = (J.row s).fstMarginal ∧
    ((independent J).row s).sndMarginal = (J.row s).sndMarginal :=
  ⟨FiniteLaw.product_fstMarginal _ _, FiniteLaw.product_sndMarginal _ _⟩

/-- The two marginal laws are fair in either state. -/
theorem fair_coordinates (s x : Bool) :
    (correlated.row s).fstMarginal x = 1 / 2 ∧ (correlated.row s).sndMarginal x = 1 / 2 := by
  cases s <;> cases x <;> norm_num [FiniteLaw.fstMarginal, FiniteLaw.sndMarginal,
    FiniteKernel.row, correlated]

/-- A single disagreement identifies the hidden bit with certainty.
Replacing the conditional joint by the product of its marginals leaves
the filter at the prediction and reverses the preferred guess. -/
theorem disagreement :
    ∃ (h : 0 < forwardEvidence bitPrior bitTransition correlated (true, false))
      (k : 0 < forwardEvidence bitPrior bitTransition (independent correlated) (true, false)),
      forwardEvidence bitPrior bitTransition correlated (true, false) = 9 / 64 ∧
      forwardFilter bitPrior bitTransition correlated (true, false) h true = 1 ∧
      forwardFilter bitPrior bitTransition (independent correlated) (true, false) k true = 3 / 8 := by
  norm_num [forwardEvidence, forwardPrediction, forwardFilter, FiniteKernel.posterior,
    FiniteKernel.predictive_mass, independent, FiniteLaw.product, FiniteLaw.fstMarginal,
    FiniteLaw.sndMarginal, FiniteKernel.row, correlated, bitPrior, bitTransition]

end FEPComposed.MultivariateFilter
