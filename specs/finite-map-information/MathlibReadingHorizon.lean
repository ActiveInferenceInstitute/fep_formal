import MathlibRepeatedObservation

/-!
# Information from a finite sequence of erasure readings

A sequence of length `n` is a function on `Fin n`. Fresh readings use a
product of conditional probabilities at the same truth. A recorder can also
copy its first reading into every slot. Projection recovers the source reading
from any positive number of copies.
-/

namespace FEP.ReadingHorizon

open FEP FEP.NativeBlanket FEP.RepeatedObservation MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/-- A product of finite measurement kernels at a common truth. At horizon
zero the only transcript is the empty function, with probability one. -/
def independent {Θ X : Type*} [Fintype Θ] [Fintype X]
    (read : Fin n → FiniteKernel Θ X) : FiniteKernel Θ (Fin n → X) where
  mass t xs := ∏ i, read i t (xs i)
  nonneg t xs := Finset.prod_nonneg fun i _ => (read i).nonneg t (xs i)
  sum_one t := by
    rw [← Fintype.prod_sum]
    simp only [FiniteKernel.sum_one, Finset.prod_const_one]

/-- Native mass of each whole transcript, including the empty transcript. -/
theorem independent_atom {Θ X : Type*} [Fintype Θ] [Fintype X]
    [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (read : Fin n → FiniteKernel Θ X) (t : Θ) (xs : Fin n → X) :
    embeddedKernel (independent read) t {xs} = ∏ i, embeddedKernel (read i) t {xs i} := by
  simp only [embeddedKernel_apply_singleton]
  exact ENNReal.ofReal_prod_of_nonneg (s := Finset.univ) (fun i _ => (read i).nonneg t (xs i))

section Prefix

variable {Θ X : Type*} [Fintype Θ] [Fintype X]
  [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ] [MeasurableSpace X] [DiscreteMeasurableSpace X]

private theorem split_last (read : Fin (n + 1) → FiniteKernel Θ X) :
    (embeddedKernel (independent read)).map (Fin.snocEquiv (fun _ : Fin (n + 1) => X)).symm =
      embeddedKernel (read (Fin.last n)) ×ₖ
        embeddedKernel (independent (fun i : Fin n => read i.castSucc)) := by
  classical
  let e := Fin.snocEquiv (fun _ : Fin (n + 1) => X)
  apply Kernel.ext
  intro t
  apply Measure.ext_of_singleton
  rintro ⟨x, xs⟩
  rw [Kernel.map_apply' _ (measurable_of_countable _) _ (measurableSet_singleton _)]
  have hpre : e.symm ⁻¹' {(x, xs)} = {e (x, xs)} := by ext a; simp [e.symm_apply_eq]
  rw [hpre, independent_atom, show ({(x, xs)} : Set (X × (Fin n → X))) = {x} ×ˢ {xs} by ext; simp,
    Kernel.prod_apply_prod, independent_atom, Fin.prod_univ_castSucc]
  simp [e, mul_comm]

/-- Discarding the last coordinate retrieves the native law of the prefix. -/
theorem forget_last (read : Fin (n + 1) → FiniteKernel Θ X) :
    (embeddedKernel (independent read)).map (fun xs i => xs i.castSucc) =
      embeddedKernel (independent (fun i : Fin n => read i.castSucc)) := by
  let e := Fin.snocEquiv (fun _ : Fin (n + 1) => X)
  change (embeddedKernel (independent read)).map (Prod.snd ∘ e.symm) = _
  rw [Kernel.map_comp_right _ (measurable_of_countable _) measurable_snd, ← Kernel.snd_eq,
    split_last, Kernel.snd_prod]

/-- For any sequence of finite measurements on the same truth, taking more
conditionally independent readings can only decrease the optimal risk.
The action space, prior measure, and extended nonnegative loss are arbitrary. -/
theorem schedule_risk_antitone {A : Type*} [MeasurableSpace A] (schedule : ℕ → FiniteKernel Θ X)
    (loss : Θ → A → ℝ≥0∞) (π : Measure Θ) :
    Antitone fun n => bayesRisk loss
      (embeddedKernel (independent (fun i : Fin n => schedule i.val))) π := by
  apply antitone_nat_of_succ_le
  intro k
  let read (i : Fin (k + 1)) := schedule i.val
  change bayesRisk loss (embeddedKernel (independent read)) π ≤
    bayesRisk loss (embeddedKernel (independent (fun i : Fin k => read i.castSucc))) π
  rw [← forget_last read]
  exact bayesRisk_le_bayesRisk_map _ _ _ (measurable_of_countable _)

end Prefix

/-- Repeating one realized measurement in every slot, with no fresh draws. -/
def copies {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X] (P : Kernel Θ X) (n : ℕ) :
    Kernel Θ (Fin n → X) :=
  Kernel.deterministic (fun x _ => x) (Measurable.of_eval fun _ => measurable_id) ∘ₖ P

/-- With at least one slot a copy transcript and the underlying sensor have
identical native Bayes risk for every prior and loss. -/
theorem copies_succ_risk {Θ X A : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace A]
    (P : Kernel Θ X) (n : ℕ) (loss : Θ → A → ℝ≥0∞) (π : Measure Θ) :
    bayesRisk loss (copies P (n + 1)) π = bayesRisk loss P π := by
  apply le_antisymm _ (bayesRisk_le_bayesRisk_comp _ _ _ _)
  calc _ ≤ _ := bayesRisk_le_bayesRisk_comp loss (copies P (n + 1)) π
                  (Kernel.deterministic (fun x => x (0 : Fin (n + 1))) (measurable_pi_apply _))
       _ = _ := by
           rw [copies, ← Kernel.comp_assoc, Kernel.deterministic_comp_deterministic]
           change bayesRisk loss (Kernel.id ∘ₖ P) π = _
           rw [Kernel.id_comp]

/-- All possible transcripts apart from the all-erasure transcript identify
at most one truth. The class-specific chances of all erasures are products
of the per-reading probabilities, which can differ across sensors and truths. -/
theorem independent_risk (read : Fin n → FiniteKernel (Fin 3) (Fin 3))
    (reveals : ∀ i x, x ≠ 2 → read i 0 x = 0 ∨ read i 1 x = 0) :
    bayesRisk HalfErasure.loss (embeddedKernel (independent read)) HalfErasure.prior =
      min (∏ i, ENNReal.ofReal (read i 0 2)) (∏ i, ENNReal.ofReal (read i 1 2)) * (1 / 2) := by
  classical
  rw [HalfErasure.risk_of_single_ambiguous_reading _ (fun _ => 2)]
  · rw [independent_atom, independent_atom]
    simp only [embeddedKernel_apply_singleton]
  · intro xs h
    obtain ⟨i, hi⟩ : ∃ i, xs i ≠ 2 := by
      by_contra! hall
      exact h (funext hall)
    rcases reveals i (xs i) hi with hz | hz
    · left
      rw [independent_atom, Finset.prod_eq_zero_iff]
      exact ⟨i, Finset.mem_univ _, by rw [embeddedKernel_apply_singleton, hz, ENNReal.ofReal_zero]⟩
    · right
      rw [independent_atom, Finset.prod_eq_zero_iff]
      exact ⟨i, Finset.mem_univ _, by rw [embeddedKernel_apply_singleton, hz, ENNReal.ofReal_zero]⟩

abbrev Rate := Set.Icc (0 : ℝ) 1

/-- A sensor reveals truth 0 or 1, or reports erasure (slot 2). The third
truth has zero prior probability and may use any supplied observation law. -/
def erasureSensor (rate : Bool → Rate) (fallback : FiniteLaw (Fin 3)) : FiniteKernel (Fin 3) (Fin 3) where
  mass t x := if t = 2 then fallback x else
    if x = 2 then (rate (decide (t = 1)) : ℝ) else if x = t then 1 - rate (decide (t = 1)) else 0
  nonneg t x := by
    split
    · exact fallback.nonneg _
    · split
      · exact (rate _).property.1
      · split
        · exact sub_nonneg.mpr (rate _).property.2
        · exact le_rfl
  sum_one t := by
    by_cases ht : t = 2
    · simpa only [ht, ite_true] using fallback.sum_one
    · fin_cases t <;> norm_num [Fin.sum_univ_succ] at *

private theorem sensor_erases (rate : Bool → Rate) (fallback : FiniteLaw (Fin 3)) :
    erasureSensor rate fallback 0 2 = (rate false : ℝ) ∧
      erasureSensor rate fallback 1 2 = (rate true : ℝ) := by
  norm_num [erasureSensor]

private theorem sensor_reveals (rate : Bool → Rate) (fallback : FiniteLaw (Fin 3))
    (x : Fin 3) (h : x ≠ 2) :
    erasureSensor rate fallback 0 x = 0 ∨ erasureSensor rate fallback 1 x = 0 := by
  fin_cases x <;> norm_num [erasureSensor] at *

/-- Repeated fresh measurements may have different erasure rates under the
two truths. At depth zero both powers are one, even at a zero erasure rate. -/
theorem fresh_risk (rate : Bool → Rate) (fallback : FiniteLaw (Fin 3)) (n : ℕ) :
    bayesRisk HalfErasure.loss (embeddedKernel (independent (n := n) (fun _ => erasureSensor rate fallback)))
        HalfErasure.prior =
      min ((ENNReal.ofReal (rate false)) ^ n) ((ENNReal.ofReal (rate true)) ^ n) * (1 / 2) := by
  rw [independent_risk _ (fun _ => sensor_reveals rate fallback)]
  simp [(sensor_erases rate fallback).1, (sensor_erases rate fallback).2]

/-- The constant-law erasure model has Bayes error e^n/2 after n fresh measurements. -/
theorem fresh_common_rate (e : Rate) (fallback : FiniteLaw (Fin 3)) (n : ℕ) :
    bayesRisk HalfErasure.loss
        (embeddedKernel (independent (n := n) (fun _ => erasureSensor (fun _ => e) fallback)))
        HalfErasure.prior = (ENNReal.ofReal e) ^ n / 2 := by
  rw [fresh_risk, min_self, one_div, div_eq_mul_inv]

/-- Copying the reported symbol any positive number of times has the same
error as observing it once, including with class-dependent erasure rates. -/
theorem copied_risk (rate : Bool → Rate) (fallback : FiniteLaw (Fin 3)) (n : ℕ) :
    bayesRisk HalfErasure.loss (copies (embeddedKernel (erasureSensor rate fallback)) (n + 1))
        HalfErasure.prior = min (ENNReal.ofReal (rate false)) (ENNReal.ofReal (rate true)) * (1 / 2) := by
  rw [copies_succ_risk, HalfErasure.risk_of_single_ambiguous_reading _ 2]
  · simp only [embeddedKernel_apply_singleton, (sensor_erases rate fallback).1, (sensor_erases rate fallback).2]
  · intro x hx
    rcases sensor_reveals rate fallback x hx with h | h
    · left
      rw [embeddedKernel_apply_singleton, h, ENNReal.ofReal_zero]
    · right
      rw [embeddedKernel_apply_singleton, h, ENNReal.ofReal_zero]

/-- More independent readings weakly lower the Bayes error at every pair of
depths, including the zero-information starting point. -/
theorem fresh_risk_antitone (rate : Bool → Rate) (fallback : FiniteLaw (Fin 3)) :
    Antitone fun n => bayesRisk HalfErasure.loss
      (embeddedKernel (independent (n := n) (fun _ => erasureSensor rate fallback))) HalfErasure.prior :=
  schedule_risk_antitone (fun _ => erasureSensor rate fallback) HalfErasure.loss HalfErasure.prior

/-- For a common erasure probability e, retaining more copies keeps error at e/2. -/
theorem copied_common_rate (e : Rate) (fallback : FiniteLaw (Fin 3)) (n : ℕ) :
    bayesRisk HalfErasure.loss (copies (embeddedKernel (erasureSensor (fun _ => e) fallback)) (n + 1))
        HalfErasure.prior = ENNReal.ofReal e / 2 := by
  rw [copied_risk, min_self, one_div, div_eq_mul_inv]

#print axioms independent_atom
#print axioms forget_last
#print axioms schedule_risk_antitone
#print axioms copies_succ_risk
#print axioms independent_risk
#print axioms fresh_risk
#print axioms fresh_common_rate
#print axioms copied_risk
#print axioms fresh_risk_antitone
#print axioms copied_common_rate

end

end FEP.ReadingHorizon
