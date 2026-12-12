import MathlibRepeatedObservation
import PaidReading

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

/-! ## Adaptive paid readings and optimal stopping -/

namespace FEP.ReadingHorizon

noncomputable section

/-- The state h may encode the whole observed history. The legal menu, fresh
channel, price and next history depend only on information available then.
A sensor may be disabled by omitting it from the menu. -/
structure Menu (Θ A S Y H : Type) [Fintype Θ] [Fintype Y] where
  available : H → Finset S
  price : H → S → ℝ
  channel : H → S → FiniteKernel Θ Y
  next : H → S → Y → H
  loss : Θ → A → ℝ
  price_nonneg : ∀ h s, 0 ≤ price h s
  loss_nonneg : ∀ θ a, 0 ≤ loss θ a

namespace Menu

variable {Θ A S Y H : Type} [Fintype Θ] [Fintype Y]
variable (M : Menu Θ A S Y H)

/-- Finite history-dependent trees. A purchase records its legality and a
separate subtree for every possible report, including null branches. -/
def Tree : ℕ → H → Type
  | 0, _ => A
  | n + 1, h => A ⊕ Σ s : M.available h, (y : Y) → Tree n (M.next h s y)

def stop : (n : ℕ) → (h : H) → A → M.Tree n h
  | 0, _, a => a
  | _ + 1, _, a => .inl a

def buy (n : ℕ) (h : H) (s : M.available h)
    (child : (y : Y) → M.Tree n (M.next h s y)) : M.Tree (n+1) h :=
  Sum.inr ⟨s, child⟩

/-- Conditional expected cost when the fixed hidden truth is θ. -/
def cost : (n : ℕ) → (h : H) → M.Tree n h → Θ → ℝ
  | 0, _, a, θ => M.loss θ a
  | _ + 1, _, .inl a, θ => M.loss θ a
  | n + 1, h, .inr ⟨s, f⟩, θ =>
      M.price h s + ∑ y, M.channel h s θ y * cost n (M.next h s y) (f y) θ

/-- Scores use mass units. There is no division by branch evidence. -/
def score (n : ℕ) (h : H) (w : Θ → ℝ) (tree : M.Tree n h) : ℝ :=
  ∑ θ, w θ * M.cost n h tree θ

def branch (h : H) (w : Θ → ℝ) (s : S) (y : Y) : Θ → ℝ :=
  fun θ => w θ * M.channel h s θ y

theorem score_stop (n : ℕ) (h : H) (w : Θ → ℝ) (a : A) :
    M.score n h w (M.stop n h a) = ∑ θ, w θ * M.loss θ a := by
  cases n <;> simp only [score, stop, cost]

theorem score_buy (n : ℕ) (h : H) (w : Θ → ℝ) (s : M.available h)
    (f : (y : Y) → M.Tree n (M.next h s y)) :
    M.score (n+1) h w (M.buy n h s f) =
      M.price h s * ∑ θ, w θ +
      ∑ y, M.score n (M.next h s y) (M.branch h w s y) (f y) := by
  simp only [score, buy, cost, branch, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, mul_comm _ (M.price h s)]
  simp_rw [Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm (f := fun θ y =>
    w θ * (M.channel h s θ y * M.cost n (M.next h s y) (f y) θ))]

variable [Fintype A] [Nonempty A]

omit [Nonempty A] in
theorem tree_finite (n : ℕ) (h : H) : Finite (M.Tree n h) := by
  induction n generalizing h with
  | zero => exact inferInstanceAs (Finite A)
  | succ n ih =>
    let _ : ∀ a : H, Finite (M.Tree n a) := ih
    rw [Tree]
    infer_instance

private theorem exists_optimum (n : ℕ) (h : H) (w : Θ → ℝ) :
    ∃ tree : M.Tree n h, ∀ t, M.score n h w tree ≤ M.score n h w t := by
  let _ := @Fintype.ofFinite (M.Tree n h) (M.tree_finite n h)
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨tree, _, hBest⟩ := Finset.univ.exists_min_image (M.score n h w)
    ⟨M.stop n h a, Finset.mem_univ _⟩
  exact ⟨tree, fun t => hBest t (Finset.mem_univ _)⟩

def optimal (n : ℕ) (h : H) (w : Θ → ℝ) : M.Tree n h :=
  Classical.choose (M.exists_optimum n h w)

def value (n : ℕ) (h : H) (w : Θ → ℝ) : ℝ :=
  M.score n h w (M.optimal n h w)

/-- A finite lower envelope of linear functions of the initial weights. -/
theorem optimal_attains (n : ℕ) (h : H) (w : Θ → ℝ) :
    IsLeast (Set.range (M.score n h w)) (M.value n h w) := by
  refine ⟨⟨M.optimal n h w, rfl⟩, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact Classical.choose_spec (M.exists_optimum n h w) t

theorem value_le_score (n : ℕ) (h : H) (w : Θ → ℝ) (tree : M.Tree n h) :
    M.value n h w ≤ M.score n h w tree :=
  (M.optimal_attains n h w).2 (Set.mem_range_self tree)

theorem value_zero_weights (n : ℕ) (h : H) : M.value n h 0 = 0 := by
  simp [value, score]

omit [Fintype A] [Nonempty A] in
private theorem score_smul (n : ℕ) (h : H) (w : Θ → ℝ) (c : ℝ) (tree : M.Tree n h) :
    M.score n h (c • w) tree = c * M.score n h w tree := by
  simp only [score, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- The same finite family of linear forms works for every weight vector.
Its coefficients are conditional costs of individual legal trees. -/
theorem linear_envelope (n : ℕ) (h : H) :
    ∃ L : Finset (Θ → ℝ), ∀ w,
      IsLeast ((fun u => ∑ θ, w θ * u θ) '' (↑L : Set (Θ → ℝ))) (M.value n h w) := by
  classical
  let _ := @Fintype.ofFinite (M.Tree n h) (M.tree_finite n h)
  refine ⟨Finset.univ.image (M.cost n h), ?_⟩
  intro w
  refine ⟨⟨M.cost n h (M.optimal n h w), ?_, rfl⟩, ?_⟩
  · exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hu
    exact M.value_le_score _ _ _ t

theorem value_homogeneous (n : ℕ) (h : H) (w : Θ → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    M.value n h (c • w) = c * M.value n h w := by
  apply le_antisymm
  · exact (M.value_le_score _ _ _ (M.optimal n h w)).trans_eq (M.score_smul _ _ _ _ _)
  · change c * M.value n h w ≤ M.score n h (c • w) (M.optimal n h (c • w))
    rw [M.score_smul]
    exact mul_le_mul_of_nonneg_left (M.value_le_score _ _ _ _) hc

theorem value_concave (n : ℕ) (h : H) : ConcaveOn ℝ (Set.Ici 0) (M.value n h) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x _ y _ a b ha hb _
  let t := M.optimal n h (a • x + b • y)
  have hSum : M.value n h (a • x + b • y) = a * M.score n h x t + b * M.score n h y t := by
    change M.score n h _ t = _
    simp only [score, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, add_mul,
      Finset.sum_add_distrib, mul_assoc]
  rw [hSum, smul_eq_mul, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (M.value_le_score _ _ _ _) ha)
    (mul_le_mul_of_nonneg_left (M.value_le_score _ _ _ _) hb)

/-- The root purchase price is charged once per unit input mass. -/
def purchase (n : ℕ) (h : H) (w : Θ → ℝ) (s : S) : ℝ :=
  M.price h s * (∑ θ, w θ) + ∑ y, M.value n (M.next h s y) (M.branch h w s y)

theorem horizon_zero (h : H) (w : Θ → ℝ) :
    M.value 0 h w = Finset.univ.inf' Finset.univ_nonempty (fun a => ∑ θ, w θ * M.loss θ a) := by
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun a _ => ?_
    exact (M.value_le_score _ _ _ (M.stop 0 h a)).trans_eq (M.score_stop _ _ _ _)
  · let a : A := M.optimal 0 h w
    exact Finset.inf'_le (fun b : A => ∑ θ, w θ * M.loss θ b) (Finset.mem_univ a)

/-- Dynamic programming on the legal menu with an unconditional stop option. -/
theorem bellman (n : ℕ) (h : H) (w : Θ → ℝ) :
    IsLeast (insert (M.value 0 h w) (M.purchase n h w '' (↑(M.available h) : Set S)))
      (M.value (n+1) h w) := by
  have hStop : M.value (n+1) h w ≤ M.value 0 h w := by
    let a : A := M.optimal 0 h w
    exact (M.value_le_score _ _ _ (M.stop (n+1) h a)).trans_eq (M.score_stop _ _ _ _)
  have hBuy (s : M.available h) : M.value (n+1) h w ≤ M.purchase n h w s := by
    let child := fun y => M.optimal n (M.next h s y) (M.branch h w s y)
    exact (M.value_le_score _ _ _ (M.buy n h s child)).trans_eq (M.score_buy _ _ _ _ _)
  constructor
  · let t : A ⊕ Σ s : M.available h, (y : Y) → M.Tree n (M.next h s y) := M.optimal (n+1) h w
    have he : M.value (n+1) h w = M.score (n+1) h w t := rfl
    clear_value t
    rcases t with a | ⟨s,f⟩
    · exact Or.inl (le_antisymm hStop (he.symm ▸ M.value_le_score 0 h w (M.stop 0 h a)))
    · refine Or.inr ⟨s.val, s.property, le_antisymm ?_ (hBuy s)⟩
      rw [he]
      change _ ≤ M.score (n+1) h w (M.buy n h s f)
      rw [M.score_buy]
      exact add_le_add le_rfl (Finset.sum_le_sum fun y _ => M.value_le_score _ _ _ _)
  · rintro x (rfl | ⟨s, hs, rfl⟩)
    · exact hStop
    · exact hBuy ⟨s, hs⟩

omit [Fintype A] [Nonempty A] in
theorem cost_nonneg (n : ℕ) (h : H) (tree : M.Tree n h) (θ : Θ) : 0 ≤ M.cost n h tree θ := by
  induction n generalizing h with
  | zero => exact M.loss_nonneg θ tree
  | succ n ih =>
    change A ⊕ Σ s : M.available h, (y : Y) → M.Tree n (M.next h s y) at tree
    rcases tree with a | ⟨s,f⟩
    · exact M.loss_nonneg θ a
    · exact add_nonneg (M.price_nonneg h s)
        (Finset.sum_nonneg fun y _ => mul_nonneg ((M.channel h s).nonneg θ y) (ih _ (f y)))

theorem value_nonneg (n : ℕ) (h : H) (w : Θ → ℝ) (hw : ∀ i, 0 ≤ w i) : 0 ≤ M.value n h w :=
  Finset.sum_nonneg fun θ _ => mul_nonneg (hw θ) (M.cost_nonneg _ _ _ θ)

theorem empty_menu (n : ℕ) (h : H) (w : Θ → ℝ) (he : M.available h = ∅) :
    M.value (n+1) h w = M.value 0 h w := by
  simpa [he] using (M.bellman n h w).1

theorem singleton_menu (n : ℕ) (h : H) (w : Θ → ℝ) (s : S) (hs : M.available h = {s}) :
    M.value (n+1) h w = min (M.value 0 h w) (M.purchase n h w s) := by
  have hB := M.bellman n h w
  rw [hs, Finset.coe_singleton, Set.image_singleton] at hB
  refine le_antisymm (le_min (hB.2 (by simp)) (hB.2 (by simp))) ?_
  rcases hB.1 with he | he
  · exact (min_le_left _ _).trans_eq he.symm
  · exact (min_le_right _ _).trans_eq (Set.mem_singleton_iff.mp he).symm

theorem pair_menu [DecidableEq S] (n : ℕ) (h : H) (w : Θ → ℝ) (s r : S)
    (hs : M.available h = {s,r}) :
    M.value (n+1) h w = min (M.value 0 h w) (min (M.purchase n h w s) (M.purchase n h w r)) := by
  have hB := M.bellman n h w
  rw [hs, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton] at hB
  refine le_antisymm (le_min (hB.2 (by simp)) (le_min (hB.2 (by simp)) (hB.2 (by simp)))) ?_
  rcases hB.1 with he | he | he
  · exact (min_le_left _ _).trans_eq he.symm
  · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_eq he.symm
  · exact ((min_le_right _ _).trans (min_le_right _ _)).trans_eq (Set.mem_singleton_iff.mp he).symm

theorem binary_report (N : Menu Θ Bool S Y H) (h : H) (w : Θ → ℝ) :
    N.value 0 h w = min (∑ θ, w θ * N.loss θ true) (∑ θ, w θ * N.loss θ false) := by
  rw [N.horizon_zero]
  refine le_antisymm (le_min (Finset.inf'_le _ (Finset.mem_univ true))
    (Finset.inf'_le _ (Finset.mem_univ false))) (Finset.le_inf' _ _ ?_)
  intro a _
  cases a
  · exact min_le_right _ _
  · exact min_le_left _ _

end Menu

namespace TicketMenu

open FEP.FiniteMAP.ReadingSchedule FEP.FiniteMAP.PaidReading

/-- Normalize each occupied or empty ticket cell independently of a prior. -/
def reading (s : Sensor) : FiniteKernel Bool (Option Bool) where
  mass t y := (s.count t y : ℝ) / s.tickets
  nonneg _ _ := by positivity
  sum_one t := by
    have hs : 0 < (s.tickets : ℝ) := Nat.cast_pos.mpr s.positive
    have hCount : ∑ y, s.count t y = s.tickets := by
      have hb := s.bounded t
      cases t <;> simp [Fintype.sum_option, Sensor.count] at * <;> omega
    rw [← Finset.sum_div, ← Nat.cast_sum, hCount, div_self hs.ne']

def schedule (penalty : Bool → ℕ) : Menu Bool Bool Unit (Option Bool) (List Offer) where
  available
    | [] => ∅
    | _ :: _ => {()}
  price os _ := match os with
    | [] => 0
    | o :: _ => o.price
  channel os _ := match os with
    | [] => FiniteKernel.deterministic some
    | o :: _ => reading o.sensor
  next os _ _ := os.tail
  loss θ a := if θ = a then 0 else penalty θ
  price_nonneg os _ := by cases os <;> simp
  loss_nonneg θ a := by split <;> positivity

def weights (p q : ℕ) (θ : Bool) : ℝ := if θ then q else p

variable (penalty : Bool → ℕ)

/-- Every legal real-valued policy tree for the singleton schedule gives
an integer policy on exactly the same reading histories. -/
def toPolicy : (os : List Offer) → (schedule penalty).Tree os.length os → Policy os.length
  | [], a => .report a
  | _ :: _, .inl a => .report a
  | _ :: os, .inr ⟨_, f⟩ =>
      .buy (toPolicy os (f none)) (toPolicy os (f (some false))) (toPolicy os (f (some true)))

theorem toPolicy_surjective (os : List Offer) : Function.Surjective (toPolicy penalty os) := by
  induction os with
  | nil =>
    intro policy
    cases policy with
    | report a => exact ⟨a, rfl⟩
  | cons o os ih =>
    intro policy
    cases policy with
    | report a => exact ⟨Sum.inl a, rfl⟩
    | buy blank zero one =>
      obtain ⟨b, hb⟩ := ih blank
      obtain ⟨z, hz⟩ := ih zero
      obtain ⟨u, hu⟩ := ih one
      let f : Option Bool → (schedule penalty).Tree os.length os
        | none => b
        | some false => z
        | some true => u
      refine ⟨(schedule penalty).buy os.length (o :: os) ⟨(), by simp [schedule]⟩ f, ?_⟩
      change Policy.buy (toPolicy penalty os b) (toPolicy penalty os z) (toPolicy penalty os u) = _
      rw [hb, hz, hu]

private theorem rescale_branch (o : Offer) (os : List Offer) (p q : ℕ) (y : Option Bool) :
    (o.sensor.tickets : ℝ) • (schedule penalty).branch (o :: os) (weights p q) () y =
      weights (p * o.sensor.count false y) (q * o.sensor.count true y) := by
  have h : 0 < (o.sensor.tickets : ℝ) := Nat.cast_pos.mpr o.sensor.positive
  funext θ
  cases θ <;> simp [schedule, Menu.branch, reading, weights] <;> field_simp

private theorem score_report (os : List Offer) (p q : ℕ) (a : Bool) :
    (schedule penalty).score os.length os (weights p q) ((schedule penalty).stop os.length os a) =
      (mistake penalty p q a : ℝ) := by
  rw [Menu.score_stop]
  cases a <;> simp [weights, schedule, mistake]

/-- Exact cost agreement for every policy and starting mass, including
zero weights. The denominator is the remaining product of ticket counts. -/
theorem score_scale (os : List Offer) (p q : ℕ) (t : (schedule penalty).Tree os.length os) :
    (schedule penalty).score os.length os (weights p q) t * (scale os : ℝ) =
      (score penalty os p q (toPolicy penalty os t) : ℝ) := by
  induction os generalizing p q with
  | nil =>
    change Bool at t
    rw [scale, Nat.cast_one, mul_one]
    exact score_report penalty [] p q t
  | cons o os ih =>
    let M := schedule penalty
    change Bool ⊕ Σ s : M.available (o :: os), (y : Option Bool) →
      M.Tree os.length (M.next (o :: os) s y) at t
    rcases t with a | ⟨s, f⟩
    · have h := score_report penalty (o :: os) p q a
      exact (congrArg (fun z : ℝ => z * (scale (o :: os) : ℝ)) h).trans
        (Nat.cast_mul _ _).symm
    · let child : Option Bool → M.Tree os.length os := f
      have hChild (y : Option Bool) :
          M.score os.length os (M.branch (o :: os) (weights p q) () y) (child y) *
            (scale (o :: os) : ℝ) =
          (score penalty os (p * o.sensor.count false y) (q * o.sensor.count true y)
            (toPolicy penalty os (child y)) : ℝ) := by
        rw [scale, Nat.cast_mul, ← mul_assoc, mul_comm _ (o.sensor.tickets : ℝ),
          ← Menu.score_smul, rescale_branch]
        exact ih _ _ _
      change M.score (os.length + 1) (o :: os) _ (M.buy os.length (o :: os) s f) *
        (scale (o :: os) : ℝ) = _
      rw [M.score_buy, add_mul, Finset.sum_mul]
      have hBranches :
          (∑ y, M.score os.length (M.next (o :: os) s y)
            (M.branch (o :: os) (weights p q) s y) (f y) * (scale (o :: os) : ℝ)) =
          ∑ y, (score penalty os (p * o.sensor.count false y) (q * o.sensor.count true y)
            (toPolicy penalty os (f y)) : ℝ) := Finset.sum_congr rfl fun y _ => hChild y
      rw [hBranches, Fintype.sum_option]
      change (o.price : ℝ) * (∑ θ, weights p q θ) * _ + _ =
        (score penalty (o :: os) p q (.buy (toPolicy penalty os (f none))
          (toPolicy penalty os (f (some false))) (toPolicy penalty os (f (some true)))) : ℝ)
      simp only [score, purchaseCost, Sensor.count, Fintype.sum_bool, weights,
        Bool.false_eq_true, Bool.true_eq_false, mul_zero, Nat.cast_add, Nat.cast_mul,
        ↓reduceIte]
      ring

/-- The minimizing integer stopping policy attains the real-valued Bellman
minimum after division by the exact ticket scale. No prior normalization. -/
theorem optimal_scaled (os : List Offer) (p q : ℕ) :
    (schedule penalty).value os.length os (weights p q) =
      (score penalty os p q (optimal penalty os p q) : ℝ) / scale os := by
  have hs : 0 < (scale os : ℝ) := Nat.cast_pos.mpr (scale_pos os)
  rw [eq_div_iff hs.ne', optimal_attains]
  apply le_antisymm
  · obtain ⟨t, ht⟩ := toPolicy_surjective penalty os (optimal penalty os p q)
    have hT := score_scale penalty os p q t
    rw [ht, optimal_attains] at hT
    exact (mul_le_mul_of_nonneg_right
      ((schedule penalty).value_le_score _ _ _ t) hs.le).trans_eq hT
  · unfold Menu.value
    rw [score_scale]
    exact_mod_cast value_le_score penalty os p q _

end TicketMenu

namespace GroupTarget

/-- A free first observation reveals the group. A paid sensor reports the
target in its own group and a blank otherwise. The menu after the first
reading is either both sensors or the single precommitted one. -/
def experiment (allowed : Finset Bool) (b : ℝ) (hb : 0 ≤ b) :
    Menu (Bool × Bool) Bool Bool (Option Bool) (Option Bool) where
  available h := if h.isSome then allowed else {false}
  price h s := if h.isSome then if s then b else 1/8 else 0
  channel h s := FiniteKernel.deterministic fun θ =>
    if h.isSome then if θ.1 = s then some θ.2 else none else some θ.1
  next _ _ y := y
  loss θ a := if θ.2 = a then 0 else 1
  price_nonneg h s := by cases h <;> cases s <;> norm_num [hb]
  loss_nonneg _ _ := by split <;> norm_num

def fair : Bool × Bool → ℝ := fun _ => 1/4
def group (g : Bool) : Bool × Bool → ℝ := fun θ => if θ.1 = g then 1/4 else 0

variable (allowed : Finset Bool) (b : ℝ) (hb : 0 ≤ b)

private theorem first :
    let M := experiment allowed b hb
    M.value 2 none fair =
      min (1/2) (M.value 1 (some true) (group true) + M.value 1 (some false) (group false)) := by
  let M := experiment allowed b hb
  have hMenu : M.available none = {false} := rfl
  have hGroup (g : Bool) : M.branch none fair false (some g) = group g := by
    funext θ
    simp [Menu.branch, M, experiment, fair, group, FiniteKernel.deterministic]
    by_cases he : g = θ.1
    · simp [he]
    · simp [he, Ne.symm he]
  have hNull : M.branch none fair false none = 0 := by
    funext θ
    simp [Menu.branch, M, experiment, FiniteKernel.deterministic]
  have hStop : M.value 0 none fair = 1/2 := by
    rw [Menu.binary_report]
    norm_num [M, experiment, fair, Fintype.sum_prod_type]
  change M.value (1+1) none fair = _
  rw [M.singleton_menu 1 none fair false hMenu, hStop, Menu.purchase,
    show M.price none false = 0 by rfl, zero_mul, zero_add, Fintype.sum_option,
    hNull, Menu.value_zero_weights, zero_add, Fintype.sum_bool, hGroup, hGroup]
  rfl

private theorem stop_group (g : Bool) :
    (experiment allowed b hb).value 0 (some g) (group g) = 1/4 := by
  rw [Menu.binary_report]
  cases g <;> norm_num [experiment, group, Fintype.sum_prod_type]

private theorem purchase_group (g s : Bool) :
    (experiment allowed b hb).purchase 0 (some g) (group g) s =
      (if s then b else 1/8) * (1/2) + (if g = s then 0 else 1/4) := by
  simp only [Menu.purchase, Fintype.sum_option, Fintype.sum_bool, Menu.binary_report]
  cases g <;> cases s <;>
    norm_num [Menu.branch, experiment, group, FiniteKernel.deterministic, Fintype.sum_prod_type]

/-- Free choice after the group observation gives expected cost 3/16. -/
theorem adaptive_cost :
    (experiment {false,true} (1/4) (by norm_num)).value 2 none fair = 3/16 := by
  let M := experiment {false,true} (1/4) (by norm_num)
  have hPair (g : Bool) := M.pair_menu 0 (some g) (group g) false true rfl
  rw [first, hPair, hPair]
  dsimp only [M]
  norm_num [stop_group, purchase_group, min_def]

/-- A single precommitted sensor still permits stopping after the free read.
The two optimized costs are 5/16 and 3/8. -/
theorem committed_cost (s : Bool) :
    (experiment {s} (1/4) (by norm_num)).value 2 none fair =
      if s then 3/8 else 5/16 := by
  let M := experiment {s} (1/4) (by norm_num)
  have hSingle (g : Bool) := M.singleton_menu 0 (some g) (group g) s rfl
  rw [first, hSingle, hSingle]
  dsimp only [M]
  cases s <;> norm_num [stop_group, purchase_group, min_def]

theorem adaptivity_gap :
    (experiment {false,true} (1/4) (by norm_num)).value 2 none fair <
      min ((experiment {false} (1/4) (by norm_num)).value 2 none fair)
        ((experiment {true} (1/4) (by norm_num)).value 2 none fair) := by
  rw [adaptive_cost, committed_cost, committed_cost]
  norm_num

/-- In group one, a price of 1/2 makes sensor B and stopping both optimal. -/
theorem price_tie :
    let M := experiment {false,true} (1/2) (by norm_num)
    let w := group true
    M.value 1 (some true) w = M.value 0 (some true) w ∧
      M.value 1 (some true) w = M.purchase 0 (some true) w true := by
  let M := experiment {false,true} (1/2) (by norm_num)
  have hPair := M.pair_menu 0 (some true) (group true) false true rfl
  dsimp only
  rw [hPair]
  dsimp only [M]
  norm_num [stop_group, purchase_group, min_def]

end GroupTarget


end

end FEP.ReadingHorizon

#print axioms FEP.ReadingHorizon.Menu.score_stop
#print axioms FEP.ReadingHorizon.Menu.score_buy
#print axioms FEP.ReadingHorizon.Menu.tree_finite
#print axioms FEP.ReadingHorizon.Menu.optimal_attains
#print axioms FEP.ReadingHorizon.Menu.value_le_score
#print axioms FEP.ReadingHorizon.Menu.value_zero_weights
#print axioms FEP.ReadingHorizon.Menu.linear_envelope
#print axioms FEP.ReadingHorizon.Menu.value_homogeneous
#print axioms FEP.ReadingHorizon.Menu.value_concave
#print axioms FEP.ReadingHorizon.Menu.horizon_zero
#print axioms FEP.ReadingHorizon.Menu.bellman
#print axioms FEP.ReadingHorizon.Menu.cost_nonneg
#print axioms FEP.ReadingHorizon.Menu.value_nonneg
#print axioms FEP.ReadingHorizon.Menu.empty_menu
#print axioms FEP.ReadingHorizon.Menu.singleton_menu
#print axioms FEP.ReadingHorizon.Menu.pair_menu
#print axioms FEP.ReadingHorizon.Menu.binary_report
#print axioms FEP.ReadingHorizon.TicketMenu.toPolicy_surjective
#print axioms FEP.ReadingHorizon.TicketMenu.score_scale
#print axioms FEP.ReadingHorizon.TicketMenu.optimal_scaled
#print axioms FEP.ReadingHorizon.GroupTarget.adaptive_cost
#print axioms FEP.ReadingHorizon.GroupTarget.committed_cost
#print axioms FEP.ReadingHorizon.GroupTarget.adaptivity_gap
#print axioms FEP.ReadingHorizon.GroupTarget.price_tie
