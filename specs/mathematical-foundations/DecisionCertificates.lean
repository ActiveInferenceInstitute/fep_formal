import PosteriorSeparation
import PosteriorThresholds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Certificates for minimum binary decision menus

The comparison vector is the difference of two action costs. A signed margin
is conditional on the report. The dual bound applies to all real vectors in
the unit box, even when the witnesses are rational. Repeated edges encode
integer weights in the combinatorial lower bound.
-/

namespace FEP.DecisionCertificates
noncomputable section

variable {X Y I E : Type*} [Fintype X] [Fintype Y]

def score (P : Y → X → ℝ) (a : X → ℝ) (y : Y) : ℝ := ∑ x, P y x * a x

def sign (b : Bool) : ℝ := if b then 1 else -1

def Box (a : X → ℝ) : Prop := ∀ x, |a x| ≤ 1

def Primal (P : Y → X → ℝ) (s : Y → Bool) (a : X → ℝ) (b : ℝ) : Prop :=
  Box a ∧ ∀ y, b ≤ sign (s y) * score P a y

def Dual (P : Y → X → ℝ) (s : Y → Bool) (w : Y → ℝ) (b : ℝ) : Prop :=
  (∀ y, 0 ≤ w y) ∧ (∑ y, w y) = 1 ∧ (∑ x, |∑ y, w y * sign (s y) * P y x|) = b

/-- Every boxed comparison has some signed gap at most the certified bound. -/
def Obstruction (P : Y → X → ℝ) (s : Y → Bool) (b : ℝ) : Prop :=
  ∀ a, Box a → ∃ y, sign (s y) * score P a y ≤ b

variable {P : Y → X → ℝ} {s : Y → Bool} {a : X → ℝ} {b c : ℝ} {w : Y → ℝ}

/-- Real weak duality. The signed average can have negative components. -/
theorem weak_duality (hw : Dual P s w b) (ha : Box a) :
    (∑ y, w y * (sign (s y) * score P a y)) ≤ b := by
  rw [← hw.2.2]
  simp only [score, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  let v := ∑ y, w y * sign (s y) * P y x
  calc
    _ = v * a x := by simp only [v, Finset.sum_mul, mul_assoc]
    _ ≤ |v * a x| := le_abs_self _
    _ ≤ |v| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (ha x)

/-- A zero dual bound excludes a strictly feasible sign pattern. -/
theorem obstruction (hw : Dual P s w b) (hbc : b ≤ c) : Obstruction P s c := by
  intro a ha
  by_contra! h
  have hex : ∃ y, 0 < w y := by
    by_contra! hn
    have hz := Finset.sum_eq_zero (s := Finset.univ)
      (fun y _ => le_antisymm (hn y) (hw.1 y))
    exact zero_ne_one (hz.symm.trans hw.2.1)
  obtain ⟨y, hy⟩ := hex
  have hlt : (∑ i, w i * c) < ∑ i, w i * (sign (s i) * score P a i) :=
    Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (h i).le (hw.1 i))
      ⟨y, Finset.mem_univ _, mul_lt_mul_of_pos_left (h y) hy⟩
  rw [← Finset.sum_mul, hw.2.1, one_mul] at hlt
  exact hlt.not_ge ((weak_duality hw ha).trans hbc)

theorem cut_optimal (hp : Primal P s a b) (hd : Dual P s w b) :
    (∃ y, sign (s y) * score P a y = b) ∧
      ∀ d r, Primal P s d r → r ≤ b := by
  constructor
  · obtain ⟨y, hy⟩ := obstruction hd le_rfl a hp.1
    exact ⟨y, le_antisymm hy (hp.2 y)⟩
  · intro d r h
    obtain ⟨y, hy⟩ := obstruction hd le_rfl d h.1
    exact (h.2 y).trans hy

/-- Strict separation, allowing arbitrary ties on other rows. -/
def Covers (P : Y → X → ℝ) (A : I → X → ℝ) : Prop :=
  ∀ y z, y ≠ z → ∃ i, score P (A i) y * score P (A i) z < 0

def Achieves (P : Y → X → ℝ) (A : I → X → ℝ) (b : ℝ) : Prop :=
  (∀ i, Box (A i)) ∧ Covers P A ∧ ∀ i y, b ≤ |score P (A i) y|

/-- A lexicographic optimum over real comparisons. The count lower bound
does not require bounded comparisons. The margin comparison does. -/
def Optimal [Fintype I] (P : Y → X → ℝ) (A : I → X → ℝ) (b : ℝ) : Prop :=
  Achieves P A b ∧ ∀ (T : Type) [Fintype T] (B : T → X → ℝ), Covers P B →
    Fintype.card I ≤ Fintype.card T ∧
    (Fintype.card T ≤ Fintype.card I → (∀ t, Box (B t)) →
      ∃ t y, |score P (B t) y| ≤ b)

variable {A : I → X → ℝ}

omit [Fintype Y] in
theorem coverage (S : I → Y → Bool) (hb : 0 < b)
    (hp : ∀ i, Primal P (S i) (A i) b)
    (hc : ∀ y z, y ≠ z → ∃ i, S i y ≠ S i z) : Achieves P A b := by
  refine ⟨fun i => (hp i).1, ?_, ?_⟩
  · intro y z h
    obtain ⟨i, hi⟩ := hc y z h
    refine ⟨i, ?_⟩
    have hy := hb.trans_le ((hp i).2 y)
    have hz := hb.trans_le ((hp i).2 z)
    cases ey : S i y <;> cases ez : S i z <;> simp [ey, ez, sign] at hi hy hz
    · exact mul_neg_of_neg_of_pos hy hz
    · exact mul_neg_of_pos_of_neg hy hz
  · intro i y
    refine ((hp i).2 y).trans ?_
    cases h : S i y <;> simp [sign, le_abs_self, neg_le_abs]

def bit (P : Y → X → ℝ) (a : X → ℝ) (y : Y) : Bool := decide (0 < score P a y)

omit [Fintype Y] in
theorem signed_abs (y : Y) : sign (bit P a y) * score P a y = |score P a y| := by
  by_cases h : 0 < score P a y
  · simp [bit, sign, h, abs_of_pos h]
  · simp [bit, sign, h, abs_of_nonpos (le_of_not_gt h)]

omit [Fintype Y] in
theorem codes_injective (hc : Covers P A) :
    Function.Injective (fun y i => bit P (A i) y) := by
  intro y z he
  by_contra h
  obtain ⟨i, hi⟩ := hc y z h
  have eq : bit P (A i) y = bit P (A i) z := congrFun he i
  rcases mul_neg_iff.mp hi with h | h
  · simp [bit, h.1, h.2.not_gt] at eq
  · simp [bit, h.2, h.1.not_gt] at eq

variable [Fintype I]

/-- Even a menu with ties must encode the rows injectively. -/
theorem count_bound (hc : Covers P A) : Fintype.card Y ≤ 2 ^ Fintype.card I := by
  classical
  simpa only [Fintype.card_fun, Fintype.card_bool] using
    Fintype.card_le_of_injective _ (codes_injective hc)

variable [Fintype E]

def load (l r : E → Y) (s : Y → Bool) : ℕ :=
  ∑ e, if s (l e) = s (r e) then 0 else 1

omit [Fintype Y] in
/-- Repeated edges carry multiplicity. Every edge needs at least one cut. -/
theorem packing (l r : E → Y) (he : ∀ e, l e ≠ r e) (hc : Covers P A) :
    Fintype.card E ≤ ∑ i, load l r (bit P (A i)) := by
  classical
  unfold load
  rw [Finset.sum_comm]
  have hcard : Fintype.card E = ∑ _e : E, (1 : ℕ) := by simp
  rw [hcard]
  apply Finset.sum_le_sum
  intro e _
  obtain ⟨i, hi⟩ : ∃ i, bit P (A i) (l e) ≠ bit P (A i) (r e) := by
    by_contra! h
    exact he e (codes_injective hc (funext h))
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, Finset.mem_univ _, by simp [hi]⟩

variable {l r : E → Y} {cap : ℕ}

/-- A cut crossing more than cap weighted pairs cannot improve on b. -/
def Guard (P : Y → X → ℝ) (l r : E → Y) (cap : ℕ) (b : ℝ) : Prop :=
  ∀ s : Y → Bool, load l r s ≤ cap ∨ Obstruction P s b

omit [Fintype Y] [Fintype I] in
theorem guard_of_normalized (y₀ : Y)
    (h : ∀ s : Y → Bool, s y₀ = true → load l r s ≤ cap ∨ Obstruction P s b) :
    Guard P l r cap b := by
  intro s
  by_cases hs : s y₀ = true
  · exact h s hs
  rcases h (fun y => !(s y)) (by simp [hs]) with hsmall | ho
  · exact Or.inl (by simpa [load] using hsmall)
  right
  intro a ha
  obtain ⟨y, hy⟩ := ho (fun x => -a x) (fun x => by simpa using ha x)
  have hn : score P (fun x => -a x) y = -score P a y := by simp [score, Finset.sum_neg_distrib]
  rw [hn] at hy
  refine ⟨y, ?_⟩
  cases he : s y <;> simpa [he, sign] using hy

omit [Fintype Y] in
theorem load_bound (he : ∀ e, l e ≠ r e) (hg : Guard P l r cap b)
    (hc : Covers P A) (ha : ∀ i, Box (A i)) (h : ∀ i y, b < |score P (A i) y|) :
    Fintype.card E ≤ Fintype.card I * cap := by
  have small (i : I) : load l r (bit P (A i)) ≤ cap := by
    rcases hg (bit P (A i)) with hle | ho
    · exact hle
    obtain ⟨y, hy⟩ := ho _ (ha i)
    rw [signed_abs] at hy
    exact False.elim ((h i y).not_ge hy)
  refine (packing l r he hc).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => small i)

/-- A cardinality obstruction and a weighted edge obstruction together
certify lexicographic optimality, without assumptions on the solver. -/
theorem optimal_of_guard (ha : Achieves P A b)
    (hc : 2 ^ (Fintype.card I - 1) < Fintype.card Y)
    (he : ∀ e, l e ≠ r e) (hg : Guard P l r cap b)
    (hsize : Fintype.card I * cap < Fintype.card E) : Optimal P A b := by
  refine ⟨ha, ?_⟩
  intro T _ B hb
  constructor
  · by_contra! hlt
    have hpow := Nat.pow_le_pow_right (show (0 : ℕ) < 2 by decide)
      (show Fintype.card T ≤ Fintype.card I - 1 by omega)
    exact hc.not_ge ((count_bound hb).trans hpow)
  · intro ht hbox
    by_contra! h
    exact hsize.not_ge ((load_bound he hg hb hbox h).trans (Nat.mul_le_mul_right cap ht))

omit [Fintype X] in
/-- Differences in the unit box are precisely those implemented by
two costs in the unit interval. -/
theorem box_iff_loss : Box a ↔ ∃ L : X → Bool → ℝ,
    (∀ x u, L x u ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ x, a x = L x true - L x false := by
  constructor
  · intro h
    refine ⟨fun x u => if u then max (a x) 0 else max (-a x) 0, ?_, ?_⟩
    · intro x u
      obtain ⟨hl, hu⟩ := abs_le.mp (h x)
      cases u <;> simp [Set.mem_Icc, hu, neg_le.mpr hl]
    · intro x
      rcases le_total 0 (a x) with h | h
      · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      · simp [max_eq_left (neg_nonneg.mpr h), max_eq_right h]
  · rintro ⟨L, h, he⟩ x
    rw [he, abs_le]
    obtain ⟨a₁, a₂⟩ := h x true
    obtain ⟨b₁, b₂⟩ := h x false
    constructor <;> linarith

open DecisionRisk JointRiskMargins PosteriorSeparation

omit [Fintype Y] [Fintype I] in
/-- Positive-mass reports may repeat. Only their posterior rows matter. -/
theorem realizes {Z : Type*} [Fintype Z] (p : FiniteLaw X) (K : FiniteKernel X Z)
    (hrows : ∀ z, 0 < K.predictive p z → ∃ y, P y = (posterior p K z).mass)
    (hbox : ∀ i, Box (A i)) (hc : Covers P A) :
    ∃ L : I → X → Bool → ℝ, (∀ i x u, L i x u ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i x, A i x = L i x true - L i x false) ∧ Separates p K L := by
  choose L hL hA using fun i => box_iff_loss.mp (hbox i)
  refine ⟨L, hL, hA, ?_⟩
  have eq (i : I) (z : Z) (y : Y) (hy : P y = (posterior p K z).mass) :
      gap (L i) p K z = K.predictive p z * score P (A i) y := by
    rw [gap, jointRisk_eq (L i) p K (fun _ => p), jointRisk_eq (L i) p K (fun _ => p),
      ← mul_sub]
    simp only [score, hy, hA, mul_sub, Finset.sum_sub_distrib]
    rfl
  rintro z u ⟨hz, hu, hne⟩
  obtain ⟨y, hy⟩ := hrows z hz
  obtain ⟨v, hv⟩ := hrows u hu
  have hd : y ≠ v := by
    rintro rfl
    exact hne (FiniteLaw.ext_mass (hy.symm.trans hv))
  obtain ⟨i, hi⟩ := hc y v hd
  refine ⟨i, mul_neg_iff.mp ?_⟩
  rw [eq i z y hy, eq i u v hv, mul_mul_mul_comm]
  exact mul_neg_of_pos_of_neg (mul_pos hz hu) hi

omit [Fintype Y] in
/-- The score is 1-Lipschitz for row-wise ℓ¹ perturbations. -/
theorem score_lipschitz (P Q : Y → X → ℝ) (y : Y) (ha : Box a) :
    |score P a y - score Q a y| ≤ ∑ x, |P y x - Q y x| := by
  rw [score, score, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro x _
  rw [← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (ha x)

omit [Fintype Y] in
/-- A strictly smaller perturbation than the margin preserves the same words. -/
theorem perturb {Q : Y → X → ℝ} {ε : ℝ} (hp : Primal P s a b)
    (hq : ∀ y, (∑ x, |P y x - Q y x|) ≤ ε) : Primal Q s a (b - ε) := by
  refine ⟨hp.1, ?_⟩
  intro y
  have h := abs_le.mp ((score_lipschitz P Q y hp.1).trans (hq y))
  have h' := hp.2 y
  cases hy : s y <;> simp [sign, hy] at h' ⊢ <;> linarith

/-- No real boxed separating menu of any finite size improves on b. -/
def BestMargin (P : Y → X → ℝ) (A : I → X → ℝ) (b : ℝ) : Prop :=
  Achieves P A b ∧ ∀ (T : Type) [Fintype T] (B : T → X → ℝ), Covers P B →
    (∀ t, Box (B t)) → ∃ t y, |score P (B t) y| ≤ b

omit [Fintype Y] [Fintype I] in
/-- A single hard pair certifies the unrestricted optimum. -/
theorem best_of_pair (ha : Achieves P A b) {y z : Y} (hyz : y ≠ z)
    (h : ∀ s : Y → Bool, s y = true → s z = false → Obstruction P s b) :
    BestMargin P A b := by
  refine ⟨ha, ?_⟩
  intro T _ B hc hbox
  by_contra! hb
  let l : Fin 1 → Y := fun _ => y
  let r : Fin 1 → Y := fun _ => z
  have hg : Guard P l r 0 b := by
    apply guard_of_normalized y
    intro s hs
    cases hz : s z with
    | false => exact Or.inr (h s hs hz)
    | true => exact Or.inl (by simp [load, l, r, hs, hz])
  have hcard := load_bound (fun _ => hyz) hg hc hbox hb
  simp at hcard

open PosteriorThresholds

-- Begin generated decision instances

def linePoints : Fin 5 → Fin 3 → ℝ :=
  ![![0, 1/4, 3/4], ![1/8, 1/4, 5/8], ![1/4, 1/4, 1/2], ![3/8, 1/4, 3/8], ![1/2, 1/4, 1/4]]
def lineOrdered : Fin 4 → Fin 3 → ℝ :=
  ![![-1, -1, 5/11], ![-1, -1, 7/9], ![-1, -1/2, 1], ![-1, 1/2, 1]]

theorem line_best : BestMargin linePoints lineOrdered (1/11) := by
  have h : Achieves linePoints lineOrdered (1/11) := by
    apply coverage ![![true, false, false, false, false], ![true, true, false, false, false], ![true, true, true, false, false], ![true, true, true, true, false]] (by norm_num)
    · intro i
      fin_cases i <;> norm_num [Primal, Box, score, sign, linePoints, lineOrdered,
        Fin.forall_fin_succ, Fin.sum_univ_succ]
    · decide
  apply best_of_pair h (show (0 : Fin 5) ≠ 1 by decide)
  intro s hs ht
  have hd : Dual linePoints s ![5/11, 6/11, 0, 0, 0] (1/11) := by
    norm_num [Dual, linePoints, hs, ht, sign, Fin.forall_fin_succ, Fin.sum_univ_succ]
  exact obstruction hd le_rfl

def squarePoints : Fin 4 → Fin 3 → ℝ :=
  ![![1/8, 1/8, 3/4], ![3/8, 1/8, 1/2], ![3/8, 3/8, 1/4], ![1/8, 3/8, 1/2]]
def squareMenu : Fin 2 → Fin 3 → ℝ :=
  ![![1/3, -1, 1/3], ![-1, 1/3, 1/3]]

-- +++-
theorem squareCut0 :
    Primal squarePoints ![true, true, true, false] ![1, -7/9, 1/9] (1/9) ∧
    Dual squarePoints ![true, true, true, false] ![1/6, 0, 7/18, 4/9] (1/9) := by
  norm_num [Primal, Box, Dual, score, sign, squarePoints, Fin.forall_fin_succ, Fin.sum_univ_succ]

-- ++-+
theorem squareCut1 :
    Primal squarePoints ![true, true, false, true] ![-3/5, -3/5, 1] (1/5) ∧
    Dual squarePoints ![true, true, false, true] ![0, 3/10, 2/5, 3/10] (1/5) := by
  norm_num [Primal, Box, Dual, score, sign, squarePoints, Fin.forall_fin_succ, Fin.sum_univ_succ]

-- ++--
theorem squareCut2 :
    Primal squarePoints ![true, true, false, false] ![1/3, -1, 1/3] (1/6) ∧
    Dual squarePoints ![true, true, false, false] ![1/3, 1/12, 0, 7/12] (1/6) := by
  norm_num [Primal, Box, Dual, score, sign, squarePoints, Fin.forall_fin_succ, Fin.sum_univ_succ]

-- +-++
theorem squareCut3 :
    Primal squarePoints ![true, false, true, true] ![-7/9, 1, 1/9] (1/9) ∧
    Dual squarePoints ![true, false, true, true] ![1/6, 4/9, 7/18, 0] (1/9) := by
  norm_num [Primal, Box, Dual, score, sign, squarePoints, Fin.forall_fin_succ, Fin.sum_univ_succ]

-- +-+-
theorem squareCut4 :
    Primal squarePoints ![true, false, true, false] ![0, 0, 0] (0) ∧
    Dual squarePoints ![true, false, true, false] ![1/4, 1/4, 1/4, 1/4] (0) := by
  norm_num [Primal, Box, Dual, score, sign, squarePoints, Fin.forall_fin_succ, Fin.sum_univ_succ]

-- +--+
theorem squareCut5 :
    Primal squarePoints ![true, false, false, true] ![-1, 1/3, 1/3] (1/6) ∧
    Dual squarePoints ![true, false, false, true] ![1/3, 7/12, 0, 1/12] (1/6) := by
  norm_num [Primal, Box, Dual, score, sign, squarePoints, Fin.forall_fin_succ, Fin.sum_univ_succ]

-- +---
theorem squareCut6 :
    Primal squarePoints ![true, false, false, false] ![-1, -1, 3/5] (1/5) ∧
    Dual squarePoints ![true, false, false, false] ![2/5, 3/5, 0, 0] (1/5) := by
  norm_num [Primal, Box, Dual, score, sign, squarePoints, Fin.forall_fin_succ, Fin.sum_univ_succ]

theorem square_optimal : Optimal squarePoints squareMenu (1/6) := by
  let l : Fin 1 → Fin 4 := ![1]
  let r : Fin 1 → Fin 4 := ![3]
  have hg : Guard squarePoints l r 0 (1/6) := by
    apply guard_of_normalized 0
    intro s hs
    have h : s = ![true, s 1, s 2, s 3] := by
      funext i
      fin_cases i <;> simp [hs]
    rw [h]
    cases s 1 <;> cases s 2 <;> cases s 3
    · exact Or.inl (by norm_num [load, l, r, Fin.sum_univ_succ])
    · exact Or.inr (obstruction squareCut5.2 (by norm_num))
    · exact Or.inl (by norm_num [load, l, r, Fin.sum_univ_succ])
    · exact Or.inr (obstruction squareCut3.2 (by norm_num))
    · exact Or.inr (obstruction squareCut2.2 (by norm_num))
    · exact Or.inl (by norm_num [load, l, r, Fin.sum_univ_succ])
    · exact Or.inr (obstruction squareCut0.2 (by norm_num))
    · exact Or.inl (by norm_num [load, l, r, Fin.sum_univ_succ])
  have ha : Achieves squarePoints squareMenu (1/6) := by
    apply coverage ![![true, true, false, false], ![true, false, false, true]] (by norm_num)
    · intro i
      fin_cases i
      · exact ⟨squareCut2.1.1, fun y => le_trans (by norm_num) (squareCut2.1.2 y)⟩
      · exact ⟨squareCut5.1.1, fun y => le_trans (by norm_num) (squareCut5.1.2 y)⟩
    · decide
  exact optimal_of_guard ha (by norm_num) (by decide) hg (by norm_num)

def nearLinePoints : Fin 5 → Fin 3 → ℝ :=
  ![![0, 1/4, 3/4], ![1/8, 250000000001/1000000000000, 624999999999/1000000000000], ![1/4, 1/4, 1/2], ![3/8, 1/4, 3/8], ![1/2, 1/4, 1/4]]
def nearLineMenu : Fin 3 → Fin 3 → ℝ :=
  ![![-1, 1/2, 1], ![-1, -1, 875000000001/1124999999999], ![999999999989/2999999999995, -1, 200000000001/599999999999]]

-- ++++-
theorem nearLineCut0 :
    Primal nearLinePoints ![true, true, true, true, false] ![-1, 1/2, 1] (1/8) ∧
    Dual nearLinePoints ![true, true, true, true, false] ![0, 0, 0, 1/2, 1/2] (1/8) := by
  norm_num [Primal, Box, Dual, score, sign, nearLinePoints, Fin.forall_fin_succ, Fin.sum_univ_succ]

-- +++-+
theorem nearLineCut1 :
    Primal nearLinePoints ![true, true, true, false, true] ![0, 0, 0] (0) ∧
    Dual nearLinePoints ![true, true, true, false, true] ![1/8, 0, 0, 1/2, 3/8] (0) := by
  norm_num [Primal, Box, Dual, score, sign, nearLinePoints, Fin.forall_fin_succ, Fin.sum_univ_succ]

-- +++--
theorem nearLineCut2 :
    Primal nearLinePoints ![true, true, true, false, false] ![-1, -1/2, 1] (1/8) ∧
    Dual nearLinePoints ![true, true, true, false, false] ![0, 0, 1/2, 1/2, 0] (1/8) := by
  norm_num [Primal, Box, Dual, score, sign, nearLinePoints, Fin.forall_fin_succ, Fin.sum_univ_succ]

-- ++-++
theorem nearLineCut3 :
    Primal nearLinePoints ![true, true, false, true, true] ![0, 0, 0] (0) ∧
    Dual nearLinePoints ![true, true, false, true, true] ![1/6, 0, 1/2, 1/3, 0] (0) := by
  norm_num [Primal, Box, Dual, score, sign, nearLinePoints, Fin.forall_fin_succ, Fin.sum_univ_succ]

-- ++-+-
theorem nearLineCut4 :
    Primal nearLinePoints ![true, true, false, true, false] ![0, 0, 0] (0) ∧
    Dual nearLinePoints ![true, true, false, true, false] ![1/6, 0, 1/2, 1/3, 0] (0) := by
  norm_num [Primal, Box, Dual, score, sign, nearLinePoints, Fin.forall_fin_succ, Fin.sum_univ_succ]

-- ++--+
theorem nearLineCut5 :
    Primal nearLinePoints ![true, true, false, false, true] ![0, 0, 0] (0) ∧
    Dual nearLinePoints ![true, true, false, false, true] ![1/4, 0, 1/2, 0, 1/4] (0) := by
  norm_num [Primal, Box, Dual, score, sign, nearLinePoints, Fin.forall_fin_succ, Fin.sum_univ_succ]

-- ++---
theorem nearLineCut6 :
    Primal nearLinePoints ![true, true, false, false, false] ![-1, -1, 875000000001/1124999999999] (124999999999/1124999999999) ∧
    Dual nearLinePoints ![true, true, false, false, false] ![0, 500000000000/1124999999999, 624999999999/1124999999999, 0, 0] (124999999999/1124999999999) := by
  norm_num [Primal, Box, Dual, score, sign, nearLinePoints, Fin.forall_fin_succ, Fin.sum_univ_succ]

-- +-+++
theorem nearLineCut7 :
    Primal nearLinePoints ![true, false, true, true, true] ![500000000001/1499999999999, -1, 500000000001/1499999999999] (1/1499999999999) ∧
    Dual nearLinePoints ![true, false, true, true, true] ![374999999999/1499999999999, 750000000000/1499999999999, 375000000000/1499999999999, 0, 0] (1/1499999999999) := by
  norm_num [Primal, Box, Dual, score, sign, nearLinePoints, Fin.forall_fin_succ, Fin.sum_univ_succ]

-- +-++-
theorem nearLineCut8 :
    Primal nearLinePoints ![true, false, true, true, false] ![1499999999991/4499999999993, -1, 1500000000007/4499999999993] (1/4499999999993) ∧
    Dual nearLinePoints ![true, false, true, true, false] ![0, 750000000000/4499999999993, 0, 2249999999996/4499999999993, 1499999999997/4499999999993] (1/4499999999993) := by
  norm_num [Primal, Box, Dual, score, sign, nearLinePoints, Fin.forall_fin_succ, Fin.sum_univ_succ]

-- +-+-+
theorem nearLineCut9 :
    Primal nearLinePoints ![true, false, true, false, true] ![0, 0, 0] (0) ∧
    Dual nearLinePoints ![true, false, true, false, true] ![1/8, 0, 0, 1/2, 3/8] (0) := by
  norm_num [Primal, Box, Dual, score, sign, nearLinePoints, Fin.forall_fin_succ, Fin.sum_univ_succ]

-- +-+--
theorem nearLineCut10 :
    Primal nearLinePoints ![true, false, true, false, false] ![999999999989/2999999999995, -1, 200000000001/599999999999] (1/2999999999995) ∧
    Dual nearLinePoints ![true, false, true, false, false] ![0, 150000000000/599999999999, 1499999999997/2999999999995, 749999999998/2999999999995, 0] (1/2999999999995) := by
  norm_num [Primal, Box, Dual, score, sign, nearLinePoints, Fin.forall_fin_succ, Fin.sum_univ_succ]

-- +--++
theorem nearLineCut11 :
    Primal nearLinePoints ![true, false, false, true, true] ![0, 0, 0] (0) ∧
    Dual nearLinePoints ![true, false, false, true, true] ![1/6, 0, 1/2, 1/3, 0] (0) := by
  norm_num [Primal, Box, Dual, score, sign, nearLinePoints, Fin.forall_fin_succ, Fin.sum_univ_succ]

-- +--+-
theorem nearLineCut12 :
    Primal nearLinePoints ![true, false, false, true, false] ![0, 0, 0] (0) ∧
    Dual nearLinePoints ![true, false, false, true, false] ![1/6, 0, 1/2, 1/3, 0] (0) := by
  norm_num [Primal, Box, Dual, score, sign, nearLinePoints, Fin.forall_fin_succ, Fin.sum_univ_succ]

-- +---+
theorem nearLineCut13 :
    Primal nearLinePoints ![true, false, false, false, true] ![0, 0, 0] (0) ∧
    Dual nearLinePoints ![true, false, false, false, true] ![1/4, 0, 1/2, 0, 1/4] (0) := by
  norm_num [Primal, Box, Dual, score, sign, nearLinePoints, Fin.forall_fin_succ, Fin.sum_univ_succ]

-- +----
theorem nearLineCut14 :
    Primal nearLinePoints ![true, false, false, false, false] ![-1, -1, 625000000001/1374999999999] (41666666667/458333333333) ∧
    Dual nearLinePoints ![true, false, false, false, false] ![208333333333/458333333333, 250000000000/458333333333, 0, 0, 0] (41666666667/458333333333) := by
  norm_num [Primal, Box, Dual, score, sign, nearLinePoints, Fin.forall_fin_succ, Fin.sum_univ_succ]

theorem nearLine_optimal : Optimal nearLinePoints nearLineMenu (1/2999999999995) := by
  let l : Fin 7 → Fin 5 := ![0, 0, 1, 2, 2, 3, 3]
  let r : Fin 7 → Fin 5 := ![1, 2, 2, 3, 3, 4, 4]
  have hg : Guard nearLinePoints l r 2 (1/2999999999995) := by
    apply guard_of_normalized 0
    intro s hs
    have h : s = ![true, s 1, s 2, s 3, s 4] := by
      funext i
      fin_cases i <;> simp [hs]
    rw [h]
    cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4
    · exact Or.inl (by norm_num [load, l, r, Fin.sum_univ_succ])
    · exact Or.inr (obstruction nearLineCut13.2 (by norm_num))
    · exact Or.inr (obstruction nearLineCut12.2 (by norm_num))
    · exact Or.inr (obstruction nearLineCut11.2 (by norm_num))
    · exact Or.inr (obstruction nearLineCut10.2 (by norm_num))
    · exact Or.inr (obstruction nearLineCut9.2 (by norm_num))
    · exact Or.inr (obstruction nearLineCut8.2 (by norm_num))
    · exact Or.inl (by norm_num [load, l, r, Fin.sum_univ_succ])
    · exact Or.inl (by norm_num [load, l, r, Fin.sum_univ_succ])
    · exact Or.inr (obstruction nearLineCut5.2 (by norm_num))
    · exact Or.inr (obstruction nearLineCut4.2 (by norm_num))
    · exact Or.inr (obstruction nearLineCut3.2 (by norm_num))
    · exact Or.inl (by norm_num [load, l, r, Fin.sum_univ_succ])
    · exact Or.inr (obstruction nearLineCut1.2 (by norm_num))
    · exact Or.inl (by norm_num [load, l, r, Fin.sum_univ_succ])
    · exact Or.inl (by norm_num [load, l, r, Fin.sum_univ_succ])
  have ha : Achieves nearLinePoints nearLineMenu (1/2999999999995) := by
    apply coverage ![![true, true, true, true, false], ![true, true, false, false, false], ![true, false, true, false, false]] (by norm_num)
    · intro i
      fin_cases i
      · exact ⟨nearLineCut0.1.1, fun y => le_trans (by norm_num) (nearLineCut0.1.2 y)⟩
      · exact ⟨nearLineCut6.1.1, fun y => le_trans (by norm_num) (nearLineCut6.1.2 y)⟩
      · exact ⟨nearLineCut10.1.1, fun y => le_trans (by norm_num) (nearLineCut10.1.2 y)⟩
    · decide
  exact optimal_of_guard ha (by norm_num) (by decide) hg (by norm_num)

def nearLineOrdered : Fin 4 → Fin 3 → ℝ :=
  ![![-1, -1, 625000000001/1374999999999], ![-1, -1, 875000000001/1124999999999], ![-1, -1/2, 1], ![-1, 1/2, 1]]

theorem nearLine_best : BestMargin nearLinePoints nearLineOrdered (41666666667/458333333333) := by
  have h : Achieves nearLinePoints nearLineOrdered (41666666667/458333333333) := by
    apply coverage ![![true, false, false, false, false], ![true, true, false, false, false], ![true, true, true, false, false], ![true, true, true, true, false]] (by norm_num)
    · intro i
      fin_cases i <;> norm_num [Primal, Box, score, sign, nearLinePoints, nearLineOrdered,
        Fin.forall_fin_succ, Fin.sum_univ_succ]
    · decide
  apply best_of_pair h (show (0 : Fin 5) ≠ 1 by decide)
  intro s hs ht
  have hd : Dual nearLinePoints s ![208333333333/458333333333, 250000000000/458333333333, 0, 0, 0] (41666666667/458333333333) := by
    norm_num [Dual, nearLinePoints, hs, ht, sign, Fin.forall_fin_succ, Fin.sum_univ_succ]
  exact obstruction hd le_rfl

-- End generated decision instances

/-- This example occupies three states but lies on a line. -/
theorem line_optimal : Optimal linePoints lineOrdered (1/11) := by
  refine ⟨line_best.1, ?_⟩
  intro T _ B hc
  refine ⟨?_, fun _ => line_best.2 T B hc⟩
  rw [Fintype.card_fin]
  let t : Fin 5 → ℝ := fun i => i.val
  let a (i : T) := (B i 0 - B i 2) / 8
  let b (i : T) := B i 1 / 4 + 3 * B i 2 / 4
  have ht : StrictMono t := by
    intro i j hij
    exact Nat.cast_lt.mpr (show i.val < j.val from hij)
  have eq (i : T) (k : Fin 5) : score linePoints (B i) k = affineGap (a i) (b i) (t k) := by
    fin_cases k <;> norm_num [score, linePoints, affineGap, a, b, t, Fin.sum_univ_succ] <;> ring
  apply lower_bound ht a b
  intro k
  obtain ⟨i, hi⟩ := hc k.castSucc k.succ Fin.castSucc_lt_succ.ne
  exact ⟨i, by simpa only [eq] using hi⟩

end
end FEP.DecisionCertificates
