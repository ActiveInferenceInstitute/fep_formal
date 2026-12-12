import MathlibDeficiencyCertificate
import Mathlib.Topology.Order.Compact

/-!
# Attainment and composition of directed channel deficiency

Compactness gives a genuine minimum over real stochastic matrices. Each witness
transports one experiment to an approximation of the next. The upper errors
compose by contraction and the triangle inequality. Separate lower witnesses
cannot be combined that way.
-/

namespace FEP.DeficiencyCertificate

open FEP.FiniteMarkovDynamics
open scoped BigOperators

noncomputable section

variable {Θ X Y Z : Type*} [Fintype Θ] [Fintype X] [Fintype Y] [Fintype Z]

/-- Stochastic matrices as an ordinary subset of a finite real vector space. -/
def postMatrices (X Y : Type*) [Fintype Y] : Set (X → Y → ℝ) :=
  Set.Icc (fun _ _ => 0) (fun _ _ => 1) ∩ ⋂ x : X, {p | ∑ y, p x y = 1}

theorem post_mem (K : FiniteKernel X Y) : K.mass ∈ postMatrices X Y :=
  ⟨⟨K.nonneg, fun x => (K.row x).mass_le_one⟩, Set.mem_iInter.mpr K.sum_one⟩

def asPost (k : X → Y → ℝ) (hk : k ∈ postMatrices X Y) : FiniteKernel X Y :=
  ⟨k, hk.1.1, fun x => Set.mem_iInter.mp hk.2 x⟩

omit [Fintype X] in
theorem post_compact : IsCompact (postMatrices X Y) := by
  apply isCompact_Icc.inter_right
  apply isClosed_iInter
  intro x
  exact isClosed_eq (by fun_prop) continuous_const

theorem tv_triangle (p q r : FiniteLaw Y) :
    totalVariation p r ≤ totalVariation p q + totalVariation q r := by
  unfold totalVariation
  rw [← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
    abs_sub_le (p y) (q y) (r y)) (by norm_num)

theorem tv_le_one (p q : FiniteLaw Y) : totalVariation p q ≤ 1 := by
  have h : ∑ y, |p y - q y| ≤ ∑ y, (p y + q y) := by
    apply Finset.sum_le_sum
    intro y _
    simpa [abs_of_nonneg (p.nonneg y), abs_of_nonneg (q.nonneg y)] using
      abs_sub (p y) (q y)
  rw [Finset.sum_add_distrib, p.sum_one, q.sum_one] at h
  unfold totalVariation
  linarith

/-- Total variation contracts for rectangular stochastic postprocessing. -/
theorem tv_post (p q : FiniteLaw X) (K : FiniteKernel X Y) :
    totalVariation (K.predictive p) (K.predictive q) ≤ totalVariation p q := by
  unfold totalVariation
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ∑ y, ∑ x, |p x - q x| * K x y := by
      apply Finset.sum_le_sum
      intro y _
      rw [FiniteKernel.predictive_mass, FiniteKernel.predictive_mass, ← Finset.sum_sub_distrib]
      simp_rw [← sub_mul]
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun x _ => by
        rw [abs_mul, abs_of_nonneg (K.nonneg x y)])
    _ = _ := by rw [Finset.sum_comm]; simp only [← Finset.mul_sum, K.sum_one, mul_one]

variable [Nonempty Θ]

/-- Worst-row TV for a given simulator. The left argument is the source. -/
def postError (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y) (K : FiniteKernel X Y) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i =>
    totalVariation ((FiniteKernel.comp K P).row i) (Q.row i)

def deficiency (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y) : ℝ :=
  sInf (Set.range (postError P Q))

theorem row_le_error (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y)
    (K : FiniteKernel X Y) (i : Θ) :
    totalVariation ((FiniteKernel.comp K P).row i) (Q.row i) ≤ postError P Q K :=
  Finset.le_sup' (fun j => totalVariation ((FiniteKernel.comp K P).row j) (Q.row j))
    (Finset.mem_univ i)

theorem error_nonneg (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y)
    (K : FiniteKernel X Y) : 0 ≤ postError P Q K :=
  (totalVariation_nonneg _ _).trans (row_le_error P Q K (Classical.arbitrary Θ))

theorem error_le_one (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y)
    (K : FiniteKernel X Y) : postError P Q K ≤ 1 :=
  Finset.sup'_le _ _ fun _ _ => tv_le_one _ _

theorem error_eq_zero_iff (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y)
    (K : FiniteKernel X Y) : postError P Q K = 0 ↔ FiniteKernel.comp K P = Q := by
  constructor
  · intro h
    apply FiniteKernel.ext_mass
    funext i y
    have hr := row_le_error P Q K i
    rw [h, totalVariation] at hr
    have hz : ∑ z, |FiniteKernel.comp K P i z - Q i z| = 0 := by
      change (1 / 2 : ℝ) * ∑ z, |FiniteKernel.comp K P i z - Q i z| ≤ 0 at hr
      exact le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun z _ => abs_nonneg _)).mp hz y (Finset.mem_univ y)))
  · rintro rfl
    refine le_antisymm ?_ (error_nonneg _ _ _)
    exact Finset.sup'_le _ _ fun _ _ => (totalVariation_self _).le

theorem compose_error (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y)
    (R : FiniteKernel Θ Z) (K : FiniteKernel X Y) (L : FiniteKernel Y Z)
    {u v : ℝ} (hK : postError P Q K ≤ u) (hL : postError Q R L ≤ v) :
    postError P R (FiniteKernel.comp L K) ≤ min 1 (u + v) := by
  refine le_min (error_le_one _ _ _) ?_
  unfold postError
  rw [← FiniteKernel.comp_assoc]
  refine Finset.sup'_le _ _ fun i _ => ?_
  apply (tv_triangle _ ((FiniteKernel.comp L Q).row i) _).trans
  exact add_le_add ((tv_post ((FiniteKernel.comp K P).row i) (Q.row i) L).trans
    ((row_le_error P Q K i).trans hK)) ((row_le_error Q R L i).trans hL)

/-- Compact attainment over all real postprocessors, with no rationality assumption. -/
theorem optimal_post [Nonempty Y] (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y) :
    ∃ K : FiniteKernel X Y, IsLeast (Set.range (postError P Q)) (postError P Q K) := by
  classical
  let E (k : X → Y → ℝ) := Finset.univ.sup' Finset.univ_nonempty fun i : Θ =>
    (1 / 2 : ℝ) * ∑ y, |(∑ x, P i x * k x y) - Q i y|
  have hc : Continuous E := by unfold E; fun_prop
  let K : FiniteKernel X Y := FiniteKernel.deterministic (fun _ => Classical.arbitrary Y)
  obtain ⟨k, hk, least⟩ := post_compact.exists_isMinOn
    ⟨K.mass, post_mem K⟩ hc.continuousOn
  refine ⟨asPost k hk, ⟨_, rfl⟩, ?_⟩
  rintro _ ⟨L, rfl⟩
  exact isMinOn_iff.mp least L.mass (post_mem L)

theorem deficiency_attained [Nonempty Y] (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y) :
    ∃ K : FiniteKernel X Y, postError P Q K = deficiency P Q := by
  obtain ⟨K, h⟩ := optimal_post P Q
  exact ⟨K, h.csInf_eq.symm⟩

theorem deficiency_le_error (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y)
    (K : FiniteKernel X Y) : deficiency P Q ≤ postError P Q K :=
  csInf_le ⟨0, by rintro _ ⟨L, rfl⟩; exact error_nonneg P Q L⟩ ⟨K, rfl⟩

theorem deficiency_nonneg [Nonempty Y] (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y) :
    0 ≤ deficiency P Q := by
  obtain ⟨K, h⟩ := deficiency_attained P Q
  exact (error_nonneg P Q K).trans_eq h

theorem deficiency_eq_zero_iff [Nonempty Y] (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y) :
    deficiency P Q = 0 ↔ ∃ K : FiniteKernel X Y, FiniteKernel.comp K P = Q := by
  constructor
  · intro h
    obtain ⟨K, hk⟩ := deficiency_attained P Q
    exact ⟨K, (error_eq_zero_iff _ _ _).mp (hk.trans h)⟩
  · rintro ⟨K, hk⟩
    exact le_antisymm ((deficiency_le_error P Q K).trans_eq
      ((error_eq_zero_iff P Q K).mpr hk)) (deficiency_nonneg P Q)

theorem deficiency_triangle [Nonempty Y] [Nonempty Z]
    (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y) (R : FiniteKernel Θ Z) :
    deficiency P R ≤ min 1 (deficiency P Q + deficiency Q R) := by
  obtain ⟨K, hk⟩ := deficiency_attained P Q
  obtain ⟨L, hl⟩ := deficiency_attained Q R
  exact (deficiency_le_error P R _).trans (compose_error P Q R K L hk.le hl.le)

def experimentDistance (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y) : ℝ :=
  max (deficiency P Q) (deficiency Q P)

theorem experimentDistance_comm (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y) :
    experimentDistance P Q = experimentDistance Q P := max_comm _ _

theorem experimentDistance_eq_zero_iff [Nonempty X] [Nonempty Y]
    (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y) :
    experimentDistance P Q = 0 ↔
      (∃ K : FiniteKernel X Y, FiniteKernel.comp K P = Q) ∧
      (∃ L : FiniteKernel Y X, FiniteKernel.comp L Q = P) := by
  rw [← deficiency_eq_zero_iff, ← deficiency_eq_zero_iff, experimentDistance]
  constructor
  · intro h
    exact ⟨le_antisymm ((le_max_left _ _).trans_eq h) (deficiency_nonneg _ _),
      le_antisymm ((le_max_right _ _).trans_eq h) (deficiency_nonneg _ _)⟩
  · rintro ⟨hp, hq⟩
    rw [hp, hq, max_self]

theorem experimentDistance_triangle [Nonempty X] [Nonempty Y] [Nonempty Z]
    (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y) (R : FiniteKernel Θ Z) :
    experimentDistance P R ≤ experimentDistance P Q + experimentDistance Q R := by
  apply max_le
  · exact ((deficiency_triangle P Q R).trans (min_le_right _ _)).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _))
  · rw [add_comm]
    exact ((deficiency_triangle R Q P).trans (min_le_right _ _)).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _))

variable {n m k : ℕ}

theorem ticket_deficiency [NeZero n] (P : TicketRows n m) (Q : TicketRows n k) :
    deficiency P.kernel Q.kernel = sInf (errorSet P Q) := rfl

/-- The original ticket-input theorem specializes real-kernel attainment. -/
theorem exists_optimal_postprocessor [NeZero n] [NeZero k]
    (source : TicketRows n m) (target : TicketRows n k) :
    ∃ post : FiniteKernel (Fin m) (Fin k),
      IsLeast (errorSet source target) (worstRowError source target post) :=
  optimal_post source.kernel target.kernel

/-- An interval certificate contains the error of an actual optimal
postprocessor. The matrix carrying the upper certificate can have larger error. -/
theorem interval_contains_attained_minimum [NeZero n] [NeZero k]
    (source : TicketRows n m) (target : TicketRows n k) (post : TicketRows m k)
    (reward : Fin n → Fin k → ℕ) (lower upper : ℚ)
    (h : checkInterval source target post reward lower upper = true) :
    ∃ optimizer : FiniteKernel (Fin m) (Fin k),
      IsLeast (errorSet source target) (worstRowError source target optimizer) ∧
      worstRowError source target optimizer ∈ Set.Icc (lower : ℝ) (upper : ℝ) := by
  obtain ⟨optimizer, least⟩ := exists_optimal_postprocessor source target
  refine ⟨optimizer, least, ?_⟩
  rw [← least.csInf_eq]
  exact interval_of_certificate source target post reward lower upper h

/-- Simulation error vanishes in the identity comparison. -/
theorem deficiency_self [Nonempty X] (P : FiniteKernel Θ X) : deficiency P P = 0 := by
  classical
  exact (deficiency_eq_zero_iff _ _).mpr ⟨FiniteKernel.identity, FiniteKernel.comp_identity_left _⟩

theorem experimentDistance_self [Nonempty X] (P : FiniteKernel Θ X) :
    experimentDistance P P = 0 := by rw [experimentDistance, deficiency_self, max_self]

theorem experimentDistance_nonneg [Nonempty Y] (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y) :
    0 ≤ experimentDistance P Q := (deficiency_nonneg P Q).trans (le_max_left _ _)

/-- The two intermediate ticket tables may have different common denominators.
Only their normalized kernels must agree. No adjacent lower endpoint is used. -/
theorem compose_intervals {j : ℕ} [NeZero n] [NeZero k] [NeZero j]
    (P : TicketRows n m) (Q Q' : TicketRows n k) (R : TicketRows n j)
    (K : TicketRows m k) (L : TicketRows k j)
    (reward : Fin n → Fin k → ℕ) (reward' : Fin n → Fin j → ℕ)
    (a b u v : ℚ) (same : Q.kernel = Q'.kernel)
    (hK : checkInterval P Q K reward a u = true)
    (hL : checkInterval Q' R L reward' b v = true) :
    worstRowError P R (FiniteKernel.comp L.kernel K.kernel) ≤ min 1 ((u : ℝ) + v) := by
  apply compose_error P.kernel Q.kernel R.kernel K.kernel L.kernel
  · exact (interval_post_attains P Q K reward a u hK).le
  · rw [same]
    exact (interval_post_attains Q' R L reward' b v hL).le

/-- Two indistinguishable truths whose desired reports differ force half error.
The fair coin simulator witnesses attainment independently of the source. -/
theorem complementary_bits (a b : Θ → Bool) (i j : Θ)
    (ha : a i = a j) (hb : b i ≠ b j) :
    deficiency (FiniteKernel.deterministic a) (FiniteKernel.deterministic b) = 1 / 2 := by
  let P := FiniteKernel.deterministic a
  let Q := FiniteKernel.deterministic b
  let fair : FiniteKernel Bool Bool :=
    ⟨fun _ _ => 1 / 2, fun _ _ => by norm_num, fun _ => by norm_num [Fintype.sum_bool]⟩
  have hrow (K : FiniteKernel Bool Bool) (k : Θ) :
      (FiniteKernel.comp K P).row k = K.row (a k) := by
    apply FiniteLaw.ext_mass
    funext y
    simp [P, FiniteKernel.comp, FiniteKernel.row, FiniteKernel.deterministic]
  apply le_antisymm
  · apply (deficiency_le_error P Q fair).trans
    refine Finset.sup'_le _ _ fun k _ => ?_
    rw [hrow]
    cases h : b k <;> norm_num [totalVariation, Fintype.sum_bool, Q, fair,
      FiniteKernel.row, FiniteKernel.deterministic, h]
  · obtain ⟨K, hk⟩ := deficiency_attained P Q
    have hi := (row_le_error P Q K i).trans_eq hk
    have hj := (row_le_error P Q K j).trans_eq hk
    rw [hrow, ha] at hi
    rw [hrow] at hj
    have he : totalVariation (Q.row i) (Q.row j) = 1 := by
      cases hi' : b i <;> cases hj' : b j <;>
        simp [hi', hj'] at hb <;>
        norm_num [totalVariation, Fintype.sum_bool, Q, FiniteKernel.row,
          FiniteKernel.deterministic, hi', hj']
    have hs : totalVariation (Q.row i) (K.row (a j)) ≤ deficiency P Q := by
      simp only [totalVariation, abs_sub_comm (Q.row i _)]
      exact hi
    change 1 / 2 ≤ deficiency P Q
    linarith [(tv_triangle (Q.row i) (K.row (a j)) (Q.row j)).trans (add_le_add hs hj)]

/-- Even the larger adjacent lower bound can exceed the endpoint optimum. -/
theorem crossed_bit_chain :
    let P := FiniteKernel.deterministic (Prod.fst : Bool × Bool → Bool)
    let Q := FiniteKernel.deterministic (Prod.snd : Bool × Bool → Bool)
    deficiency P Q = 1 / 2 ∧ deficiency Q P = 1 / 2 ∧ deficiency P P = 0 := by
  exact ⟨complementary_bits _ _ (false, false) (false, true) rfl (by decide),
    complementary_bits _ _ (false, false) (true, false) rfl (by decide), deficiency_self _⟩

/-- The unit cap remains valid even for two supplied simulators with error one. -/
theorem unit_cap (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y) (R : FiniteKernel Θ Z)
    (K : FiniteKernel X Y) (L : FiniteKernel Y Z) :
    postError P R (FiniteKernel.comp L K) ≤ 1 := by
  simpa using compose_error P Q R K L (error_le_one _ _ _) (error_le_one _ _ _)

private def two : TicketRows 2 2 := ⟨![![3,0], ![0,3]], 3, by decide, by decide⟩
private def split : TicketRows 2 3 := ⟨![![1,1,0], ![0,0,2]], 2, by decide, by decide⟩
private def split' : TicketRows 2 3 := ⟨![![5,5,0], ![0,0,10]], 10, by decide, by decide⟩
private def merge : TicketRows 3 2 := ⟨![![7,0], ![7,0], ![0,7]], 7, by decide, by decide⟩

/-- Splitting an occupied symbol and merging it back is exact. Both interval
checks have constant rewards, hence zero total payoff range. -/
theorem split_merge_replay :
    checkInterval two split split (fun _ _ => 0) 0 0 = true ∧
    checkInterval split' two merge (fun _ _ => 0) 0 0 = true ∧
    FiniteKernel.comp (FiniteKernel.comp merge.kernel split.kernel) two.kernel = two.kernel := by
  have hk : checkInterval two split split (fun _ _ => 0) 0 0 = true := by decide +kernel
  have hl : checkInterval split' two merge (fun _ _ => 0) 0 0 = true := by decide +kernel
  have hq : split.kernel = split'.kernel := by
    apply FiniteKernel.ext_mass
    funext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [TicketRows.kernel, TicketRows.prob, split, split']
  have h := compose_intervals _ _ _ _ _ _ _ _ _ _ _ _ hq hk hl
  refine ⟨hk, hl, (error_eq_zero_iff _ _ _).mp (le_antisymm ?_ (error_nonneg _ _ _))⟩
  simpa [worstRowError, postError] using h

#print axioms post_mem
#print axioms post_compact
#print axioms tv_triangle
#print axioms tv_le_one
#print axioms tv_post
#print axioms row_le_error
#print axioms error_nonneg
#print axioms error_le_one
#print axioms error_eq_zero_iff
#print axioms compose_error
#print axioms optimal_post
#print axioms deficiency_attained
#print axioms deficiency_le_error
#print axioms deficiency_nonneg
#print axioms deficiency_eq_zero_iff
#print axioms deficiency_triangle
#print axioms experimentDistance_comm
#print axioms experimentDistance_eq_zero_iff
#print axioms experimentDistance_triangle
#print axioms ticket_deficiency
#print axioms exists_optimal_postprocessor
#print axioms interval_contains_attained_minimum
#print axioms deficiency_self
#print axioms experimentDistance_self
#print axioms experimentDistance_nonneg
#print axioms compose_intervals
#print axioms complementary_bits
#print axioms crossed_bit_chain
#print axioms unit_cap
#print axioms split_merge_replay

end

end FEP.DeficiencyCertificate
