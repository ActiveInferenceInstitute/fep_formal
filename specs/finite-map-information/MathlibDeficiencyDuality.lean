import MathlibDeficiencyMinimum
import Mathlib.Topology.Sion

/-!
# Strong duality for finite experiment comparison

A tester is a probability prior paired with a payoff matrix dominated
entrywise by that prior. The payoff game is affine on both compact convex
domains. Sion supplies a saddle. Optimizing each side then identifies its
value with both directed deficiency and an attained normalized payoff gap.
-/

namespace FEP.DeficiencyCertificate

open FEP.FiniteMarkovDynamics FEP.ApproximateSimulation
open scoped BigOperators

noncomputable section

variable {Θ X Y : Type*} [Fintype Θ] [Fintype X] [Fintype Y]

abbrev Tester (Θ Y : Type*) := (Θ → ℝ) × (Θ → Y → ℝ)

def testers (Θ Y : Type*) [Fintype Θ] : Set (Tester Θ Y) :=
  Set.Icc (0, 0) (1, 1) ∩
    ({d | ∑ i, d.1 i = 1} ∩ ⋂ i, ⋂ y, {d | d.2 i y ≤ d.1 i})

def testPrior (d : Tester Θ Y) (hd : d ∈ testers Θ Y) : FiniteLaw Θ :=
  ⟨d.1, hd.1.1.1, hd.2.1⟩

omit [Fintype Y] in
theorem test_le (d : Tester Θ Y) (hd : d ∈ testers Θ Y) (i : Θ) (y : Y) :
    d.2 i y ≤ d.1 i :=
  Set.mem_iInter.mp (Set.mem_iInter.mp hd.2.2 i) y

omit [Fintype Y] in
theorem testers_mem (p : FiniteLaw Θ) (W : Θ → Y → ℝ)
    (hlo : ∀ i y, 0 ≤ W i y) (hhi : ∀ i y, W i y ≤ p i) :
    (p.mass, W) ∈ testers Θ Y :=
  ⟨⟨⟨p.nonneg, hlo⟩, p.mass_le_one, fun i y => (hhi i y).trans (p.mass_le_one i)⟩,
    p.sum_one, Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr (hhi i)⟩

omit [Fintype Y] in
theorem testers_compact : IsCompact (testers Θ Y) := by
  apply isCompact_Icc.inter_right
  apply IsClosed.inter (isClosed_eq (by fun_prop) continuous_const)
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro y
  exact isClosed_le (by fun_prop) (by fun_prop)

omit [Fintype X] in
theorem post_convex : Convex ℝ (postMatrices X Y) := by
  intro k hk l hl a b ha hb hab
  refine ⟨convex_Icc _ _ hk.1 hl.1 ha hb hab, Set.mem_iInter.mpr ?_⟩
  intro x
  have h1 : ∑ y, k x y = 1 := Set.mem_iInter.mp hk.2 x
  have h2 : ∑ y, l x y = 1 := Set.mem_iInter.mp hl.2 x
  change ∑ y, (a * k x y + b * l x y) = 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2,
    mul_one, mul_one, hab]

omit [Fintype Y] in
theorem testers_convex : Convex ℝ (testers Θ Y) := by
  intro d hd e he a b ha hb hab
  have hπ : a • d.1 + b • e.1 ∈ Set.Icc (0 : Θ → ℝ) 1 :=
    convex_Icc _ _ ⟨hd.1.1.1, hd.1.2.1⟩ ⟨he.1.1.1, he.1.2.1⟩ ha hb hab
  have hw : a • d.2 + b • e.2 ∈ Set.Icc (0 : Θ → Y → ℝ) 1 :=
    convex_Icc _ _ ⟨hd.1.1.2, hd.1.2.2⟩ ⟨he.1.1.2, he.1.2.2⟩ ha hb hab
  refine ⟨⟨⟨hπ.1, hw.1⟩, hπ.2, hw.2⟩, ?_, Set.mem_iInter.mpr ?_⟩
  · change ∑ i, (a * d.1 i + b * e.1 i) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      show ∑ i, d.1 i = 1 from hd.2.1, show ∑ i, e.1 i = 1 from he.2.1, mul_one, mul_one, hab]
  · intro i
    exact Set.mem_iInter.mpr fun y => add_le_add
      (mul_le_mul_of_nonneg_left (test_le d hd i y) ha)
      (mul_le_mul_of_nonneg_left (test_le e he i y) hb)

/-- Real payoff against the discrepancy between target and simulation. -/
def testGame (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y)
    (k : X → Y → ℝ) (d : Tester Θ Y) : ℝ :=
  ∑ i, ∑ y, d.2 i y * (Q i y - ∑ x, P i x * k x y)

theorem game_convex (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y)
    (d : Tester Θ Y) : ConvexOn ℝ (postMatrices X Y) (fun k => testGame P Q k d) := by
  refine ⟨post_convex, ?_⟩
  intro k _ l _ a b _ _ hab
  apply le_of_eq
  simp only [testGame, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  have h : ∑ x, P i x * (a * k x y + b * l x y) =
      a * (∑ x, P i x * k x y) + b * ∑ x, P i x * l x y := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h]
  linear_combination -(d.2 i y * Q i y) * hab

theorem game_concave (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y)
    (k : X → Y → ℝ) : ConcaveOn ℝ (testers Θ Y) (testGame P Q k) := by
  refine ⟨testers_convex, ?_⟩
  intro d _ e _ a b _ _ _
  apply le_of_eq
  simp only [testGame, Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable [Nonempty Θ] [Nonempty Y]

theorem deficiency_saddle (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y) :
    ∃ k ∈ postMatrices X Y, ∃ d ∈ testers Θ Y,
      IsSaddlePointOn (postMatrices X Y) (testers Θ Y) (testGame P Q) k d := by
  classical
  let K : FiniteKernel X Y := FiniteKernel.deterministic (fun _ => Classical.arbitrary Y)
  let p : FiniteLaw Θ := FiniteLaw.uniform
  refine Sion.exists_isSaddlePointOn ⟨K.mass, post_mem K⟩ post_convex post_compact
    (fun d _ => ?_) (fun d _ => (game_convex P Q d).quasiconvexOn)
    testers_convex ⟨(p.mass, 0), testers_mem p _ (fun _ _ => le_rfl) (fun i _ => p.nonneg i)⟩
    testers_compact (fun k _ => ?_) (fun k _ => (game_concave P Q k).quasiconcaveOn)
  · have hc : Continuous fun k => testGame P Q k d := by unfold testGame; fun_prop
    exact hc.lowerSemicontinuous.lowerSemicontinuousOn _
  · have hc : Continuous (testGame P Q k) := by unfold testGame; fun_prop
    exact hc.upperSemicontinuous.upperSemicontinuousOn _

omit [Nonempty Y] in
theorem game_le_error (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y)
    (K : FiniteKernel X Y) (d : Tester Θ Y) (hd : d ∈ testers Θ Y) :
    testGame P Q K.mass d ≤ postError P Q K := by
  let S := FiniteKernel.comp K P
  let p := testPrior d hd
  have h (i : Θ) : ∑ y, d.2 i y * (Q i y - S i y) ≤ p i * postError P Q K := by
    have he := expectation_le_add_range_mul_tv (Q.row i) (S.row i) (d.2 i) 0 (p i)
      (hd.1.1.2 i) (test_le d hd i)
    rw [sub_zero] at he
    have hs : totalVariation (Q.row i) (S.row i) = totalVariation (S.row i) (Q.row i) := by
      unfold totalVariation
      simp_rw [abs_sub_comm (Q.row i _)]
    rw [hs] at he
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    exact (sub_le_iff_le_add'.mpr he).trans
      (mul_le_mul_of_nonneg_left (row_le_error P Q K i) (p.nonneg i))
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [← Finset.sum_mul, p.sum_one, one_mul] at hh
  exact hh

omit [Nonempty Θ] [Nonempty Y] in
theorem positive_event_tv (q s : FiniteLaw Y) :
    ∑ y, (if s y ≤ q y then 1 else 0) * (q y - s y) = totalVariation s q := by
  have h (y : Y) : (if s y ≤ q y then 1 else 0) * (q y - s y) =
      1 / 2 * (|s y - q y| + (q y - s y)) := by
    split
    · next hy => rw [abs_of_nonpos (sub_nonpos.mpr hy)]; ring
    · next hy => rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hy))]; ring
  simp_rw [h]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    q.sum_one, s.sum_one, sub_self, add_zero]
  rfl

omit [Nonempty Y] in
theorem game_max_error (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y) (K : FiniteKernel X Y) :
    ∃ d ∈ testers Θ Y, testGame P Q K.mass d = postError P Q K := by
  classical
  let S := FiniteKernel.comp K P
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j => totalVariation (S.row j) (Q.row j))
  let p := FiniteLaw.pointMass i
  let W (j : Θ) (y : Y) := if S i y ≤ Q i y then p j else 0
  have hd := testers_mem p W (fun j y => by unfold W; split; exact p.nonneg j; exact le_rfl)
    (fun j y => by unfold W; split; exact le_rfl; exact p.nonneg j)
  refine ⟨(p.mass, W), hd, ?_⟩
  change ∑ j, ∑ y, W j y * (Q j y - S j y) = _
  rw [Finset.sum_eq_single i]
  · change _ = Finset.univ.sup' Finset.univ_nonempty
      (fun j => totalVariation (S.row j) (Q.row j))
    rw [hi, ← positive_event_tv]
    simp [W, p, FiniteLaw.pointMass, FiniteKernel.row, ite_mul]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : S i y ≤ Q i y <;> simp [h]
  · intro j _ hji
    simp [W, p, FiniteLaw.pointMass, hji]
  · simp

/-- An optimizer on each side, with the value and both variational inequalities. -/
theorem deficiency_game_value (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y) :
    ∃ K : FiniteKernel X Y, ∃ d ∈ testers Θ Y,
      postError P Q K = deficiency P Q ∧ testGame P Q K.mass d = deficiency P Q ∧
      (∀ e ∈ testers Θ Y, testGame P Q K.mass e ≤ deficiency P Q) ∧
      ∀ L : FiniteKernel X Y, deficiency P Q ≤ testGame P Q L.mass d := by
  obtain ⟨k, hk, d, hd, saddle⟩ := deficiency_saddle P Q
  let K := asPost k hk
  obtain ⟨e, he, hbest⟩ := game_max_error P Q K
  have lower (L : FiniteKernel X Y) : postError P Q K ≤ testGame P Q L.mass d :=
    hbest.symm.trans_le (saddle L.mass (post_mem L) e he)
  obtain ⟨L, hL⟩ := deficiency_attained P Q
  have hK := le_antisymm (((lower L).trans (game_le_error P Q L d hd)).trans_eq hL)
    (deficiency_le_error P Q K)
  exact ⟨K, d, hd, hK, (le_antisymm (game_le_error P Q K d hd) (lower K)).trans hK,
    fun a ha => (game_le_error P Q K a ha).trans_eq hK, fun M => hK.symm.trans_le (lower M)⟩

/-- Directed deficiency is the attained max-min value of the discrepancy game. -/
theorem deficiency_max_min (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y) :
    IsGreatest (Set.range (fun d : testers Θ Y =>
      sInf (Set.range (fun K : FiniteKernel X Y => testGame P Q K.mass d.val))))
      (deficiency P Q) := by
  obtain ⟨K, d, hd, _, hopt, upper, lower⟩ := deficiency_game_value P Q
  refine ⟨⟨⟨d, hd⟩, ?_⟩, ?_⟩
  · have hleast : IsLeast (Set.range (fun L : FiniteKernel X Y =>
        testGame P Q L.mass d)) (deficiency P Q) :=
      ⟨⟨K, hopt⟩, by rintro _ ⟨L, rfl⟩; exact lower L⟩
    exact hleast.csInf_eq
  · rintro _ ⟨e, rfl⟩
    have bound (L : FiniteKernel X Y) : (-1 : ℝ) ≤ testGame P Q L.mass e.val := by
      let S := FiniteKernel.comp L P
      have hi (i : Θ) :
          -(e.val.1 i) ≤ ∑ y, e.val.2 i y * (Q i y - S i y) := by
        calc
          _ = ∑ y, -(e.val.1 i) * S i y := by rw [← Finset.mul_sum, S.sum_one, mul_one]
          _ ≤ _ := by
            apply Finset.sum_le_sum
            intro y _
            have hl := mul_nonneg (show 0 ≤ e.val.2 i y from e.prop.1.1.2 i y) (Q.nonneg i y)
            have hu := mul_le_mul_of_nonneg_right (test_le _ e.prop i y) (S.nonneg i y)
            linarith
      have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
      rw [Finset.sum_neg_distrib, show ∑ i, e.val.1 i = 1 from e.prop.2.1] at h
      exact h
    refine le_trans ?_ (upper _ e.prop)
    exact csInf_le ⟨-1, by rintro _ ⟨L, rfl⟩; exact bound L⟩ ⟨K, rfl⟩

/-- Best available reward at signal x for the given prior-weighted table. -/
def signalReward (P : FiniteKernel Θ X) (W : Θ → Y → ℝ) (x : X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun y => ∑ i, W i y * P i x)

def rowWidth (W : Θ → Y → ℝ) (i : Θ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (W i) - Finset.univ.inf' Finset.univ_nonempty (W i)

def rewardGap (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y) (W : Θ → Y → ℝ) : ℝ :=
  (∑ i, ∑ y, W i y * Q i y) - ∑ x, signalReward P W x

omit [Nonempty Θ] in
theorem game_best_response (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y) (d : Tester Θ Y) :
    ∃ K : FiniteKernel X Y, testGame P Q K.mass d = rewardGap P Q d.2 := by
  classical
  have h (x : X) : ∃ y, signalReward P d.2 x = ∑ i, d.2 i y * P i x := by
    obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun y => ∑ i, d.2 i y * P i x)
    exact ⟨y, hy⟩
  choose a ha using h
  refine ⟨FiniteKernel.deterministic a, ?_⟩
  simp only [testGame, rewardGap, FiniteKernel.deterministic, mul_sub,
    Finset.sum_sub_distrib, ha]
  congr 1
  rw [Finset.sum_comm (f := fun x i => d.2 i (a x) * P i x)]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp

theorem gap_upper (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y) (W : Θ → Y → ℝ) :
    rewardGap P Q W ≤ deficiency P Q * ∑ i, rowWidth W i := by
  obtain ⟨K, hk⟩ := deficiency_attained P Q
  let lo i := Finset.univ.inf' Finset.univ_nonempty (W i)
  let hi i := Finset.univ.sup' Finset.univ_nonempty (W i)
  have h₁ i y : lo i ≤ W i y := Finset.inf'_le _ (Finset.mem_univ y)
  have h₂ i y : W i y ≤ hi i := Finset.le_sup' _ (Finset.mem_univ y)
  exact payoff_gap_le_error_mul_range P K Q W lo hi (signalReward P W)
    (fun i => (h₁ i (Classical.arbitrary Y)).trans (h₂ i _))
    h₁ h₂ (fun x y => Finset.le_sup' (fun z => ∑ i, W i z * P i x) (Finset.mem_univ y))
    (deficiency P Q) (fun i => (row_le_error P Q K i).trans_eq hk)

omit [Nonempty Θ] in
theorem tester_width (d : Tester Θ Y) (hd : d ∈ testers Θ Y) : ∑ i, rowWidth d.2 i ≤ 1 := by
  calc
    _ ≤ ∑ i, d.1 i := by
      apply Finset.sum_le_sum
      intro i _
      exact (sub_le_self _ (Finset.le_inf' _ _ (fun y _ => hd.1.1.2 i y))).trans
        (Finset.sup'_le _ _ fun y _ => test_le d hd i y)
    _ = 1 := hd.2.1

/-- A prior-weighted nonnegative reward table attains the unnormalized gap. -/
theorem exists_optimal_tester (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y) :
    ∃ d ∈ testers Θ Y, rewardGap P Q d.2 = deficiency P Q := by
  obtain ⟨_, d, hd, _, _, _, hl⟩ := deficiency_game_value P Q
  obtain ⟨L, hL⟩ := game_best_response P Q d
  exact ⟨d, hd, le_antisymm ((gap_upper P Q _).trans
    (mul_le_of_le_one_right (deficiency_nonneg P Q) (tester_width d hd))) ((hl L).trans_eq hL)⟩

/-- Strong duality in the precise payoff normalization used by the checker. -/
theorem payoff_duality (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y) :
    IsGreatest (Set.range (payoffLowerBound P Q)) (deficiency P Q) := by
  obtain ⟨K, hK⟩ := deficiency_attained P Q
  have upper (W : Θ → Y → ℝ) : payoffLowerBound P Q W ≤ deficiency P Q :=
    payoffLowerBound_le P K Q W _ (fun i => (row_le_error P Q K i).trans_eq hK)
  obtain ⟨d, hd, hgap⟩ := exists_optimal_tester P Q
  refine ⟨⟨d.2, le_antisymm (upper d.2) ?_⟩, ?_⟩
  · change deficiency P Q ≤ max 0 (rewardGap P Q d.2 / ∑ i, rowWidth d.2 i)
    rcases (deficiency_nonneg P Q).eq_or_lt with hz | hp
    · rw [← hz]
      exact le_max_left _ _
    have hw : ∑ i, rowWidth d.2 i = 1 := le_antisymm (tester_width d hd)
      ((mul_le_mul_iff_right₀ hp).mp (by
        rw [mul_one]
        exact hgap.symm.trans_le (gap_upper P Q d.2)))
    rw [hw, div_one, hgap]
    exact le_max_right _ _
  · rintro _ ⟨W, rfl⟩
    exact upper W

omit [Nonempty Θ] in
theorem zero_width_payoff (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y)
    (W : Θ → Y → ℝ) (hw : ∑ i, rowWidth W i = 0) :
    payoffLowerBound P Q W = 0 := by
  change max 0 (rewardGap P Q W / ∑ i, rowWidth W i) = 0
  rw [hw, div_zero, max_self]

omit [Nonempty Θ] in
theorem constant_payoff (P : FiniteKernel Θ X) (Q : FiniteKernel Θ Y) (r : Θ → ℝ) :
    payoffLowerBound P Q (fun i _ => r i) = 0 := by
  apply zero_width_payoff
  simp [rowWidth]

/-- Passing the exact checker exhibits both a primal optimizer and a maximizer
of the real normalized payoff bound. -/
theorem checked_primal_dual {n m k : ℕ} [NeZero n] [NeZero k]
    (P : TicketRows n m) (Q : TicketRows n k) (K : TicketRows m k)
    (W : Fin n → Fin k → ℕ) (r : ℚ) (hc : check P Q K W r = true) :
    postError P.kernel Q.kernel K.kernel = (r : ℝ) ∧
    deficiency P.kernel Q.kernel = (r : ℝ) ∧
    payoffLowerBound P.kernel Q.kernel (fun i y => (W i y : ℝ)) = (r : ℝ) ∧
    IsGreatest (Set.range (payoffLowerBound P.kernel Q.kernel)) (r : ℝ) := by
  have hd := (ticket_deficiency P Q).trans (optimal_of_certificate P Q K W r hc).csInf_eq
  have hu := payoff_duality P.kernel Q.kernel
  rw [hd] at hu
  exact ⟨checked_post_attains P Q K W r hc, hd, by
    rw [← payoffLowerQ_cast, (of_decide_eq_true hc).2], hu⟩

def blindTicket : TicketRows 2 2 := ⟨![![1,1], ![1,1]], 2, by decide, by decide⟩
def triTicket : TicketRows 2 3 := ⟨![![3,1,0], ![0,1,3]], 4, by decide, by decide⟩
def commonTicket : TicketRows 2 3 := ⟨![![3,2,3], ![3,2,3]], 8, by decide, by decide⟩
def triPayoff : Fin 2 → Fin 3 → ℕ := ![![1,1,0], ![0,0,1]]

/-- The common row (3,2,3)/8 and the normalized two-class payoff meet at 3/8. -/
theorem rectangular_dual :
    postError blindTicket.kernel triTicket.kernel commonTicket.kernel = 3 / 8 ∧
    deficiency blindTicket.kernel triTicket.kernel = 3 / 8 ∧
    payoffLowerBound blindTicket.kernel triTicket.kernel (fun i y => (triPayoff i y : ℝ)) = 3 / 8 ∧
    IsGreatest (Set.range (payoffLowerBound blindTicket.kernel triTicket.kernel)) (3 / 8) := by
  simpa using checked_primal_dual blindTicket triTicket commonTicket triPayoff
    (3 / 8) (by decide +kernel)

/-- A source with a single occupied signal cannot beat a fair guess of a revealed bit. -/
theorem blind_bit_dual :
    let P := FiniteKernel.deterministic (fun _ : Bool => false)
    let Q := FiniteKernel.identity (α := Bool)
    deficiency P Q = 1 / 2 ∧ IsGreatest (Set.range (payoffLowerBound P Q)) (1 / 2) := by
  dsimp only
  have h := complementary_bits (fun _ : Bool => false) id false true rfl (by decide)
  exact ⟨h, h ▸ payoff_duality _ _⟩
#print axioms test_le
#print axioms testers_mem
#print axioms testers_compact
#print axioms post_convex
#print axioms testers_convex
#print axioms game_convex
#print axioms game_concave
#print axioms deficiency_saddle
#print axioms game_le_error
#print axioms positive_event_tv
#print axioms game_max_error
#print axioms deficiency_game_value
#print axioms deficiency_max_min
#print axioms game_best_response
#print axioms gap_upper
#print axioms tester_width
#print axioms exists_optimal_tester
#print axioms payoff_duality
#print axioms zero_width_payoff
#print axioms constant_payoff
#print axioms checked_primal_dual
#print axioms rectangular_dual
#print axioms blind_bit_dual

end

end FEP.DeficiencyCertificate
