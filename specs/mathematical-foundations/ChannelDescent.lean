import SensorOptimality

/-!
Iteration of relative-entropy descent for the *future* contribution.
The candidate b is arbitrary. Its state masses may vanish. The channel
can have structural zeros. Each retained output must be reachable.
-/

namespace ChannelDescent
open FEP FEP.FiniteInformation SensorOptimality
noncomputable section

variable {S O : Type*} [Fintype S] [Fintype O] [Nonempty S]

omit [Nonempty S] in
/-- Jensen's inequality within each reported outcome. Zero channel entries
receive zero weight. Input law p may put zero mass on some states. -/
theorem sparse_data_processing (p z : FiniteLaw S) (A : FiniteKernel S O)
    (hz : ∀ s, 0 < z s) (hout : ∀ o, 0 < A.predictive z o) :
    finiteKL (A.predictive p) (A.predictive z) ≤ finiteKL p z := by
  let gain (s : S) := InformationTheory.klFun (p s / z s)
  have perOutput (o : O) :
      A.predictive z o * InformationTheory.klFun (A.predictive p o / A.predictive z o)
        ≤ ∑ s, z s * A s o * gain s := by
    let weight (s : S) := z s * A s o / A.predictive z o
    have pos : ∀ s ∈ Finset.univ, 0 ≤ weight s :=
      fun s _ => div_nonneg (mul_nonneg (hz s).le (A.nonneg s o)) (hout o).le
    have norm : ∑ s, weight s = 1 := by
      simp only [weight, ← Finset.sum_div]
      change A.predictive z o / A.predictive z o = 1
      exact div_self (hout o).ne'
    have mem : ∀ s ∈ Finset.univ, p s / z s ∈ Set.Ici (0 : ℝ) :=
      fun s _ => div_nonneg (p.nonneg s) (hz s).le
    have avg : ∑ s, weight s * (p s / z s) = A.predictive p o / A.predictive z o := by
      rw [FiniteKernel.predictive_mass p, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro s _
      dsimp [weight]
      field_simp [(hz s).ne']
    have h := InformationTheory.convexOn_klFun.map_sum_le pos norm mem
    simp only [smul_eq_mul] at h
    rw [avg] at h
    apply le_trans (mul_le_mul_of_nonneg_left h (hout o).le)
    rw [Finset.mul_sum]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro s _
    unfold weight
    rw [← mul_assoc, mul_div_cancel₀ _ (hout o).ne']
  refine (Finset.sum_le_sum (s := Finset.univ) fun o _ => perOutput o).trans_eq ?_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.sum_mul, ← Finset.mul_sum, A.sum_one, mul_one]

def normalizer (z : FiniteLaw S) (g : S → ℝ) : ℝ :=
  ∑ s, z s * Real.exp (-g s)

theorem normalizer_pos (z : FiniteLaw S) (hz : ∀ s, 0 < z s) (g : S → ℝ) :
    0 < normalizer z g :=
  Finset.sum_pos (fun s _ => mul_pos (hz s) (Real.exp_pos _)) Finset.univ_nonempty

def tilt (z : FiniteLaw S) (hz : ∀ s, 0 < z s) (g : S → ℝ) : FiniteLaw S where
  mass s := z s * Real.exp (-g s) / normalizer z g
  nonneg s := (div_pos (mul_pos (hz s) (Real.exp_pos _)) (normalizer_pos z hz g)).le
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self (normalizer_pos z hz g).ne'

theorem tilt_pos (z : FiniteLaw S) (hz : ∀ s, 0 < z s) (g : S → ℝ) (s : S) :
    0 < tilt z hz g s :=
  div_pos (mul_pos (hz s) (Real.exp_pos _)) (normalizer_pos z hz g)

theorem tilt_cost (z : FiniteLaw S) (hz : ∀ s, 0 < z s) (g : S → ℝ) (b : FiniteLaw S) :
    finiteKL b (tilt z hz g) = finiteKL b z + (∑ s, b s * g s) + Real.log (normalizer z g) := by
  rw [finiteKL_eq_crossEntropy_sub_entropy _ _ (tilt_pos z hz g),
      finiteKL_eq_crossEntropy_sub_entropy _ _ hz]
  have h : crossEntropy b (tilt z hz g) = crossEntropy b z +
      (∑ s, b s * g s) + ∑ s, b s * Real.log (normalizer z g) := by
    rw [crossEntropy, crossEntropy, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    have ht : Real.log (tilt z hz g s) =
        Real.log (z s) - g s - Real.log (normalizer z g) := by
      change Real.log (z s * Real.exp (-g s) / normalizer z g) = _
      rw [Real.log_div (mul_pos (hz s) (Real.exp_pos _)).ne' (normalizer_pos z hz g).ne',
        Real.log_mul (hz s).ne' (Real.exp_pos _).ne', Real.log_exp, sub_eq_add_neg]
      ring
    rw [ht]
    ring
  rw [h, ← Finset.sum_mul, b.sum_one, one_mul]
  ring

variable (r : FiniteLaw S) (A : FiniteKernel S O) (c : FiniteLaw O) (z : FiniteLaw S)
  (hr : ∀ s, 0 < r s) (hc : ∀ o, 0 < c o)
  (hz : ∀ s, 0 < z s) (hout : ∀ o, 0 < A.predictive z o)

include hr hc hz hout

theorem full_identity (b : FiniteLaw S) :
    let v := tilt z hz (score r A c z)
    future r A c b - future r A c z =
      finiteKL b v + finiteKL (A.predictive b) (A.predictive z) - finiteKL z v := by
  dsimp only
  rw [excess r A c z hr hc hz hout b, tilt_cost, tilt_cost, finiteKL_self]
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

theorem half_identity (b : FiniteLaw S) :
    let w := tilt z hz (fun s => score r A c z s / 2)
    future r A c b - future r A c z = 2 * finiteKL b w - finiteKL b z +
      finiteKL (A.predictive b) (A.predictive z) - 2 * finiteKL z w := by
  dsimp only
  rw [excess r A c z hr hc hz hout b, tilt_cost, tilt_cost, finiteKL_self]
  simp only [sub_mul, Finset.sum_sub_distrib, ← mul_div_assoc, ← Finset.sum_div]
  ring

theorem comparison (b : FiniteLaw S) :
    let w := tilt z hz (fun s => score r A c z s / 2)
    future r A c w - future r A c b + 2 * finiteKL b w ≤ finiteKL b z := by
  let w := tilt z hz (fun s => score r A c z s / 2)
  have hb := half_identity r A c z hr hc hz hout b
  have hw := half_identity r A c z hr hc hz hout w
  have hd := sparse_data_processing w z A hz hout
  dsimp only at hb hw ⊢
  linarith only [hb, hw, hd, finiteKL_self w, finiteKL_nonneg (A.predictive b) (A.predictive z)]

theorem descent :
    let w := tilt z hz (fun s => score r A c z s / 2)
    future r A c w + 2 * finiteKL z w ≤ future r A c z := by
  have h := comparison r A c z hr hc hz hout z
  dsimp only at h ⊢
  linarith [finiteKL_self z]

theorem certificate (b : FiniteLaw S) :
    future r A c z - future r A c b ≤ finiteKL z (tilt z hz (score r A c z)) := by
  have h := full_identity r A c z hr hc hz hout b
  dsimp only at h
  linarith only [h, finiteKL_nonneg b (tilt z hz (score r A c z)),
    finiteKL_nonneg (A.predictive b) (A.predictive z)]

theorem halving (best : FiniteLaw S)
    (hbest : ∀ b, future r A c best ≤ future r A c b) :
    let w := tilt z hz (fun s => score r A c z s / 2)
    finiteKL best w ≤ finiteKL best z / 2 := by
  have h := comparison r A c z hr hc hz hout best
  dsimp only at h ⊢
  linarith only [h, hbest (tilt z hz (fun s => score r A c z s / 2))]

/-- A positive state law on the retained support. -/
abbrev Interior (S : Type*) [Fintype S] := {b : FiniteLaw S // ∀ s, 0 < b s}

def nextLaw (r : FiniteLaw S) (A : FiniteKernel S O) (c : FiniteLaw O)
    (u : Interior S) : Interior S :=
  ⟨tilt u.val u.property (fun s => score r A c u.val s / 2), tilt_pos _ _ _⟩

/-- An iteration is defined for all n. No sequence of positivity hypotheses
needs to be supplied by the user. -/
def walk (r : FiniteLaw S) (A : FiniteKernel S O) (c : FiniteLaw O)
    (u : Interior S) : ℕ → Interior S
  | 0 => u
  | n + 1 => nextLaw r A c (walk r A c u n)

omit [Nonempty S] hr hc hz hout in
theorem reachable (A : FiniteKernel S O) (u v : Interior S)
    (h : ∀ o, 0 < A.predictive u.val o) (o : O) :
    0 < A.predictive v.val o := by
  have ho := h o
  rw [FiniteKernel.predictive_mass] at ho ⊢
  have some : ∃ s, 0 < A s o := by
    by_contra! none
    exact ho.not_ge (Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (u.property i).le (none i))
  obtain ⟨s, hs⟩ := some
  exact Finset.sum_pos' (fun i _ => mul_nonneg (v.property i).le (A.nonneg i o))
    ⟨s, Finset.mem_univ s, mul_pos (v.property s) hs⟩

omit hz hout in
/-- The estimate is for KL with the minimizer in its first argument. -/
theorem iterate_bound (u : Interior S) (h : ∀ o, 0 < A.predictive u.val o)
    (best : FiniteLaw S) (hb : ∀ b, future r A c best ≤ future r A c b) (n : ℕ) :
    finiteKL best (walk r A c u n).val ≤ finiteKL best u.val / 2^n := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    let t := walk r A c u n
    have half := halving r A c t.val hr hc t.property (reachable A u t h) best hb
    rw [pow_succ, div_mul_eq_div_div]
    refine le_trans half (div_le_div_of_nonneg_right ih (by norm_num))

omit hz hout in
/-- Objective error after n+1 steps is controlled by the initial KL,
even though a single step need not halve the objective error. -/
theorem gap_bound (u : Interior S) (h : ∀ o, 0 < A.predictive u.val o)
    (best : FiniteLaw S) (hb : ∀ b, future r A c best ≤ future r A c b) (n : ℕ) :
    future r A c (walk r A c u (n+1)).val - future r A c best ≤ finiteKL best u.val / 2^n := by
  let t := walk r A c u n
  have step := comparison r A c t.val hr hc t.property (reachable A u t h) best
  dsimp only at step
  apply le_trans _ (iterate_bound r A c hr hc u h best hb n)
  change future r A c (nextLaw r A c t).val - future r A c best ≤ finiteKL best t.val
  have hn := finiteKL_nonneg best (nextLaw r A c t).val
  dsimp [nextLaw] at hn ⊢
  linarith only [step, hn]

end
end ChannelDescent

#print axioms ChannelDescent.full_identity
#print axioms ChannelDescent.half_identity
#print axioms ChannelDescent.comparison
#print axioms ChannelDescent.descent
#print axioms ChannelDescent.certificate
#print axioms ChannelDescent.halving
#print axioms ChannelDescent.sparse_data_processing
#print axioms ChannelDescent.reachable
#print axioms ChannelDescent.iterate_bound
#print axioms ChannelDescent.gap_bound
