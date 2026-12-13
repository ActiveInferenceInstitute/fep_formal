import ChannelDescent

/-!
A finite trajectory law incurs one path KL penalty and any finite
collection of weighted observation costs. A state x : X is a whole
admissible path. Blocks may have different alphabets. No factorization
of the path law or conditional independence between blocks is used.
-/

namespace PathDescent
open FEP FEP.FiniteInformation SensorOptimality ChannelDescent
noncomputable section

variable {X I : Type*} {Y : I → Type*} [Fintype X] [Fintype I] [∀ i, Fintype (Y i)]
variable (r : FiniteLaw X) (A : ∀ i, FiniteKernel X (Y i))
  (c : ∀ i, FiniteLaw (Y i)) (p : I → ℝ) (z : FiniteLaw X)

/-- Charge the whole path law once, even for overlapping blocks. -/
def cost (b : FiniteLaw X) : ℝ :=
  finiteKL b r + ∑ i, p i * (finiteKL ((A i).predictive b) (c i) + conditionalEntropy b (A i))

def complexity (x : X) : ℝ := Real.log (z x) - Real.log (r x)

def gradient (x : X) : ℝ :=
  complexity r z x + ∑ i, p i * (score r (A i) (c i) z x - complexity r z x)

/-- The part of the Bregman remainder associated with reports. -/
def reportKL (b : FiniteLaw X) : ℝ :=
  ∑ i, p i * finiteKL ((A i).predictive b) ((A i).predictive z)

def total : ℝ := ∑ i, p i

variable (hr : ∀ x, 0 < r x) (hc : ∀ i y, 0 < c i y) (hp : ∀ i, 0 ≤ p i)
  (hz : ∀ x, 0 < z x) (ha : ∀ i y, 0 < (A i).predictive z y)

include hr hz in
theorem path_complexity (b : FiniteLaw X) :
    finiteKL b r = finiteKL b z + ∑ x, b x * complexity r z x := by
  rw [finiteKL_eq_crossEntropy_sub_entropy _ _ hr,
    finiteKL_eq_crossEntropy_sub_entropy _ _ hz]
  simp only [crossEntropy, complexity, mul_sub, Finset.sum_sub_distrib, neg_mul, Finset.sum_neg_distrib]
  ring

include hr hc hz ha in
theorem expansion (b : FiniteLaw X) :
    cost r A c p b = finiteKL b z + reportKL A p z b + ∑ x, b x * gradient r A c p z x := by
  have piece (i : I) :
      finiteKL ((A i).predictive b) (c i) + conditionalEntropy b (A i) =
        finiteKL ((A i).predictive b) ((A i).predictive z) +
        ∑ x, b x * (score r (A i) (c i) z x - complexity r z x) := by
    have d := decomposition r (A i) (c i) z hr (hc i) hz (ha i) b
    rw [future, path_complexity r z hr hz b] at d
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith only [d]
  rw [cost, path_complexity r z hr hz b]
  simp only [piece, gradient, reportKL, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i x =>
    p i * (b x * (score r (A i) (c i) z x - complexity r z x)))]
  simp_rw [mul_left_comm (p _) (b _)]
  ring

include hr hc hz ha in
theorem excess_cost (b : FiniteLaw X) :
    cost r A c p b - cost r A c p z = finiteKL b z + reportKL A p z b +
      ∑ x, (b x - z x) * gradient r A c p z x := by
  rw [expansion r A c p z hr hc hz ha b, expansion r A c p z hr hc hz ha z]
  simp only [reportKL, finiteKL_self, mul_zero, Finset.sum_const_zero, sub_mul,
    Finset.sum_sub_distrib]
  ring

include hp in
theorem total_nonneg : 0 ≤ total p := Finset.sum_nonneg fun i _ => hp i

include hp in
theorem report_nonneg (b : FiniteLaw X) : 0 ≤ reportKL A p z b :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (finiteKL_nonneg _ _)

include hp hz ha in
theorem report_upper (b : FiniteLaw X) :
    reportKL A p z b ≤ total p * finiteKL b z := by
  rw [reportKL, total, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (sparse_data_processing b z (A i) hz (ha i)) (hp i)

variable [Nonempty X]

include hr hc hp hz ha in
theorem step_identity (b : FiniteLaw X) :
    let w := tilt z hz (fun x => gradient r A c p z x / (1 + total p))
    cost r A c p b - cost r A c p z = (1 + total p) * finiteKL b w -
      total p * finiteKL b z + reportKL A p z b - (1 + total p) * finiteKL z w := by
  dsimp only
  have h : 0 < 1 + total p := add_pos_of_pos_of_nonneg zero_lt_one (total_nonneg p hp)
  rw [excess_cost r A c p z hr hc hz ha, tilt_cost, tilt_cost, finiteKL_self]
  simp only [sub_mul, Finset.sum_sub_distrib, ← mul_div_assoc, ← Finset.sum_div]
  field_simp [h.ne']
  ring

include hr hc hp hz ha in
theorem comparison (b : FiniteLaw X) :
    let w := tilt z hz (fun x => gradient r A c p z x / (1 + total p))
    cost r A c p w - cost r A c p b + (1 + total p) * finiteKL b w ≤ total p * finiteKL b z := by
  let w := tilt z hz (fun x => gradient r A c p z x / (1 + total p))
  have hb := step_identity r A c p z hr hc hp hz ha b
  have hw := step_identity r A c p z hr hc hp hz ha w
  have hd := report_upper A p z hp hz ha w
  dsimp only at hb hw ⊢
  rw [show finiteKL w w = 0 from finiteKL_self w] at hw
  linarith only [hb, hw, hd, report_nonneg A p z hp b]

include hr hc hp hz ha in
theorem descent :
    let w := tilt z hz (fun x => gradient r A c p z x / (1 + total p))
    cost r A c p w + (1 + total p) * finiteKL z w ≤ cost r A c p z := by
  have h := comparison r A c p z hr hc hp hz ha z
  dsimp only at h ⊢
  rw [finiteKL_self] at h
  linarith only [h]

/-- Stay on the interior of the single feasible path simplex. -/
def advance (u : Interior X) : Interior X :=
  ⟨tilt u.val u.property (fun x => gradient r A c p u.val x / (1 + total p)), tilt_pos _ _ _⟩

def iterate (u : Interior X) : ℕ → Interior X
  | 0 => u
  | n + 1 => advance r A c p (iterate u n)

variable (u : Interior X) (hu : ∀ i y, 0 < (A i).predictive u.val y)
  (best : FiniteLaw X) (hb : ∀ b, cost r A c p best ≤ cost r A c p b)

include hr hc hp hu hb in
theorem iterate_bound (n : ℕ) :
    finiteKL best (iterate r A c p u n).val ≤
      (total p / (1 + total p)) ^ n * finiteKL best u.val := by
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
    let v := iterate r A c p u n
    have h := comparison r A c p v.val hr hc hp v.property
      (fun i => reachable (A i) u v (hu i)) best
    change cost r A c p (advance r A c p v).val - cost r A c p best +
      (1 + total p) * finiteKL best (advance r A c p v).val ≤ total p * finiteKL best v.val at h
    have h0 := total_nonneg p hp
    have pos : 0 < 1 + total p := by positivity
    rw [pow_succ', mul_assoc, div_mul_eq_mul_div]
    apply (le_div_iff₀' pos).mpr
    apply le_trans _ (mul_le_mul_of_nonneg_left ih h0)
    change (1 + total p) * finiteKL best (advance r A c p v).val ≤ total p * finiteKL best v.val
    linarith only [h, hb (advance r A c p v).val]

include hr hc hp hu hb in
theorem gap_bound (n : ℕ) :
    cost r A c p (iterate r A c p u (n+1)).val - cost r A c p best ≤
      total p * ((total p / (1 + total p)) ^ n * finiteKL best u.val) := by
  let v := iterate r A c p u n
  have step := comparison r A c p v.val hr hc hp v.property
    (fun i => reachable (A i) u v (hu i)) best
  have h0 := total_nonneg p hp
  apply le_trans _ (mul_le_mul_of_nonneg_left (iterate_bound r A c p hr hc hp u hu best hb n) h0)
  have h1 := mul_nonneg (add_nonneg zero_le_one h0) (finiteKL_nonneg best (advance r A c p v).val)
  dsimp only at step
  change cost r A c p (advance r A c p v).val - cost r A c p best ≤ total p * finiteKL best v.val
  exact le_trans (le_add_of_nonneg_right h1) step

end
end PathDescent

#print axioms PathDescent.path_complexity
#print axioms PathDescent.expansion
#print axioms PathDescent.excess_cost
#print axioms PathDescent.total_nonneg
#print axioms PathDescent.report_nonneg
#print axioms PathDescent.report_upper
#print axioms PathDescent.step_identity
#print axioms PathDescent.comparison
#print axioms PathDescent.descent
#print axioms PathDescent.iterate_bound
#print axioms PathDescent.gap_bound
