module
public import FepSketches.state_resolution
public import FepSketches.generalized_inference

@[expose] public section

/-!
# Comparing independent minima at two state resolutions

The certificate encloses a minimum value, even when no rational minimizer
exists. The endpoints are positive rationals in the generated experiments.
The optimizing state law can be different at each resolution.
-/

open FEP FEP.FiniteInformation FEP.StateResolution FEP.VariationalDuality
open FEP.GeneralizedInference

noncomputable section
namespace OntologyReplay

variable {S Y : Type*} [Fintype S] [Fintype Y]

/-- Infimum on the prediction's support, with the observed score fixed. -/
def minimumCost (past : ℝ) (r : FiniteLaw S) (A : FiniteKernel S Y) (c : FiniteLaw Y) : ℝ :=
  sInf {z | ∃ b : FiniteLaw S, (∀ i, b i ≠ 0 → 0 < r i) ∧ generalized past b r A c = z}

/-- The interval is in units of D times the cost, on a natural log scale. -/
structure LogBand (D : ℕ) (x lo hi : ℝ) : Prop where
  scale : 0 < (D : ℝ)
  left : 0 < lo
  right : 0 < hi
  lower : Real.log lo ≤ (D : ℝ) * x
  upper : (D : ℝ) * x ≤ Real.log hi

variable {D : ℕ} {x y l u l' u' : ℝ}

theorem LogBand.sub (hx : LogBand D x l u) (hy : LogBand D y l' u') :
    LogBand D (x - y) (l / u') (u / l') := by
  refine ⟨hx.scale, div_pos hx.left hy.right, div_pos hx.right hy.left, ?_, ?_⟩
  · rw [Real.log_div hx.left.ne' hy.right.ne', mul_sub]
    exact sub_le_sub hx.lower hy.upper
  · rw [Real.log_div hx.right.ne' hy.left.ne', mul_sub]
    exact sub_le_sub hx.upper hy.lower

theorem LogBand.positive (h : LogBand D x l u) (hl : 1 < l) : 0 < x :=
  pos_of_mul_pos_right ((Real.log_pos hl).trans_le h.lower) h.scale.le

theorem LogBand.negative (h : LogBand D x l u) (hu : u < 1) : x < 0 :=
  neg_of_mul_neg_right (h.upper.trans_lt (Real.log_neg h.right hu)) h.scale.le

theorem LogBand.zero (h : LogBand D x l u) (hl : l = 1) (hu : u = 1) : x = 0 := by
  have eq := le_antisymm (hu ▸ h.upper : (D : ℝ) * x ≤ Real.log 1)
    (hl ▸ h.lower : Real.log 1 ≤ (D : ℝ) * x)
  rw [Real.log_one] at eq
  exact (mul_eq_zero.mp eq).resolve_left h.scale.ne'

private theorem mean_bounds (b : FiniteLaw S) (f : S → ℝ) (d p a z : ℝ)
    (h : ∀ i, b i ≠ 0 → a ≤ d * (p + f i) ∧ d * (p + f i) ≤ z) :
    a ≤ d * (p + expectation b f) ∧ d * (p + expectation b f) ≤ z := by
  let g := fun i => d * (p + f i)
  have weighted (i : S) : b i * a ≤ b i * g i ∧ b i * g i ≤ b i * z := by
    by_cases hi : b i = 0
    · simp [hi]
    exact ⟨mul_le_mul_of_nonneg_left (h i hi).1 (b.nonneg i),
      mul_le_mul_of_nonneg_left (h i hi).2 (b.nonneg i)⟩
  have lower := Finset.sum_le_sum (s := Finset.univ) fun i _ => (weighted i).1
  have upper := Finset.sum_le_sum (s := Finset.univ) fun i _ => (weighted i).2
  have avg : ∑ i, b i * g i = d * (p + expectation b f) := by
    simp only [g, mul_left_comm (b _) d, ← Finset.mul_sum, expectation,
      mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, b.sum_one, one_mul]
  rw [avg, ← Finset.sum_mul, b.sum_one, one_mul] at lower upper
  exact ⟨lower, upper⟩

/-- The lower bound applies to every supported competitor by the two KL
remainders. The upper bound only needs the proposed law a. Multiplying by
the observed factor v includes the evidence and recognition cost. -/
theorem minimum_band (past : ℝ) (a r : FiniteLaw S) (A : FiniteKernel S Y) (c : FiniteLaw Y)
    (D : ℕ) (m : S → Y → ℕ) (v lo hi : ℝ) (hD : 0 < D)
    (hv : 0 < v) (hlo : 0 < lo) (hhi : 0 < hi) (hp : Real.log v = (D : ℝ) * past)
    (hm : ∀ i j, (m i j : ℝ) = D * A i j)
    (ha : ∀ i, 0 < a i ↔ 0 < r i) (hc : ∀ j, A.predictive r j ≠ 0 → 0 < c j)
    (bounds : ∀ i, 0 < r i → lo ≤ v * marginalProduct a r A c D m i ∧
      v * marginalProduct a r A c D m i ≤ hi) :
    LogBand D (minimumCost past r A c) lo hi := by
  obtain ⟨w, hw, best⟩ := exists_minimizer past r A c hc
  have least : IsLeast {z | ∃ b : FiniteLaw S, (∀ i, b i ≠ 0 → 0 < r i) ∧
      generalized past b r A c = z} (generalized past w r A c) := by
    refine ⟨⟨w, hw, rfl⟩, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    exact best b hb
  rw [minimumCost, least.csInf_eq]
  have mid (b : FiniteLaw S) (hb : ∀ i, b i ≠ 0 → 0 < r i) :=
    mean_bounds b (marginalCost a r A c) D past (Real.log lo) (Real.log hi) (by
      intro i hi
      have h := hb i hi
      obtain ⟨pos, eq⟩ := marginalProduct_spec a r A c D m hm ha hc i h
      rw [mul_add, ← hp, ← eq, ← Real.log_mul hv.ne' pos.ne']
      exact ⟨Real.log_le_log hlo (bounds i h).1, Real.log_le_log (mul_pos hv pos) (bounds i h).2⟩)
  have haa : ∀ i, a i ≠ 0 → 0 < a i := fun i h => lt_of_le_of_ne (a.nonneg i) h.symm
  have har : ∀ i, a i ≠ 0 → 0 < r i := fun i h => (ha i).mp (haa i h)
  have dp : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨dp, hlo, hhi, (mid w hw).1.trans (mul_le_mul_of_nonneg_left ?_ dp.le), ?_⟩
  · rw [generalized_expansion past w a r A c hw (fun i h => (ha i).mpr (hw i h)) hc]
    exact (le_add_of_nonneg_right (finiteKL_nonneg w a)).trans
      (le_add_of_nonneg_right (finiteKL_nonneg _ _))
  · apply (mul_le_mul_of_nonneg_left (best a har) dp.le).trans
    rw [generalized_expansion past a a r A c har haa hc, finiteKL_self, finiteKL_self,
      add_zero, add_zero]
    exact (mid a har).2

end OntologyReplay
end
