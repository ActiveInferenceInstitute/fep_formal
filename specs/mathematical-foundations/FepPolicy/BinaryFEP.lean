import FepPolicy.BinaryRisk
import FepSketches.finite_information

/-! Typed connection to the pinned FEP_Formal finite information module.
    Covers every valid integer encoding of predictions and preferences
    and a positive rational tolerance. No claim about a software parser follows. -/

open FEP FEP.FiniteInformation

namespace FEP.BinaryMixture

noncomputable def law (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : FiniteLaw Bool where
  mass z := if z then x else 1-x
  nonneg z := by cases z <;> simp [hx.1, sub_nonneg.mpr hx.2]
  sum_one := by simp

theorem finiteKL_risk {p t : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    finiteKL (law p hp) (law t ⟨ht.1.le, ht.2.le⟩) = risk p t := by
  have h := ht.1
  have k := sub_pos.mpr ht.2
  simp [finiteKL, law, InformationTheory.klFun, risk]
  field_simp
  ring

private theorem expand_term (z : ℝ) {t : ℝ} (ht : 0 < t) :
    z * Real.log (z / t) = z * (Real.log z - Real.log t) := by
  by_cases h : z = 0
  · simp [h]
  rw [Real.log_div h ht.ne']

/-- The projection comparison, including zero-mass atoms of the competitor. -/
theorem projected_le {x y t : ℝ}
    (hy : y ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (side : (t ≤ x ∧ x ≤ y) ∨ (y ≤ x ∧ x ≤ t)) :
    risk x t ≤ risk y t := by
  by_cases eq : x = y
  · exact le_of_eq (congrArg (fun z => risk z t) eq)
  have xi : x ∈ Set.Ioo (0:ℝ) 1 := by
    rcases side with h|h
    · exact ⟨lt_of_lt_of_le ht.1 h.1, lt_of_lt_of_le (lt_of_le_of_ne h.2 eq) hy.2⟩
    · exact ⟨lt_of_le_of_lt hy.1 (lt_of_le_of_ne h.1 (Ne.symm eq)), lt_of_le_of_lt h.2 ht.2⟩
  have xm := sub_pos.mpr xi.2
  have tm := sub_pos.mpr ht.2
  have expansion : risk y t = risk x t + risk y x +
      (y-x) * ((Real.log x - Real.log t) + (Real.log (1-t) - Real.log (1-x))) := by
    unfold risk
    rw [expand_term _ ht.1, expand_term _ tm, expand_term _ ht.1, expand_term _ tm,
        expand_term _ xi.1, expand_term _ xm]
    ring
  rw [expansion]
  refine le_trans (le_add_of_nonneg_right (risk_nonneg hy xi)) (le_add_of_nonneg_right ?_)
  rcases side with h|h
  · exact mul_nonneg (sub_nonneg.mpr h.2) (add_nonneg
      (sub_nonneg.mpr (Real.log_le_log ht.1 h.1))
      (sub_nonneg.mpr (Real.log_le_log xm (sub_le_sub_left h.1 1))))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.1) (add_nonpos
      (sub_nonpos.mpr (Real.log_le_log xi.1 h.2))
      (sub_nonpos.mpr (Real.log_le_log tm (sub_le_sub_left h.2 1))))

/-- The actual executable, over every admissible common-denominator input.
Includes the clipping branches, degenerate channels and reversed orientation. -/
theorem binary_risk (A B T M U V : ℕ) (hA : A ≤ M) (hB : B ≤ M)
    (hT : 0 < T) (hM : T < M) (hU : 0 < U) (hV : 0 < V) :
    let a := (A:ℝ)/M
    let b := (B:ℝ)/M
    let t := (T:ℝ)/M
    let (i,n) := binary A B T M U V
    0 < n ∧ i ≤ n ∧ ∀ w ∈ Set.Icc (0:ℝ) 1,
      risk (a + (i:ℝ)/n * (b-a)) t ≤ risk (a + w*(b-a)) t + (U:ℝ)/V := by
  let a := (A:ℝ)/M
  let b := (B:ℝ)/M
  let t := (T:ℝ)/M
  let r := if A ≤ B then T - A else A - T
  let d := A - B + (B - A)
  have mp : 0 < (M:ℝ) := by exact_mod_cast (Nat.lt_trans hT hM)
  have ha : a ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by unfold a; positivity, (div_le_one mp).mpr (by exact_mod_cast hA)⟩
  have hb : b ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by unfold b; positivity, (div_le_one mp).mpr (by exact_mod_cast hB)⟩
  have ht : t ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨by unfold t; positivity, (div_lt_one mp).mpr (by exact_mod_cast hM)⟩
  have he : 0 < (U:ℝ)/V := by positivity
  have cmp {x y : ℕ} (h : x ≤ y) : (x:ℝ)/M ≤ (y:ℝ)/M :=
    div_le_div_of_nonneg_right (by exact_mod_cast h) mp.le
  unfold binary
  dsimp only
  by_cases hl : r = 0 ∨ d = 0
  · rw [ite_eq_left hl]
    refine ⟨by decide, by decide, ?_⟩
    intro w hw
    change risk (a + ((0:ℕ):ℝ)/((1:ℕ):ℝ)*(b-a)) t ≤ risk (a + w*(b-a)) t + _
    simp only [Nat.cast_zero, Nat.cast_one, zero_div, zero_mul, add_zero]
    refine le_trans (projected_le (prediction_mem ha hb hw) ht ?_) (le_add_of_nonneg_right he.le)
    have cases : (T ≤ A ∧ A ≤ B) ∨ (B ≤ A ∧ A ≤ T) := by
      unfold r d at hl
      split at hl <;> omega
    rcases cases with h|h
    · exact Or.inl ⟨cmp h.1, le_add_of_nonneg_right (mul_nonneg hw.1 (sub_nonneg.mpr (cmp h.2)))⟩
    · exact Or.inr ⟨add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hw.1 (sub_nonpos.mpr (cmp h.1))), cmp h.2⟩
  rw [ite_eq_right hl]
  by_cases hr : d ≤ r
  · rw [ite_eq_left hr]
    refine ⟨by decide, by decide, ?_⟩
    intro w hw
    change risk (a + ((1:ℕ):ℝ)/((1:ℕ):ℝ)*(b-a)) t ≤ risk (a + w*(b-a)) t + _
    rw [Nat.cast_one, div_one, one_mul, add_sub_cancel]
    refine le_trans (projected_le (prediction_mem ha hb hw) ht ?_) (le_add_of_nonneg_right he.le)
    have cases : (T ≤ B ∧ B ≤ A) ∨ (A ≤ B ∧ B ≤ T) := by
      unfold r d at hr hl
      by_cases ord : A ≤ B <;> simp only [ord, ite_true, ite_false] at hr hl <;> omega
    rcases cases with h|h
    · have hba : b ≤ a := cmp h.2
      exact Or.inl ⟨cmp h.1, by nlinarith [mul_nonneg (sub_nonneg.mpr hw.2) (sub_nonneg.mpr hba)]⟩
    · have hab : a ≤ b := cmp h.1
      exact Or.inr ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr hw.2) (sub_nonneg.mpr hab)], cmp h.2⟩
  rw [ite_eq_right hr]
  have dp : 0 < d := by omega
  have dp' : 0 < (d:ℝ) := by exact_mod_cast dp
  have kp : 0 < 4*T*(M-T)*U := Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos (by decide) hT) (Nat.sub_pos_of_lt hM)) hU
  have geometry : ((r:ℝ) * ((B:ℝ)-A) = (d:ℝ) * ((T:ℝ)-A)) ∧
      ((B:ℝ)-A)^2 = (d:ℝ)^2 := by
    unfold d r at hl hr ⊢
    by_cases ord : A ≤ B
    · rw [ite_eq_left ord] at hl ⊢
      have hta : A ≤ T := by omega
      rw [Nat.sub_eq_zero_of_le ord, zero_add, Nat.cast_sub ord, Nat.cast_sub hta]
      exact ⟨mul_comm _ _, rfl⟩
    · rw [ite_eq_right ord] at hl ⊢
      have hat : T ≤ A := by omega
      have hba : B ≤ A := by omega
      rw [Nat.sub_eq_zero_of_le hba, add_zero, Nat.cast_sub hba, Nat.cast_sub hat]
      constructor <;> ring
  have cal : a + (r:ℝ)/d * (b-a) = t := by
    unfold a b t
    field_simp
    linarith [geometry.1]
  have scale : (b-a)^2 * ((4*T*(M-T)*U:ℕ):ℝ) =
      4 * (t*(1-t)) * ((U:ℝ)/V) * ((d*d*V:ℕ):ℝ) := by
    unfold a b t
    rw [← sub_div, div_pow, geometry.2]
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hM.le]
    field_simp
  have val := solve_risk (p:=r) (q:=d) (H:=d*d*V) ha hb ht he dp
    (Nat.le_of_lt (Nat.lt_of_not_ge hr)) kp cal scale
  have spec := solve_spec r d (d*d*V) _ dp (Nat.le_of_lt (Nat.lt_of_not_ge hr)) kp
  obtain ⟨i,n,eq⟩ : ∃ i n, solve r d (d*d*V) (4*T*(M-T)*U) = (i,n) := ⟨_,_,rfl⟩
  rw [eq] at val spec ⊢
  exact ⟨spec.1, spec.2.1, val⟩

/-- Uniform regret in the pinned FEP_Formal finite KL, for every real
competitor and every admissible integer encoding of binary probabilities. -/
theorem binary_finiteKL (A B T M U V : ℕ) (hA : A ≤ M) (hB : B ≤ M)
    (hT : 0 < T) (hM : T < M) (hU : 0 < U) (hV : 0 < V)
    (w : ℝ) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    let a := (A:ℝ)/M
    let b := (B:ℝ)/M
    let t := (T:ℝ)/M
    let (i,n) := binary A B T M U V
    0 < n ∧ i ≤ n ∧
    ∃ hs : a + (i:ℝ)/n * (b-a) ∈ Set.Icc (0:ℝ) 1,
    ∃ hw' : a + w * (b-a) ∈ Set.Icc (0:ℝ) 1,
    ∃ ht : t ∈ Set.Icc (0:ℝ) 1,
      finiteKL (law _ hs) (law t ht) ≤ finiteKL (law _ hw') (law t ht) + (U:ℝ)/V := by
  have mp : 0 < (M:ℝ) := by exact_mod_cast (Nat.lt_trans hT hM)
  have ha : (A:ℝ)/M ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one mp).mpr (by exact_mod_cast hA)⟩
  have hb : (B:ℝ)/M ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one mp).mpr (by exact_mod_cast hB)⟩
  have ht : (T:ℝ)/M ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨by positivity, (div_lt_one mp).mpr (by exact_mod_cast hM)⟩
  have bound := binary_risk A B T M U V hA hB hT hM hU hV
  obtain ⟨i,n,eq⟩ : ∃ i n, binary A B T M U V = (i,n) := ⟨_,_,rfl⟩
  rw [eq] at bound ⊢
  obtain ⟨hn, hi, result⟩ := bound
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have sel : (i:ℝ)/n ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one hn').mpr (by exact_mod_cast hi)⟩
  refine ⟨hn, hi, prediction_mem ha hb sel, prediction_mem ha hb hw, ⟨ht.1.le, ht.2.le⟩, ?_⟩
  rw [finiteKL_risk _ ht, finiteKL_risk _ ht]
  exact result w hw

/-- For the extracted symmetric channel, the exact selected grid point
has at most 1/262144 nats excess KL against *every* real lottery. -/
theorem demonstration (w : ℝ) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    let (i,n) := binary 5 35 24 40 1 262144
    ∃ hs : (1/8:ℝ) + (i:ℝ)/n * (7/8 - 1/8) ∈ Set.Icc (0:ℝ) 1,
    ∃ hw' : (1/8:ℝ) + w * (7/8 - 1/8) ∈ Set.Icc (0:ℝ) 1,
      finiteKL (law _ hs) (law (3/5) (by norm_num)) ≤
      finiteKL (law _ hw') (law (3/5) (by norm_num)) + 1/262144 := by
  have ha : (1/8:ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  have hb : (7/8:ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  have ht : (3/5:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by norm_num
  have he : (0:ℝ) < 1/262144 := by norm_num
  have bound := solve_risk (p:=19) (q:=30) (H:=153600) (K:=1) ha hb ht he
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  rw [show solve 19 30 153600 1 = (324,512) by decide] at bound
  rw [show binary 5 35 24 40 1 262144 = (324,512) by decide]
  have sel : (324:ℝ)/512 ∈ Set.Icc (0:ℝ) 1 := by norm_num
  refine ⟨prediction_mem ha hb sel, prediction_mem ha hb hw, ?_⟩
  rw [finiteKL_risk _ ht, finiteKL_risk _ ht]
  exact bound w hw

end FEP.BinaryMixture
