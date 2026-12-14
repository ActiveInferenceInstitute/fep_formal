import NoiseWidth

/-!
# Sharp maximum of the normalized threshold separation
The width measured in inverse box size is largest at the change of extremizer.
-/
namespace NoisePeak
open VariableChannel PreferenceBounds RangeCore NoiseRange NoiseWidth
noncomputable section

def c := Real.sqrt (2/3)

theorem c_spec : 2/3 < c ∧ c < 1 ∧ c^2 = 2/3 := by
  have h : c^2 = 2/3 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ c := Real.sqrt_nonneg _
  exact ⟨by nlinarith, by nlinarith, h⟩

theorem below {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hy1 : y < 1)
    (h : x < 2/3) (identity : 1 - 2*x^2 = (1-y^2)^2) :
    y - x < c - 2/3 := by
  obtain ⟨hc,hc1,hc2⟩ := c_spec
  have he : (1/3:ℝ)^2 < (1-y^2)^2 := by nlinarith
  have hy2 : y^2 < 2/3 := by
    have hp : 0 ≤ 1-y^2 := by nlinarith
    have := (sq_lt_sq₀ (by norm_num) hp).mp he
    linarith
  have hyc : y < c := (sq_lt_sq₀ hy (by linarith)).mp (hy2.trans_eq hc2.symm)
  have hcx : c*y ≤ x := by
    apply (sq_le_sq₀ (mul_nonneg (by linarith) hy) hx).mp
    rw [mul_pow,hc2]
    linarith only [identity,mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hy2.le)]
  linarith only [hc2,hcx,mul_pos (sub_pos.mpr hyc) (sub_pos.mpr hc1)]

theorem above {x y : ℝ} (hy : 0 ≤ y) (hy1 : y < 1) (h : 2/3 < x)
    (identity : (1-x)^3 * (1+3*x) = (1-y^2)^2) :
    y - x < c - 2/3 := by
  obtain ⟨hc,_,hc2⟩ := c_spec
  let d := x-2/3
  have hd : 0 < d := sub_pos.mpr h
  have hp : 0 < 1-y^2 := by nlinarith
  have tangent : 1/3 - 4*d/3 ≤ 1-y^2 := by
    by_cases ht : d ≤ 1/4
    · have h2 : 0 ≤ 2/9 - 3*d^2 := by nlinarith
      apply (sq_le_sq₀ (by linarith) hp.le).mp
      rw [← identity]
      have hk := mul_nonneg (sq_nonneg d) h2
      unfold d at *
      linarith only [hk]
    · linarith
  have hlt : y^2 < (c+d)^2 := by
    linarith only [tangent,hc2,mul_pos (sub_pos.mpr hc) hd,sq_nonneg d]
  have hyc := (sq_lt_sq₀ hy (by linarith)).mp hlt
  unfold d at hyc
  linarith

def width {e : ℝ} (he : e ∈ Set.Icc (0:ℝ) 1) :=
  radius (firstTie he .fixed) - radius (firstTie he .free)

variable {e : ℝ} (he : e ∈ Set.Icc (0:ℝ) 1)

theorem sharp :
    width he ≤ c - 2/3 ∧ (width he = c - 2/3 ↔ firstTie he .free = 3) := by
  let u := firstTie he .free
  let v := firstTie he .fixed
  have hu : 1 ≤ u := (firstTie_spec he .free).1
  have hv : 1 ≤ v := (firstTie_spec he .fixed).1
  have pu : 0 < u := by linarith
  have pv : 0 < v := by linarith
  have hx : 0 ≤ radius u := sub_nonneg.mpr (box_one hu).1
  have hy : 0 ≤ radius v := sub_nonneg.mpr (box_one hv).1
  have hy1 : radius v < 1 := sub_lt_self _ (by positivity)
  have hp : leastProduct .free u = leastProduct .fixed v := matching_products he
  rw [show leastProduct .fixed v = (1-(radius v)^2)^2 by
        unfold leastProduct radius
        field_simp
        ring] at hp
  change radius v - radius u ≤ _ ∧ (radius v - radius u = _ ↔ u = 3)
  rcases lt_trichotomy u 3 with h|h|h
  · have hl : radius u < 2/3 := by unfold radius; field_simp; linarith
    rw [show leastProduct .free u = 1 - 2*(radius u)^2 by
        unfold leastProduct radius
        rw [ite_eq_left h.le]
        field_simp
        ring] at hp
    have hi := below hx hy hy1 hl hp
    exact ⟨hi.le,iff_of_false hi.ne h.ne⟩
  · rw [h] at hp ⊢
    norm_num [leastProduct] at hp
    obtain ⟨hc,_,hc2⟩ := c_spec
    have h1 : 0 ≤ 1-(radius v)^2 := by nlinarith
    have h2 : (1/3:ℝ)^2 = (1-(radius v)^2)^2 := by linarith only [hp]
    have h3 := (sq_eq_sq₀ (by norm_num) h1).mp h2
    have hh : radius v = c := (sq_eq_sq₀ hy (by linarith)).mp (by linarith)
    rw [hh,show radius 3 = 2/3 by norm_num [radius]]
    simp
  · have hl : 2/3 < radius u := by unfold radius; field_simp; linarith
    rw [show leastProduct .free u = (1-radius u)^3 * (1+3*radius u) by
        unfold leastProduct radius
        rw [ite_eq_right h.not_ge]
        field_simp
        ring] at hp
    have hi := above hy hy1 hl hp
    exact ⟨hi.le,iff_of_false hi.ne h.ne'⟩

theorem characterize :
    width he = c - 2/3 ↔ signal e = Real.log 9 / 4 := by
  rw [(sharp he).2]
  obtain ⟨hu,hzero⟩ := firstTie_spec he .free
  have h3 : lower .free (signal e) 3 = signal e - Real.log 9 / 4 := by
    rw [lower,show leastProduct .free 3 = (9:ℝ)⁻¹ by norm_num [leastProduct],
      Real.log_inv]
    ring
  constructor
  · intro h
    rw [h] at hzero
    linarith
  intro h
  exact (lower_strict .free (signal e)).injOn hu (by norm_num) (by linarith)

theorem two_maximizers :
    ∃ t ∈ Set.Ioo (0:ℝ) (1/2), ∀ (e : ℝ) (he : e ∈ Set.Icc (0:ℝ) 1),
      width he = c - 2/3 ↔ e = t ∨ e = 1-t := by
  let q := Real.log 9 / 4
  have h0 : q < signal 0 := by
    have ht := Real.log_lt_log (by norm_num : (0:ℝ) < 9)
        (by norm_num : (9:ℝ) < 2^4)
    rw [Real.log_pow] at ht
    unfold q signal
    norm_num at *
    linarith
  have hh : signal (1/2) < q := by
    rw [(zero_iff_fair (by norm_num : (1:ℝ)/2 ∈ Set.Icc (0:ℝ) 1)).mpr rfl]
    exact div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have cont : Continuous signal := by
    exact (continuous_const.add Real.continuous_mul_log).add
      (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))
  obtain ⟨t,ht,htq⟩ := intermediate_value_Icc'
    (by norm_num : (0:ℝ) ≤ 1/2) cont.continuousOn ⟨hh.le,h0.le⟩
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (by
    intro h
    rw [h] at h0
    linarith)
  have hth : t < 1/2 := lt_of_le_of_ne ht.2 (by
    intro h
    rw [← h] at hh
    linarith)
  refine ⟨t,⟨ht0,hth⟩,?_⟩
  intro r hr
  rw [characterize hr]
  change signal r = q ↔ _
  rw [← htq]
  constructor
  · intro h
    by_cases half : r ≤ 1/2
    · exact Or.inl (NoiseOrder.signal_strict.injOn ⟨hr.1,half⟩ ht h)
    have ht' : 1-r = t := NoiseOrder.signal_strict.injOn
      (show 1-r ∈ Set.Icc (0:ℝ) (1/2) from ⟨sub_nonneg.mpr hr.2,by linarith⟩)
      ht ((NoiseOrder.signal_flip r).trans h)
    exact Or.inr (by linarith)
  rintro (rfl|rfl)
  · rfl
  exact NoiseOrder.signal_flip _

end
end NoisePeak
