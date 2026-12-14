import NoisePeak

/-!
# The fair and deterministic endpoints

At a fair flip the normalized gap vanishes. A deterministic flip gives
a counterexample to extending the first branch's cubic lower bound.
-/
namespace NoiseBoundary
open VariableChannel PreferenceBounds ProductComparison RangeCore NoiseRange NoiseWidth NoisePeak
noncomputable section

theorem no_width (h : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1) : width h = 0 := by
  rw [width,(threshold_one_iff h .fixed).mpr rfl,(threshold_one_iff h .free).mpr rfl]
  exact sub_self _

theorem deterministic (h : (0:ℝ) ∈ Set.Icc (0:ℝ) 1) (m : Margins) :
    leastProduct m (firstTie h m) = 1/16 := by
  obtain ⟨hu,hz⟩ := firstTie_spec h m
  have hl : Real.log (1/16) = -4 * Real.log 2 := by
    rw [show (1/16:ℝ) = ((2:ℝ)^4)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    norm_num
  unfold lower signal at hz
  norm_num at hz
  rw [← Real.exp_log (leastProduct_pos m hu),← Real.exp_log (by norm_num : (0:ℝ) < 1/16)]
  congr 1
  linarith

theorem cubic_fails (h : (0:ℝ) ∈ Set.Icc (0:ℝ) 1) :
    width h < (radius (firstTie h .fixed))^3 / 4 := by
  let u := firstTie h .free
  let v := firstTie h .fixed
  have hu : 1 ≤ u := (firstTie_spec h .free).1
  have hv : 1 ≤ v := (firstTie_spec h .fixed).1
  have pu : 0 < u := by linarith
  have pv : 0 < v := by linarith
  have hr (m : Margins) : leastProduct m (firstTie h m) = 1/16 := deterministic h m
  have hi : 37/10 < u := by
    apply ((leastProduct_strictAntiOn .free).lt_iff_gt hu (by norm_num)).mp
    unfold u
    rw [hr]
    norm_num [leastProduct]
  have lo : 20/3 < v := by
    apply ((leastProduct_strictAntiOn .fixed).lt_iff_gt hv (by norm_num)).mp
    unfold v
    rw [hr]
    norm_num [leastProduct]
  have up : v < 15/2 := by
    apply ((leastProduct_strictAntiOn .fixed).lt_iff_gt (by norm_num) hv).mp
    unfold v
    rw [hr]
    norm_num [leastProduct]
  have hx : 27/37 < radius u := by unfold radius; field_simp; linarith
  have hl : 17/20 < radius v := by unfold radius; field_simp; linarith
  have hy : radius v < 13/15 := by unfold radius; field_simp; linarith
  have hh := pow_lt_pow_left₀ hl (by norm_num) (by norm_num : 3 ≠ 0)
  change radius v - radius u < (radius v)^3 / 4
  linarith only [hx,hy,hh]

end
end NoiseBoundary
