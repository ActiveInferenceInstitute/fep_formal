import ConstructiveCutoff

/-! Exact endpoint controls and the strict unit-price threshold. -/

namespace SensorCutoff
noncomputable section
open Real InformationPrice

theorem lower_endpoint {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    kl 0 q ≤ q / (1-q) := by
  refine (binary_upper le_rfl zero_le_one hq hq').trans ?_
  have hp := sub_pos.mpr hq'
  apply le_of_eq
  field_simp
  ring

theorem upper_endpoint {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    kl 1 q ≤ (1-q) / q := by
  refine (binary_upper zero_le_one le_rfl hq hq').trans ?_
  have hp := sub_pos.mpr hq'
  apply le_of_eq
  field_simp

theorem extreme_tilt {t : ℝ} (ht : 0 < t) :
    posterior 1 (1/2) = 0 ∧ t * (1-1/2) * kl 0 (1/2) ≤ t * (1/2)^2 / (1-1/2) := by
  have hu := posterior_residual (s:=1) (z:=1/2) zero_le_one le_rfl
    (by norm_num) le_rfl ht
  have he : posterior 1 (1/2) = 0 := by norm_num [posterior]
  rw [he] at hu
  exact ⟨he,hu⟩

def constantZero : Channel := blind 1 zero_le_one le_rfl

theorem blind_tie {v : ℝ} (hv : j ≤ v) (t : ℝ) :
    gain (preference v) t constantZero = 0 := by
  rw [gain, benchmark, high_preference hv, constantZero, blind_cost,
    show (1:ℝ)/4 + 1/2 = 3/4 by norm_num]
  ring

theorem unique_tie {t v : ℝ} (ht : 0 < t) (hv : cut t ≤ v) (c : Channel) :
    gain (preference v) t c = 0 ↔ c = constantZero := by
  constructor
  · intro hg
    have hp : zOf c = 0 := by
      have hnn : 0 ≤ zOf c := sub_nonneg.mpr (p_bounds c).2
      rcases hnn.eq_or_lt with he | hz
      · exact he.symm
      · exact ((strictly_losing ht hv c hz).ne hg).elim
    rw [zOf,p] at hp
    have ha : c.a = 1 := by linarith [c.hb', c.ha']
    have hb : c.b = 1 := by linarith [c.hb', c.ha']
    cases c with
    | mk a b _ _ _ _ =>
      change a = 1 at ha
      change b = 1 at hb
      subst a
      subst b
      rfl
  · intro hc
    rw [hc]
    exact blind_tie ((cut_bounds ht).1.le.trans hv) t

theorem open_boundary {t : ℝ} (ht : 0 < t) :
    0 < start - cut t ∧ ¬wins t 0 ∧ ¬wins t (start - cut t) ∧
    ∀ ε : ℝ, 0 < ε → wins t (start - cut t + ε) := by
  have hx := sub_pos.mpr (cut_bounds ht).2
  refine ⟨hx, ?_, ?_, ?_⟩
  · rw [cutoff ht]
    exact not_lt.mpr hx.le
  · rw [cutoff ht]
    exact lt_irrefl _
  · intro ε he
    rw [cutoff ht]
    linarith

theorem unit_threshold : start - cut 1 = log (256/75) := by
  have hc : cosh h = 5/4 := by
    rw [cosh_eq, exp_neg, h, exp_log (by norm_num)]
    norm_num
  have hj : log ((2:ℝ)^4) = 4 * h := by
    rw [log_pow,h]
    norm_num
  have hk : log ((5/4:ℝ)^2) = 2 * log (5/4) := by
    rw [log_pow]
    norm_num
  rw [start,cut,k_eq (by norm_num),div_one,hc,one_mul,← hj,← hk,j,
    ← log_mul (by norm_num) (by norm_num),← log_div (by norm_num) (by norm_num)]
  norm_num

theorem unit_cutoff (L : ℝ) : wins 1 L ↔ log (256/75) < L := by
  rw [cutoff (by norm_num),unit_threshold]

end
end SensorCutoff
