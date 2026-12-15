import Coordinates

/-! Controls for the neutral root, both cutoff ties and the open interior. -/
namespace PricedOptimizer
noncomputable section
open InformationPrice SensorCutoff

theorem neutral_root (t : ℝ) : mass t 0 0 = 1/2 ∧ balance t 0 0 = 0 := by
  have hm : mass t 0 0 = 1/2 := by
    rw [mass,mul_zero,add_zero,(preference_half 0).mpr rfl]
    norm_num
  refine ⟨hm,?_⟩
  rw [balance,hm,neg_zero]
  ring

theorem neutral_fields {t : ℝ} (ht : 0 < t) :
    ∃ d : Channel, Optimal t 0 d ∧ d.a = 1-w t ∧ d.b = w t := by
  let d := symmetric t
  obtain ⟨_,_,_,_,he⟩ := priced_sensor 0 ht d
  have ha := he.mpr ⟨rfl,rfl,rfl⟩
  refine ⟨d,?_,rfl,rfl⟩
  intro c
  obtain ⟨_,_,_,hu,heq⟩ := priced_sensor 0 ht c
  rw [gain] at hu ha heq
  refine ⟨by linarith only [hu,ha],?_,?_⟩
  · intro hc
    obtain ⟨_,a,b⟩ := heq.mp (hc.symm ▸ ha)
    change c.a = d.a at a
    change c.b = d.b at b
    cases c
    unfold d at *
    unfold symmetric at *
    congr
  · rintro rfl
    rfl

theorem threshold_zero {t : ℝ} (ht : 0 < t) :
    Optimal t (cut t) (blind 1 zero_le_one le_rfl) ∧
    Optimal t (-cut t) (blind 0 le_rfl zero_le_one) ∧
    gain (preference (cut t)) t (blind 1 zero_le_one le_rfl) = 0 ∧
    gain (preference (-cut t)) t (blind 0 le_rfl zero_le_one) = 0 := by
  have hi := high_optimal ht (v := cut t) le_rfl
  have lo := low_optimal ht (v := -cut t) le_rfl
  exact ⟨hi,lo,blind_zero hi,blind_zero lo⟩

theorem interior_positive {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) (hh : δ < 2*cut t) :
    (∃ d : Channel, Optimal t (cut t-δ) d ∧ 0 < gain (preference (cut t-δ)) t d) ∧
    (∃ d : Channel, Optimal t (δ-cut t) d ∧ 0 < gain (preference (δ-cut t)) t d) := by
  obtain ⟨c,⟨a,b,_⟩,_⟩ := all_prices ht (cut t-δ)
  obtain ⟨d,⟨e,f,_⟩,_⟩ := all_prices ht (δ-cut t)
  exact ⟨⟨c,a,b.mpr (abs_lt.mpr ⟨by linarith,by linarith⟩)⟩,
    ⟨d,e,f.mpr (abs_lt.mpr ⟨by linarith,by linarith⟩)⟩⟩

end
end PricedOptimizer
