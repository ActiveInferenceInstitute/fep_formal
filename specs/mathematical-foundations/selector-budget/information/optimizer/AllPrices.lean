import Scalar

/-! Unique optimum in the open regime and on each closed outer branch. -/

namespace PricedOptimizer
noncomputable section
open InformationPrice SensorCutoff Real

def Optimal (t v : ℝ) (d : Channel) : Prop :=
  ∀ c : Channel, cost (preference v) t d ≤ cost (preference v) t c ∧
    (cost (preference v) t c = cost (preference v) t d ↔ c = d)

variable {t v u : ℝ}

theorem optimal_unique {c d : Channel} (hc : Optimal t v c) (hd : Optimal t v d) :
    c = d := (hd c).2.mp ((hc d).1.antisymm (hd c).1)

theorem active_gain {d : Channel} (hd : Optimal t v d) (hne : d.b < d.a) :
    0 < gain (preference v) t d := by
  obtain ⟨a,b⟩ := preference_bounds v
  obtain ⟨r,i,j',he⟩ := (blind_benchmark a b t).2
  rw [gain, ← he]
  apply sub_pos.mpr
  refine (hd (blind r i j')).1.lt_of_ne (fun heq => ?_)
  have he' := (hd (blind r i j')).2.mp heq.symm
  rw [← he'] at hne
  exact lt_irrefl r hne

/-- The computed fields are P(A=0|S=0) and P(A=0|S=1). -/
theorem interior_optimal (ht : 0 < t) (ha : -width t < u) (hb : u < width t)
    (he : balance t v u = 0) :
    ∃ d : Channel, z d = mass t v u ∧
      d.a = 1-2*mass t v u*err t u ∧ d.b = 2*(1-mass t v u)*err t (-u) ∧
      0 < gain (preference v) t d ∧ Optimal t v d := by
  have ti := tilt_of_bracket ht ha.le hb.le
  let X := err t u
  let R := err t (-u)
  let s := mass t v u
  have hX : X < 1/2 := (err_strict ht hb).trans_eq (err_hi ht)
  have hR : R < 1/2 := (err_strict ht (neg_lt.mp ha)).trans_eq (err_hi ht)
  have hX' : 0 < X := ti.hX
  have hR' : 0 < R := ti.hR
  have h1 : 0 < 1-2*R := by linarith
  have h2 : 0 < 1-2*X := by linarith
  change (1-s)*(1-2*R)-s*(1-2*X) = 0 at he
  have hs : 0 < s := by
    by_contra! hh
    linarith only [he, mul_nonpos_of_nonpos_of_nonneg hh h2.le,
      mul_pos (show 0 < 1-s by linarith) h1]
  have hs' : 0 < 1-s := by
    by_contra! hh
    linarith only [he,mul_nonpos_of_nonpos_of_nonneg hh h1.le,mul_pos hs h2]
  have hlt : 2*(1-s)*R < 1-2*s*X := by
    linarith only [mul_pos hs h2,mul_pos hs' h1]
  have hi : 0 ≤ 2*(1-s)*R := by positivity
  have hj : 1-2*s*X ≤ 1 := sub_le_self _ (by positivity)
  let d : Channel := ⟨1-2*s*X,2*(1-s)*R,hi.trans hlt.le,hj,hi,hlt.le.trans hj⟩
  have hp : p d = 1-s := by
    change (1-2*s*X+2*(1-s)*R)/2 = 1-s
    linarith only [he]
  have hf : Fits R X d := by
    rw [Fits, hp]
    change (1-s)*R = 2*(1-s)*R/2 ∧ (1-(1-s))*X = (1-(1-2*s*X))/2
    constructor <;> ring
  have ho : Optimal t v d := by
    have hq : forecast d = preference (v+2*t*u) := by
      rw [forecast_identity, hp]
      unfold s mass
      ring
    have h0 : slope (preference v) t u d = 0 := by
      rw [slope,hq,logit,logit,log_odds,log_odds]
      ring
    intro c
    apply unique_optimum ti (preference_bounds v).1 (preference_bounds v).2 c d hf
    rw [h0,zero_mul]
  exact ⟨d,by rw [z,hp,sub_sub_cancel],rfl,rfl,active_gain ho hlt,ho⟩

/-- Uniqueness of the scalar root follows from unique channel recovery. -/
theorem unique_root (ht : 0 < t) (hv : -cut t < v) (hv' : v < cut t) :
    ∃! u : ℝ, -width t < u ∧ u < width t ∧ balance t v u = 0 := by
  obtain ⟨x,a,b,c⟩ := interior_root ht hv hv'
  refine ⟨x,⟨a,b,c⟩,?_⟩
  rintro y ⟨d,e,f⟩
  obtain ⟨r,hr,_,_,_,ho⟩ := interior_optimal ht a b c
  obtain ⟨s,hs,_,_,_,hs'⟩ := interior_optimal ht d e f
  rw [optimal_unique hs' ho,hr] at hs
  unfold mass at hs
  have eq : preference (v+2*t*x) = preference (v+2*t*y) := by linarith only [hs]
  have he := log_odds (v+2*t*x)
  rw [eq,log_odds] at he
  exact mul_left_cancel₀ ht.ne' (by linarith only [he])

theorem high_optimal (ht : 0 < t) (hv : cut t ≤ v) :
    Optimal t v (blind 1 zero_le_one le_rfl) := by
  let d := blind 1 zero_le_one le_rfl
  have ti := tilt_of_bracket ht (u := -width t) le_rfl (neg_le_self (width_bounds ht).1.le)
  have hf : Fits (err t (- -width t)) (err t (-width t)) d := by
    rw [neg_neg,err_hi ht]
    norm_num [Fits,d,p,e0,e1,blind]
  have hj : logit (forecast d) = j := by
    rw [logit,forecast_identity]
    norm_num [p,d,blind]
    rw [← log_div (by norm_num) (by norm_num),j]
    norm_num
  have hs : 0 ≤ slope (preference v) t (-width t) d := by
    rw [cut,k_eq ht,← width] at hv
    rw [slope,hj,logit,log_odds]
    linarith only [hv]
  intro c
  apply unique_optimum ti (preference_bounds v).1 (preference_bounds v).2 c d hf
  apply mul_nonneg hs
  have hp := (p_bounds c).2
  norm_num [z,d,blind,p] at hp ⊢
  linarith

theorem low_optimal (ht : 0 < t) (hv : v ≤ -cut t) :
    Optimal t v (blind 0 le_rfl zero_le_one) := by
  let d := blind 0 le_rfl zero_le_one
  have ti := tilt_of_bracket ht (u := width t) (neg_le_self (width_bounds ht).1.le) le_rfl
  have hf : Fits (err t (-width t)) (err t (width t)) d := by
    rw [err_hi ht]
    norm_num [Fits,d,p,e0,e1,blind]
  have hj : logit (forecast d) = -j := by
    have hs : logit (forecast d) = log (1/4) - log (3/4) := by
      rw [logit,forecast_identity]
      norm_num [p,d,blind]
    rw [hs,← neg_sub,← log_div (by norm_num) (by norm_num),j]
    norm_num
  have hs : slope (preference v) t (width t) d ≤ 0 := by
    rw [cut,k_eq ht,← width] at hv
    rw [slope,hj,logit,log_odds]
    linarith only [hv]
  intro c
  apply unique_optimum ti (preference_bounds v).1 (preference_bounds v).2 c d hf
  apply mul_nonneg_of_nonpos_of_nonpos hs
  have hp := (p_bounds c).1
  norm_num [z,d,blind,p] at hp ⊢
  linarith

theorem blind_zero {r : ℝ} {a : 0 ≤ r} {b : r ≤ 1}
    (ho : Optimal t v (blind r a b)) :
    gain (preference v) t (blind r a b) = 0 := by
  obtain ⟨h1,h2⟩ := preference_bounds v
  obtain ⟨hb,s,i,j',hs⟩ := blind_benchmark h1 h2 t
  have hle := (ho (blind s i j')).1
  rw [hs] at hle
  exact sub_eq_zero.mpr ((hb r a b).antisymm hle)

/-- The three branches exhaust all finite logits and every positive price. -/
theorem all_prices (ht : 0 < t) (v : ℝ) :
    ∃! d : Channel, Optimal t v d ∧
      (0 < gain (preference v) t d ↔ |v| < cut t) ∧
      (cut t ≤ |v| → gain (preference v) t d = 0) := by
  suffices ∃ d : Channel, Optimal t v d ∧
      (0 < gain (preference v) t d ↔ |v| < cut t) ∧
      (cut t ≤ |v| → gain (preference v) t d = 0) by
    obtain ⟨d,hd⟩ := this
    exact ⟨d,hd,fun _ hc => optimal_unique hc.1 hd.1⟩
  by_cases hlo : v ≤ -cut t
  · have ho := low_optimal ht hlo
    have he : cut t ≤ |v| := le_trans (by linarith only [hlo] : cut t ≤ -v) (neg_le_abs v)
    exact ⟨_,ho,by simp [blind_zero ho,not_lt.mpr he],fun _ => blind_zero ho⟩
  by_cases hhi : cut t ≤ v
  · have ho := high_optimal ht hhi
    have he := hhi.trans (le_abs_self v)
    exact ⟨_,ho,by simp [blind_zero ho,not_lt.mpr he],fun _ => blind_zero ho⟩
  have hv := lt_of_not_ge hlo
  have hv' := lt_of_not_ge hhi
  obtain ⟨_,a,b,c⟩ := interior_root ht hv hv'
  obtain ⟨d,_,_,_,hg,ho⟩ := interior_optimal ht a b c
  have he := abs_lt.mpr ⟨hv,hv'⟩
  exact ⟨d,ho,iff_of_true hg he,fun hh => (he.not_ge hh).elim⟩

end
end PricedOptimizer
