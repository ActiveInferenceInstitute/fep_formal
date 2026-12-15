import InformationPrice

/-!
A sufficient certificate for unique global optimality at any finite preference.
In the paper's notation R = r₀, X = 1-r₁, q = σ(v), t = λ.
This file uses the original cost on channels, including zero-weight actions.
-/

namespace PricedOptimizer
noncomputable section
open InformationPrice Real

def z (c : Channel) : ℝ := 1 - p c
def logit (y : ℝ) : ℝ := log y - log (1-y)
def loss (R X : ℝ) (c : Channel) : ℝ :=
  p c * kl (x0 c) R + (1-p c) * kl (x1 c) X

/-- Weighted row constraints do not prescribe conditionals for an absent action. -/
def Fits (R X : ℝ) (d : Channel) : Prop :=
  p d * R = e0 d ∧ (1 - p d) * X = e1 d

structure Tilt (t u R X : ℝ) : Prop where
  hp : 0 < t
  hR : 0 < R
  hR' : R < 1
  hX : 0 < X
  hX' : X < 1
  lr : t * (log (1-X) - log R) = t*u + h
  lx : t * (log X - log (1-R)) = t*u - h

variable {t u R X q : ℝ}

/-- KL with respect to a positive binary target, valid at either endpoint. -/
theorem entropy_kl {y : ℝ} (hy : 0 < y) (hy' : y < 1) (x : ℝ) :
    -binaryH x - kl x y = x * log y + (1-x) * log (1-y) := by
  rw [binaryH, kl, term_split hy, term_split (sub_pos.mpr hy')]
  ring

theorem collect (ht : Tilt t u R X) (c : Channel) :
    info c - loss R X c = h + e0 c * log R + (p c - e0 c) * log (1-R) +
      e1 c * log X + (1-p c-e1 c) * log (1-X) := by
  obtain ⟨⟨_,a⟩,⟨_,b⟩⟩ := rows c
  rw [info_identity, condH, loss, ← a, ← b]
  linarith only [congrArg (fun y : ℝ => p c * y) (entropy_kl ht.hR ht.hR' (x0 c)),
    congrArg (fun y : ℝ => (1-p c)*y) (entropy_kl ht.hX ht.hX' (x1 c))]

theorem split_score (ht : Tilt t u R X) (c : Channel) :
    ambiguity c + t * info c =
      h/2 + t*(h + (log R + log (1-R))/2 + z c * u) + t * loss R X c := by
  have eq := congrArg (fun y : ℝ => t*y) (collect ht c)
  have a := congrArg (fun y : ℝ => (1-p c-e1 c)*y) ht.lr
  have b := congrArg (fun y : ℝ => e1 c*y) ht.lx
  rw [ambiguity_identity, error, z]
  unfold p e0 e1 at *
  linarith only [eq,a,b]

theorem loss_control (ht : Tilt t u R X) (c : Channel) :
    0 ≤ loss R X c ∧ (loss R X c = 0 ↔ Fits R X c) := by
  obtain ⟨⟨⟨a,b⟩,d⟩, ⟨⟨e,f⟩,g⟩⟩ := rows c
  obtain ⟨j,k⟩ := p_bounds c
  have A := mul_nonneg j (kl_nonneg a b ht.hR ht.hR')
  have B := mul_nonneg (sub_nonneg.mpr k) (kl_nonneg e f ht.hX ht.hX')
  rw [loss, Fits, ← d, ← g]
  refine ⟨add_nonneg A B, ?_⟩
  rw [add_eq_zero_iff_of_nonneg A B, mul_eq_zero, mul_eq_zero,
    kl_zero_iff a b ht.hR ht.hR', kl_zero_iff e f ht.hX ht.hX']
  simp only [mul_eq_mul_left_iff, or_comm, eq_comm]

def slope (q t u : ℝ) (d : Channel) : ℝ :=
  (logit q - logit (forecast d))/2 + t*u

/-- Exact regret as three binary KL losses and the one-sided boundary term. -/
theorem regret (ht : Tilt t u R X) (hq : 0 < q) (hq' : q < 1)
    (c d : Channel) (hd : Fits R X d) :
    cost q t c - cost q t d =
      kl (forecast c) (forecast d) + t*loss R X c + slope q t u d * (z c - z d) := by
  obtain ⟨a,b⟩ := forecast_bounds d
  have eq := three_point (by linarith : 0 < forecast d) (by linarith) hq hq' (forecast c)
  have hc := split_score ht c
  have hd' := split_score ht d
  rw [(loss_control ht d).2.mpr hd] at hd'
  rw [cost, cost, slope, logit, logit, z, z]
  rw [forecast_identity,forecast_identity] at eq ⊢
  unfold z at hc hd'
  linarith only [eq,hc,hd']

theorem recover {c d : Channel} (hc : Fits R X c) (hd : Fits R X d)
    (he : forecast c = forecast d) : c = d := by
  rw [forecast_identity,forecast_identity] at he
  have hp : p c = p d := by linarith
  have ha : e0 c = e0 d := by rw [← hc.1, ← hd.1, hp]
  have hb : e1 c = e1 d := by rw [← hc.2, ← hd.2, hp]
  unfold e0 at ha
  unfold e1 at hb
  have a : c.a = d.a := by linarith
  have b : c.b = d.b := by linarith
  cases c
  cases d
  congr

/-- The sign hypothesis holds with zero slope for the interior solution.
At z=0 it suffices that the slope is nonnegative, at z=1 nonpositive. -/
theorem unique_optimum (ht : Tilt t u R X) (hq : 0 < q) (hq' : q < 1)
    (c d : Channel) (hd : Fits R X d) (hs : 0 ≤ slope q t u d * (z c - z d)) :
    cost q t d ≤ cost q t c ∧ (cost q t c = cost q t d ↔ c = d) := by
  obtain ⟨a,b⟩ := forecast_bounds d
  obtain ⟨i,j⟩ := forecast_bounds c
  have x : 0 ≤ forecast c := by linarith
  have y : forecast c ≤ 1 := by linarith
  have w : 0 < forecast d := by linarith
  have v : forecast d < 1 := by linarith
  obtain ⟨hl,hf⟩ := loss_control ht c
  have hk := kl_nonneg x y w v
  have hm := mul_nonneg ht.hp.le hl
  have eq := regret ht hq hq' c d hd
  refine ⟨by linarith only [hk,hm,hs,eq], ?_, ?_⟩
  · intro he
    have ha : kl (forecast c) (forecast d) = 0 := by linarith only [he,hk,hm,hs,eq]
    have hb : t * loss R X c = 0 := by linarith only [he,hk,hm,hs,eq]
    exact recover (hf.mp ((mul_eq_zero.mp hb).resolve_left ht.hp.ne')) hd
      ((kl_zero_iff x y w v).mp ha)
  · rintro rfl
    rfl

end
end PricedOptimizer
