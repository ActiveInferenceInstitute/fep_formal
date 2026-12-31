import FepPolicy.SensorBand

/-!
A two-sided rational certificate. If both inequalities hold, the supplied
weight works. If both fail, no real weight works. One failure is inconclusive.
-/
namespace FEP.SensorCut
open FEP.BinaryComparison FEP.BinaryMixture FEP.SensorBand

/-- The nonnegative tolerance is essential when the signed contrasts are negative. -/
theorem obstruction {x y z w τ : ℝ} (hw : w ∈ Set.Icc (0:ℝ) 1) (ht : 0 ≤ τ)
    (left : τ < (1-w)*x) (right : τ < w*y)
    (ok : (1-z)*x ≤ τ ∧ z*y ≤ τ) : False := by
  rcases le_total z w with h | h
  · have hx : 0 < x := pos_of_mul_pos_right (ht.trans_lt left) (sub_nonneg.mpr hw.2)
    exact left.not_ge ((mul_le_mul_of_nonneg_right (sub_le_sub_left h 1) hx.le).trans ok.1)
  · have hy : 0 < y := pos_of_mul_pos_right (ht.trans_lt right) hw.1
    exact right.not_ge ((mul_le_mul_of_nonneg_right h hy.le).trans ok.2)

private theorem power_pos (i : ℕ) {m : ℕ} (hm : 0 < m) : 0 < (i*m)^i := by
  cases i with
  | zero => simp
  | succ i => exact pow_pos (Nat.mul_pos (Nat.succ_pos i) hm) _

/-- Integer powers decide a rationally weighted KL difference exactly. -/
theorem check_iff (j k m q u v s n : ℕ) (hj : j ≤ m) (hk : k ≤ m)
    (hq : 0 < q) (hqm : q < m) (hu : 0 < u) (hv : 0 < v) (hn : 0 < n) :
    check j k m q u v s n = true ↔
    (s:ℝ)/n * (risk ((j:ℝ)/m) ((q:ℝ)/m) - risk ((k:ℝ)/m) ((q:ℝ)/m)) ≤
      Real.log ((u:ℝ)/v) := by
  have hm : 0 < m := hq.trans hqm
  have hmq : 0 < m-q := by omega
  have ht (i : ℕ) : 0 < top i m m := Nat.mul_pos (power_pos _ hm) (power_pos _ hm)
  have hb (i : ℕ) : 0 < bot i m q m := by unfold bot; positivity
  have hjt := ht j
  have hkt := ht k
  have hjb := hb j
  have hkb := hb k
  have hm' : (0:ℝ) < m := by positivity
  have hn' : (0:ℝ) < n := by positivity
  rw [check, decide_eq_true_eq, ← Nat.cast_le (α := ℝ),
      ← Real.log_le_log_iff (by positivity) (by positivity)]
  simp only [Nat.cast_mul,Nat.cast_pow]
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),Nat.cast_mul]
  conv_rhs =>
    rw [div_mul_eq_mul_div, div_le_iff₀ hn', ← mul_le_mul_iff_right₀ hm',
      mul_left_comm, mul_sub, scaled _ _ _ _ hj hm hq hqm, scaled _ _ _ _ hk hm hq hqm]
  constructor <;> intro h <;> linarith

def Works (d : Band) (τ w : ℝ) :=
  ∀ p ∈ Set.Icc d.l d.h,
    (1-w)*risk (1/2) d.q + w*risk p d.q ≤ min (risk (1/2) d.q) (risk p d.q) + τ

/-- A finite positive or negative certificate about *all* real sensors.
The negative conclusion also quantifies over *all* real lottery weights. -/
theorem probe_spec (d : Band) (l h q k u v r n : ℕ)
    (lh : l ≤ h) (hh : h ≤ 2*k) (hq : 0 < q) (hq' : q < 2*k)
    (hv : 0 < v) (hu : v ≤ u) (hn : 0 < n) (hr : r ≤ n)
    (el : d.l = (l:ℝ)/((2*k : ℕ):ℝ)) (eh : d.h = (h:ℝ)/((2*k : ℕ):ℝ))
    (eq : d.q = (q:ℝ)/((2*k : ℕ):ℝ)) :
    let s := probe l h q k u v r n
    let τ := Real.log ((u:ℝ)/v)
    ((s.1 = true ∧ s.2 = true) ↔ Works d τ ((r:ℝ)/n)) ∧
    (s.1 = false → s.2 = false → ¬∃ w ∈ Set.Icc (0:ℝ) 1, Works d τ w) := by
  have hk : 0 < k := by omega
  have H : 0 < u := by omega
  have hn' : (0:ℝ) < n := by positivity
  have hr' : (r:ℝ) ≤ n := by exact_mod_cast hr
  have hw : (r:ℝ)/n ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hn').mpr hr'⟩
  have ht : 0 ≤ Real.log ((u:ℝ)/v) :=
    Real.log_nonneg ((one_le_div (by positivity : (0:ℝ) < v)).mpr (by exact_mod_cast hu))
  have half : (k:ℝ)/((2*k : ℕ):ℝ) = 1/2 := by push_cast; field_simp
  have sub : ((n-r : ℕ):ℝ)/n = 1 - (r:ℝ)/n := by
    rw [Nat.cast_sub hr,sub_div,div_self hn'.ne']
  have em : peak d = ((max l (min q h) : ℕ):ℝ)/((2*k : ℕ):ℝ) := by
    have pos : (0:ℝ) < ((2*k : ℕ):ℝ) := by positivity
    rw [peak,el,eh,eq,Nat.cast_max,Nat.cast_min,min_div_div_right pos.le,max_div_div_right pos.le]
  dsimp only [probe,Works]
  simp only [← Bool.not_eq_true, Bool.and_eq_true]
  rw [check_iff _ _ _ _ _ _ _ _ (by omega) (by omega) hq hq' H hv hn,
    check_iff l k _ _ _ _ _ _ (by omega) (by omega) hq hq' H hv hn,
    check_iff h k _ _ _ _ _ _ (by omega) (by omega) hq hq' H hv hn,
    sub, ← em, ← el, ← eh, ← eq,half]
  refine ⟨(three_tests d hw).symm, ?_⟩
  rintro left right ⟨z,hz,ok⟩
  obtain ⟨f,g,i⟩ := (three_tests d hz).mp ok
  exact right ⟨le_of_not_gt (fun h => obstruction hw ht (lt_of_not_ge left) h ⟨f,g⟩),
    le_of_not_gt (fun h => obstruction hw ht (lt_of_not_ge left) h ⟨f,i⟩)⟩

/-- Bounded search emits a witness for separate checking. Differing bits
on exit mean insufficient precision, never a proof of infeasibility. -/
def refineCut (l h q k u v : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ × Bool × Bool
  | 0, r, n => (r,n,probe l h q k u v r n)
  | fuel+1, r, n =>
    let (x,y) := probe l h q k u v r n
    if x == y then (r,n,x,y)
    else refineCut l h q k u v fuel (if x then 2*r-1 else 2*r+1) (2*n)

/-- The returned rational is interior and its reported bits are the exact
probe at that rational. No termination at a decisive pair is presumed. -/
theorem refineCut_spec (l h q k u v fuel r n : ℕ) (hr : 0 < r) (hrn : r < n) :
    let z := refineCut l h q k u v fuel r n
    0 < z.1 ∧ z.1 < z.2.1 ∧ z.2.2 = probe l h q k u v z.1 z.2.1 := by
  induction fuel generalizing r n with
  | zero => exact ⟨hr,hrn,rfl⟩
  | succ f ih =>
    rw [refineCut]
    dsimp only
    split
    · exact ⟨hr,hrn,rfl⟩
    · apply ih <;> split <;> omega

end FEP.SensorCut
