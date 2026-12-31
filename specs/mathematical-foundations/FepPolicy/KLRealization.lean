import FepPolicy.SensorCut

/-!
External semantics in Mathlib. No module of the constructive solver imports
this file. The equivalence is for every real weight and every real sensor.
-/
namespace FEP.KLRealization
open FEP.RealGate FEP.ChannelGate FEP.BinaryComparison FEP.BinaryMixture
open FEP.SensorCut FEP.SensorBand

noncomputable def val (x : Tick) : ℝ := (x.r : ℝ) / x.n

theorem bounds (x : Tick) : val x ∈ Set.Icc (0:ℝ) 1 := by
  have h := x.pos
  unfold val
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast x.valid)⟩

theorem strict (x y : Tick) : Lt x y ↔ val x < val y := by
  have a := x.pos
  have b := y.pos
  unfold Lt val
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast Iff.rfl

theorem dense {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) (h : x < y) :
    ∃ t, x < val t ∧ val t < y := by
  obtain ⟨q,a,b⟩ := exists_rat_btwn h
  have d := q.den_pos
  have d' : (0:ℝ) < q.den := by positivity
  have f : (q.num:ℝ) / q.den = (q:ℝ) := (Rat.cast_def q).symm
  have m : 0 ≤ q.num := by
    have p := (le_div_iff₀ d').mp ((hx.trans a.le).trans_eq f.symm)
    rw [zero_mul] at p
    exact_mod_cast p
  have e : (q.num.toNat:ℝ) = q.num := by exact_mod_cast Int.toNat_of_nonneg m
  have j : (q.num.toNat:ℝ)/q.den = q := by rw [e,f]
  have le : q.num.toNat ≤ q.den := by
    have p := (div_le_one d').mp (j.le.trans (b.le.trans hy))
    exact_mod_cast p
  exact ⟨⟨_,_,d,le⟩,a.trans_eq j.symm,j.trans_lt b⟩

noncomputable def ofReal (w : ℝ) (h : w ∈ Set.Icc (0:ℝ) 1) : Point where
  below x := val x < w
  above x := w < val x
  down := by
    intro x y e f
    exact lt_of_le_of_lt (le_of_not_gt fun t => noLt e ((strict y x).mpr t)) f
  up := by
    intro x y e f
    exact lt_of_lt_of_le f (le_of_not_gt fun t => noLt e ((strict y x).mpr t))
  apart := fun a b => (strict _ _).mpr (a.trans b)
  located := by
    intro x y e
    rcases lt_or_ge (val x) w with f | f
    · exact Or.inl f
    · exact Or.inr (f.trans_lt ((strict _ _).mp e))
  roundedL := by
    intro x e
    obtain ⟨y,a,b⟩ := dense (bounds x).1 h.2 e
    exact ⟨y,(strict x y).mpr a,b⟩
  roundedR := by
    intro y e
    obtain ⟨x,a,b⟩ := dense h.1 (bounds y).2 e
    exact ⟨x,(strict x y).mpr b,a⟩

private theorem tests (d : Band) (l h q k u v r n : ℕ)
    (lh : l ≤ h) (hh : h ≤ 2*k) (hq : 0 < q) (hq' : q < 2*k)
    (hv : 0 < v) (hu : v ≤ u) (hn : 0 < n) (hr : r ≤ n)
    (el : d.l = (l:ℝ)/((2*k : ℕ):ℝ)) (eh : d.h = (h:ℝ)/((2*k : ℕ):ℝ))
    (eq : d.q = (q:ℝ)/((2*k : ℕ):ℝ)) :
    let x := probe l h q k u v r n
    let z := (r:ℝ)/n
    let τ := Real.log ((u:ℝ)/v)
    let c := risk (1/2) d.q
    (x.1 = true ↔ (1-z)*(c-risk (peak d) d.q) ≤ τ) ∧
    (x.2 = true ↔ z*(risk d.l d.q-c) ≤ τ ∧ z*(risk d.h d.q-c) ≤ τ) := by
  have hk : 0 < k := by omega
  have H : 0 < u := by omega
  have hn' : (0:ℝ) < n := by positivity
  have half : (k:ℝ)/((2*k : ℕ):ℝ) = 1/2 := by push_cast; field_simp
  have sub : ((n-r : ℕ):ℝ)/n = 1 - (r:ℝ)/n := by
    rw [Nat.cast_sub hr,sub_div,div_self hn'.ne']
  have em : peak d = ((max l (min q h) : ℕ):ℝ)/((2*k : ℕ):ℝ) := by
    have pos : (0:ℝ) < ((2*k : ℕ):ℝ) := by positivity
    rw [peak,el,eh,eq,Nat.cast_max,Nat.cast_min,min_div_div_right pos.le,max_div_div_right pos.le]
  dsimp only [probe]
  simp only [Bool.and_eq_true]
  rw [check_iff _ _ _ _ _ _ _ _ (by omega) (by omega) hq hq' H hv hn,
    check_iff l k _ _ _ _ _ _ (by omega) (by omega) hq hq' H hv hn,
    check_iff h k _ _ _ _ _ _ (by omega) (by omega) hq hq' H hv hn,
    sub, ← em, ← el, ← eh, ← eq,half]
  exact ⟨Iff.rfl,Iff.rfl⟩


private theorem lower {w c τ : ℝ} (hw : w ∈ Set.Icc (0:ℝ) 1) (ht : 0 ≤ τ) :
    (∀ x, ¬ (1-val x)*c ≤ τ → val x < w) ↔ (1-w)*c ≤ τ := by
  constructor
  · intro f
    by_contra! bad
    have p := pos_of_mul_pos_right (ht.trans_lt bad) (sub_nonneg.mpr hw.2)
    have a := (div_lt_iff₀ p).mpr bad
    obtain ⟨x,b,d⟩ := dense hw.1 (sub_le_self 1 (div_nonneg ht p.le)) (show w < 1-τ/c by linarith)
    exact b.not_ge (f x ((div_lt_iff₀ p).mp (by linarith : τ/c < 1-val x)).not_ge).le
  · intro ok x e
    have p := pos_of_mul_pos_right (ht.trans_lt (lt_of_not_ge e)) (sub_nonneg.mpr (bounds x).2)
    exact lt_of_not_ge fun g => e ((mul_le_mul_of_nonneg_right (sub_le_sub_left g _) p.le).trans ok)

private theorem upper {w c τ : ℝ} (hw : w ∈ Set.Icc (0:ℝ) 1) (ht : 0 ≤ τ) :
    (∀ x, ¬ val x*c ≤ τ → w < val x) ↔ w*c ≤ τ := by
  constructor
  · intro f
    by_contra! bad
    have p := pos_of_mul_pos_right (ht.trans_lt bad) hw.1
    obtain ⟨x,b,d⟩ := dense (div_nonneg ht p.le) hw.2 ((div_lt_iff₀ p).mpr bad)
    exact d.not_ge (f x ((div_lt_iff₀ p).mp b).not_ge).le
  · intro ok x e
    have p := pos_of_mul_pos_right (ht.trans_lt (lt_of_not_ge e)) (bounds x).1
    exact lt_of_not_ge fun g => e ((mul_le_mul_of_nonneg_right g p.le).trans ok)

structure Presents (a : Model) (d : Band) : Prop where
  left : d.l = (a.l:ℝ)/((2*a.k : ℕ):ℝ)
  right : d.h = (a.h:ℝ)/((2*a.k : ℕ):ℝ)
  target : d.q = (a.q:ℝ)/((2*a.k : ℕ):ℝ)

theorem adequacy {a : Model} {d : Band} (e : Presents a d)
    {w : ℝ} (hw : w ∈ Set.Icc (0:ℝ) 1) :
    Safe (window a) (ofReal w hw) ↔ Works d (Real.log ((a.u:ℝ)/a.v)) w := by
  have ht : 0 ≤ Real.log ((a.u:ℝ)/a.v) :=
    Real.log_nonneg ((one_le_div (by exact_mod_cast a.pos : (0:ℝ) < a.v)).mpr (by exact_mod_cast a.budget))
  have t (x : Tick) := tests d _ _ _ _ _ _ _ _ a.order a.upper a.target a.interior
    a.pos a.budget x.pos x.valid e.left e.right e.target
  have s (x : Tick) : probe a.l a.h a.q a.k a.u a.v x.r x.n =
      (low (window a) x,high (window a) x) := executable a x
  simp only [s] at t
  unfold Works
  rw [three_tests d hw, ← lower hw ht, ← upper hw ht, ← upper hw ht]
  unfold Safe
  simp only [← Bool.not_eq_true, fun x => (t x).1,fun x => (t x).2,ofReal,val]
  constructor
  · rintro ⟨u,v⟩
    exact ⟨u,fun x h => v x fun p => h p.1,fun x h => v x fun p => h p.2⟩
  · rintro ⟨u,v,z⟩
    refine ⟨u,fun x h => ?_⟩
    rw [not_and_or] at h
    exact h.elim (v x) (z x)

def Same (p q : Point) :=
  (∀ x, p.below x ↔ q.below x) ∧ (∀ x, p.above x ↔ q.above x)

/-- No extraneous cuts. We compare the two sides extensionally, without
claiming definitional equality of records. -/
theorem represent (p : Point) :
    ∃ (w : ℝ) (h : w ∈ Set.Icc (0:ℝ) 1), Same p (ofReal w h) := by
  let S : Set ℝ := {r | r = 0 ∨ ∃ x, p.below x ∧ r = val x}
  have hz : (0:ℝ) ∈ S := Or.inl rfl
  have ne : S.Nonempty := ⟨0,hz⟩
  have ub : ∀ x ∈ S, x ≤ 1 := by
    rintro _ (rfl | ⟨x,_,rfl⟩)
    · exact zero_le_one
    · exact (bounds x).2
  have bd : BddAbove S := ⟨1,ub⟩
  refine ⟨sSup S,⟨le_csSup bd hz,csSup_le ne ub⟩,?_,?_⟩
  · intro x
    change p.below x ↔ val x < sSup S
    constructor
    · intro a
      obtain ⟨y,b,c⟩ := p.roundedL a
      exact ((strict _ _).mp b).trans_le (le_csSup bd (Or.inr ⟨y,c,rfl⟩))
    · intro a
      by_contra e
      apply a.not_ge
      apply csSup_le ne
      rintro _ (rfl | ⟨y,b,rfl⟩)
      · exact (bounds x).1
      · exact le_of_not_gt fun g => e (p.down (Nat.le_of_lt ((strict _ _).mpr g)) b)
  · intro y
    change p.above y ↔ sSup S < val y
    constructor
    · intro a
      obtain ⟨x,b,c⟩ := p.roundedR a
      refine lt_of_le_of_lt (csSup_le ne ?_) ((strict _ _).mp b)
      rintro _ (rfl | ⟨z,d,rfl⟩)
      · exact (bounds x).1
      · exact ((strict _ _).mp (p.apart d c)).le
    · intro a
      obtain ⟨x,b,c⟩ := dense (le_csSup bd hz) (bounds y).2 a
      exact (p.located ((strict _ _).mpr c)).resolve_left fun e =>
        b.not_ge (le_csSup bd (Or.inr ⟨x,e,rfl⟩))

theorem realizes {a : Model} {d : Band} (e : Presents a d) :
    (∃ w ∈ Set.Icc (0:ℝ) 1, Works d (Real.log ((a.u:ℝ)/a.v)) w) ↔
    ∀ x, ¬ Blocks (window a) x := by
  rw [← real_iff]
  constructor
  · rintro ⟨w,h,t⟩
    exact ⟨_,(adequacy e h).mpr t⟩
  · rintro ⟨p,b,c⟩
    obtain ⟨w,h,i,j⟩ := represent p
    exact ⟨w,h,(adequacy e h).mp ⟨fun x t => (i x).mp (b x t),fun x t => (j x).mp (c x t)⟩⟩

end FEP.KLRealization
