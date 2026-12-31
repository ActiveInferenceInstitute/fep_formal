import FepPolicy.LogRisk

/-!
Binary KL regret in rational enclosures. The sensor and the lottery are
both located cuts. An enclosure can force strict failure only if it does
so throughout. For the lower test this means failure even at both
endpoints. For the upper test it means failure even at the nearest
point to the target. Singletons make this semantics exact on the dense
grid. The universal guarantee needs neither an optimizer nor a choice
of rational approximations to each real.
-/
namespace FEP.CutKL
open FEP.RealGate FEP.ChannelGate FEP.BinaryGibbs FEP.LogRisk

def peak (d : Model) := max d.l (min d.q d.h)

def Below (d : Model) (p : Point) (n i : Nat) :=
  ∀ x, ¬ Bound (2*d.k*n) (d.q*n) d.u d.v (d.k*n) i (flip x) → p.below x

def Above (d : Model) (p : Point) (n i : Nat) :=
  ∀ x, ¬ Bound (2*d.k*n) (d.q*n) d.u d.v i (d.k*n) x → p.above x

private theorem mid (d : Model) : d.k ≤ 2*d.k := by
  rw [Nat.two_mul]; exact Nat.le_add_right _ _

private theorem inBand (d : Model) : d.l ≤ peak d ∧ peak d ≤ d.h :=
  ⟨Nat.le_max_left _ _, Nat.max_le.mpr ⟨d.order,Nat.min_le_right _ _⟩⟩

theorem three (d : Model) (p : Point) :
    Safe (window d) p ↔
    Below d p 1 (peak d) ∧ Above d p 1 d.l ∧ Above d p 1 d.h := by
  have hm := Nat.lt_trans d.target d.interior
  have a := executable_bound (mid d) (Nat.le_trans (inBand d).2 d.upper) hm d.q d.u d.v
  have b := executable_bound (Nat.le_trans d.order d.upper) (mid d) hm d.q d.u d.v
  have c := executable_bound d.upper (mid d) hm d.q d.u d.v
  have lo (x : Tick) : low (window d) x = true ↔
      Bound (2*d.k) d.q d.u d.v d.k (peak d) (flip x) := by
    rw [← a,← code]; exact Iff.rfl
  have hi (x : Tick) : high (window d) x = true ↔
      Bound (2*d.k) d.q d.u d.v d.l d.k x ∧ Bound (2*d.k) d.q d.u d.v d.h d.k x := by
    rw [← b,← c,← code,← code]
    change (FEP.LogPower.test (cost d d.l d.k) (flip (flip x)) &&
      FEP.LogPower.test (cost d d.h d.k) (flip (flip x))) = true ↔ _
    rw [unflip,Bool.and_eq_true]
  unfold Below Above
  rw [Nat.mul_one,Nat.mul_one,Nat.mul_one]
  constructor
  · rintro ⟨l,h⟩
    exact ⟨fun x f => l x (Bool.not_eq_true _ |>.mp (fun e => f ((lo x).mp e))),
      fun x f => h x (Bool.not_eq_true _ |>.mp (fun e => f ((hi x).mp e).1)),
      fun x f => h x (Bool.not_eq_true _ |>.mp (fun e => f ((hi x).mp e).2))⟩
  · rintro ⟨l,h,j⟩
    refine ⟨fun x f => l x fun e => Bool.false_ne_true (f.symm.trans ((lo x).mpr e)),?_⟩
    intro x f
    by_cases r : FEP.SensorCut.check d.l d.k (2*d.k) d.q d.u d.v x.r x.n = true
    · exact j x fun e => Bool.false_ne_true (f.symm.trans ((hi x).mpr ⟨(b x).mp r,e⟩))
    exact h x fun e => r ((b x).mpr e)

private theorem scalePeak (d : Model) (n : Nat) :
    max (d.l*n) (min (d.q*n) (d.h*n)) = peak d*n := by
  unfold peak
  rw [Nat.mul_min_mul_right,Nat.mul_max_mul_right]

/-- All rational sensors, without a fixed denominator bound. -/
theorem samples (d : Model) (p : Point) :
    Safe (window d) p ↔ ∀ n i, 0 < n → d.l*n ≤ i → i ≤ d.h*n →
      Below d p n i ∧ Above d p n i := by
  rw [three]
  constructor
  · rintro ⟨l,h,j⟩ n i pos a b
    have lo := Nat.mul_pos d.target pos
    have hi := Nat.mul_lt_mul_of_pos_right d.interior pos
    obtain ⟨f,g⟩ := BinaryGibbs.range a b (Nat.mul_le_mul_right _ d.upper) (Nat.le_of_lt hi)
    rw [scalePeak] at f
    have r : R (2*d.k*n) (d.q*n) (d.k*n) (d.k*n) := Nat.le_refl _
    unfold Below at l
    unfold Above at h j
    rw [Nat.mul_one,Nat.mul_one,Nat.mul_one] at l h j
    constructor
    · intro x bad
      exact l x fun ok => bad (LogRisk.order lo hi r f
        ((rescale pos (mid d) (Nat.le_trans (inBand d).2 d.upper) _).mpr ok))
    · intro x bad
      rcases g with g | g
      · exact h x fun ok => bad (LogRisk.order lo hi g r
          ((rescale pos (Nat.le_trans d.order d.upper) (mid d) _).mpr ok))
      exact j x fun ok => bad (LogRisk.order lo hi g r ((rescale pos d.upper (mid d) _).mpr ok))
  · intro k
    have h := k 1
    rw [Nat.mul_one,Nat.mul_one] at h
    exact ⟨(h _ (Nat.zero_lt_succ _) (inBand d).1 (inBand d).2).1,
      (h _ (Nat.zero_lt_succ _) (Nat.le_refl _) d.order).2,
      (h _ (Nat.zero_lt_succ _) d.order (Nat.le_refl _)).2⟩

def Contains (s : Point) (a b : Tick) := ¬ s.above a ∧ ¬ s.below b

/-- Test strict violations on all closed rational enclosures of s in
the band. Endpoints use the relative topology, including zero and one. -/
def At (d : Model) (p s : Point) :=
  ∀ (n a b : Nat) (hn : 0 < n) (_ : d.l*n ≤ a) (ab : a ≤ b) (bh : b ≤ d.h*n),
    let hm := Nat.mul_pos (Nat.lt_trans d.target d.interior) hn
    let ub := Nat.le_trans bh (Nat.mul_le_mul_right n d.upper)
    Contains s ⟨a,_,hm,Nat.le_trans ab ub⟩ ⟨b,_,hm,ub⟩ →
    (∀ x, ¬ Bound (2*d.k*n) (d.q*n) d.u d.v (d.k*n) a (flip x) →
      ¬ Bound (2*d.k*n) (d.q*n) d.u d.v (d.k*n) b (flip x) → p.below x) ∧
    Above d p n (max a (min (d.q*n) b))

theorem adequacy (d : Model) (p : Point) : Safe (window d) p ↔ ∀ s, At d p s := by
  rw [samples]
  constructor
  · intro k _ n a b hn l ab h _ _ _
    exact ⟨fun x f _ => (k n a hn l (Nat.le_trans ab h)).1 x f,
      (k n _ hn (Nat.le_trans l (Nat.le_max_left _ _))
        (Nat.max_le.mpr ⟨Nat.le_trans ab h,Nat.le_trans (Nat.min_le_right _ _) h⟩)).2⟩
  · intro k n i hn l h
    let t : Tick := ⟨i,_,Nat.mul_pos (Nat.lt_trans d.target d.interior) hn,
      Nat.le_trans h (Nat.mul_le_mul_right n d.upper)⟩
    have v := k (point t) n i i hn l (Nat.le_refl _) h
      ⟨noLt (refl t),noLt (refl t)⟩
    rw [Nat.max_eq_left (Nat.min_le_right _ _)] at v
    exact ⟨fun x f => v.1 x f f,v.2⟩

theorem refinement (d : Model) (x : Tick) :
    ((run d x).1 = true ∧ (run d x).2 = true) ↔ ∀ s, At d (point x) s :=
  (ChannelGate.refinement d x).trans (adequacy d (point x))

/-- The fair reference admits the anonymous weight at zero budget. -/
def fair : Model := ⟨0,4,2,2,1,1,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem fair_safe : ∀ s, At fair (point zero) s :=
  (refinement fair zero).mp (by decide)

/-- Moving the reference to one quarter makes zero budget impossible. -/
def biased : Model := ⟨0,4,1,2,1,1,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem biased_blocked : ¬ ∃ p, ∀ s, At biased p s := by
  rintro ⟨p,h⟩
  have f : Blocks (window biased) ⟨1,2,by decide,by decide⟩ :=
    (blocks _ _).mp (by decide)
  exact excludes f p ((adequacy biased p).mpr h)

end FEP.CutKL
