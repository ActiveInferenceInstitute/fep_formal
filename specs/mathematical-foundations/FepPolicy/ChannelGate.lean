import FepPolicy.LogPower

/-! The numerical kernel of the Bernoulli experiment. The same definitions
feed the constructive real certificate and the analytic KL interpretation. -/

namespace FEP.BinaryComparison

def top (j m b : Nat) := (j*b)^j * ((m-j)*b)^(m-j)
def bot (j m a b : Nat) := (m*a)^j * (m*(b-a))^(m-j)

end FEP.BinaryComparison

namespace FEP.SensorCut
open FEP.BinaryComparison

def check (j k m q u v s n : Nat) : Bool :=
  decide ((top j m m * bot k m q m)^s * v^(m*n) ≤
          (top k m m * bot j m q m)^s * u^(m*n))

def probe (l h q k u v r n : Nat) : Bool × Bool :=
  (check k (max l (min q h)) (2*k) q u v (n-r) n,
   check l k (2*k) q u v r n && check h k (2*k) q u v r n)

end FEP.SensorCut

namespace FEP.ChannelGate
open FEP.RealGate FEP.LogPower FEP.BinaryComparison

structure Model where
  l : Nat
  h : Nat
  q : Nat
  k : Nat
  u : Nat
  v : Nat
  order : l ≤ h
  upper : h ≤ 2*k
  target : 0 < q
  interior : q < 2*k
  pos : 0 < v
  budget : v ≤ u

private theorem selfPos (i : Nat) {m : Nat} (hm : 0 < m) : 0 < (i*m)^i := by
  cases i with
  | zero => exact Nat.zero_lt_succ _
  | succ i => exact Nat.pow_pos (Nat.mul_pos (Nat.zero_lt_succ _) hm)

private theorem positive (d : Model) (i j : Nat) :
    0 < top i (2*d.k) (2*d.k) * bot j (2*d.k) d.q (2*d.k) := by
  have hm := Nat.lt_trans d.target d.interior
  have b := Nat.sub_pos_of_lt d.interior
  exact Nat.mul_pos (Nat.mul_pos (selfPos _ hm) (selfPos _ hm))
    (Nat.mul_pos (Nat.pow_pos (Nat.mul_pos hm d.target)) (Nat.pow_pos (Nat.mul_pos hm b)))

def cost (d : Model) (i j : Nat) : Cost :=
  let m := 2*d.k
  ⟨top i m m * bot j m d.q m, top j m m * bot i m d.q m,
   d.u^m,d.v^m, positive d i j, positive d j i, Nat.pow_pos d.pos,
   Nat.pow_le_pow_left d.budget _⟩

def window (d : Model) : Window :=
  ⟨rise (cost d d.k (max d.l (min d.q d.h))),
    join (rise (cost d d.l d.k)) (rise (cost d d.h d.k))⟩

theorem code (d : Model) (i j : Nat) (x : Tick) :
    test (cost d i j) x = SensorCut.check i j (2*d.k) d.q d.u d.v x.r x.n := by
  unfold test cost SensorCut.check
  dsimp only
  simp only [Nat.pow_mul]

def run (d : Model) (x : Tick) :=
  SensorCut.probe d.l d.h d.q d.k d.u d.v x.r x.n

theorem executable (d : Model) (x : Tick) :
    run d x = (low (window d) x, high (window d) x) := by
  change (_,_) = (test _ (flip x),test _ (flip (flip x)) && test _ (flip (flip x)))
  rw [unflip,code,code,code]
  rfl

theorem refinement (d : Model) (x : Tick) :
    ((run d x).1 = true ∧ (run d x).2 = true) ↔ Safe (window d) (point x) := by
  rw [executable]
  exact (accepted (w := window d) (x := x)).symm.trans (RealGate.refine (window d) x)

theorem blocks (d : Model) (x : Tick) :
    ((run d x).1 = false ∧ (run d x).2 = false) ↔ Blocks (window d) x := by
  rw [executable]
  exact Iff.rfl

theorem continuum (d : Model) :
    (∃ p, Safe (window d) p) ↔
      ∀ x, ¬ ((run d x).1 = false ∧ (run d x).2 = false) :=
  (real_iff _).trans ⟨fun h x t => h x ((blocks d x).mp t),
    fun h x t => h x ((blocks d x).mpr t)⟩

end FEP.ChannelGate
