import FepSketches.policy_tree
import DecisionSufficiency

/-!
# Adaptive simulation by a decoder with a nominal filter

The policy sees a sequence of fine reports or simulated fine reports.
The simulator only sees garbled data and maintains a nominal fine belief.
Its actual hidden state may have a different conditional law. The error
bound integrates the local costs under the original policy's occupancies.
-/

namespace FEP.AdaptiveRecovery
open PolicyTrees DecisionSufficiency
noncomputable section

variable {X Y Z A : Type*} [Fintype X] [Fintype Y] [Fintype Z]

def mean (p : FiniteLaw X) (f : X → ℝ) : ℝ := ∑ x, p x * f x

theorem mean_range (p : FiniteLaw X) (f : X → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) : mean p f ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact Finset.sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (hf x).1
  · exact (Finset.sum_le_sum fun x _ => mul_le_of_le_one_right
      (p.nonneg x) (hf x).2).trans p.sum_one.le

theorem transport (p : FiniteLaw X) (T : FiniteKernel X X) (f : X → ℝ) :
    mean p (fun x => mean (T.row x) f) = mean (T.predictive p) f := by
  simp only [mean, FiniteKernel.predictive_mass, FiniteKernel.row, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem disintegrate (q : FiniteLaw X) (K : FiniteKernel X Y) (f : Y → X → ℝ) :
    mean q (fun x => mean (K.row x) (fun y => f y x)) =
      ∑ y, K.predictive q y * mean (sensedBelief q K y q) (f y) := by
  simp only [mean, Finset.mul_sum, ← mul_assoc, sensedBelief_reconstruction]
  rw [Finset.sum_comm]
  rfl

def charge (q : FiniteLaw X) (K : FiniteKernel X Y) (G : FiniteKernel Y Z) : ℝ :=
  ∑ x, ∑ z, localLoss q K G x z

theorem single (q : FiniteLaw X) (K : FiniteKernel X Y) (G : FiniteKernel Y Z)
    (f : Y → X → ℝ) (hf : ∀ y x, f y x ∈ Set.Icc (0 : ℝ) 1) :
    |mean q (fun x => mean ((decoded q K G).row x) (fun y => f y x)) -
      mean q (fun x => mean (K.row x) (fun y => f y x))| ≤ charge q K G := by
  change |(∑ x, q x * mean ((decoded q K G).row x) (fun y => f y x)) -
    ∑ x, q x * mean (K.row x) (fun y => f y x)| ≤ _
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  let L := decoded q K G
  have hz : ∑ y, q x * (K x y - L x y) * (1/2) = 0 := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, K.sum_one, L.sum_one]
    ring
  have he : q x * mean (L.row x) (fun y => f y x) - q x * mean (K.row x) (fun y => f y x) =
      ∑ y, q x * (K x y - L x y) * (1/2 - f y x) := by
    rw [← zero_add (_ - _), ← hz]
    simp only [mean, FiniteKernel.row, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ y, |q x * (K x y - L x y)| * (1/2) := by
      apply Finset.sum_le_sum
      intro y _
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact abs_le.mpr ⟨by linarith [(hf y x).2], by linarith [(hf y x).1]⟩
    _ ≤ _ := by rw [← Finset.sum_mul]; unfold L; linarith [row_bound q K G x]

variable (T : A → FiniteKernel X X) (K : A → FiniteKernel X Y)
  (G : A → FiniteKernel Y Z) (loss : List Y → X → ℝ)

/-- The true state and nominal belief are separate arguments. A node may
use its action both to move the state and to select the sensor. -/
def run (simulate : Bool) :
    (n : ℕ) → PolicyTree A Y n → List Y → FiniteLaw X → X → ℝ
  | 0, _, h, _, x => loss h x
  | n+1, t, h, p, x =>
    let q := (T t.1).predictive p
    let L := if simulate then decoded q (K t.1) (G t.1) else K t.1
    mean ((T t.1).row x) fun s =>
      mean (L.row s) fun y =>
        run simulate n (t.2 y) (y :: h) (sensedBelief q (K t.1) y q) s

theorem bounded (hl : ∀ h x, loss h x ∈ Set.Icc (0 : ℝ) 1) (b : Bool)
    (n : ℕ) (t : PolicyTree A Y n) (h : List Y) (p : FiniteLaw X) (x : X) :
    run T K G loss b n t h p x ∈ Set.Icc (0 : ℝ) 1 := by
  induction n generalizing p h x with
  | zero => exact hl h x
  | succ n ih =>
    rw [run]
    exact mean_range _ _ fun s => mean_range _ _ fun y => ih _ _ _ s

def budget : (n : ℕ) → PolicyTree A Y n → FiniteLaw X → ℝ
  | 0, _, _ => 0
  | n+1, t, p =>
    let q := (T t.1).predictive p
    charge q (K t.1) (G t.1) + ∑ y, (K t.1).predictive q y *
      budget n (t.2 y) (sensedBelief q (K t.1) y q)

theorem adaptive_bound (hl : ∀ h x, loss h x ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (t : PolicyTree A Y n) (h : List Y) (p : FiniteLaw X) :
    |mean p (run T K G loss true n t h p) -
      mean p (run T K G loss false n t h p)| ≤ budget T K G n t p := by
  induction n generalizing p h with
  | zero => simp [mean, run, budget]
  | succ n ih =>
    let q := (T t.1).predictive p
    let u := K t.1
    let B := fun y => sensedBelief q u y q
    let f := fun b y => run T K G loss b n (t.2 y) (y :: h) (B y)
    let J := fun (L : FiniteKernel X Y) (b : Bool) =>
      mean q fun s => mean (L.row s) fun y => f b y s
    have step (b : Bool) :
        mean p (run T K G loss b (n+1) t h p) =
          J (if b then decoded q u (G t.1) else u) b := by
      conv_lhs => arg 2; change fun x => run T K G loss b (n+1) t h p x; ext x; rw [run]
      exact transport p (T t.1) _
    rw [step, step]
    change |J (decoded q u (G t.1)) true - J u false| ≤
      charge q u (G t.1) + ∑ y, u.predictive q y * budget T K G n (t.2 y) (B y)
    refine (abs_sub_le _ (J u true) _).trans (add_le_add
      (single q u (G t.1) (f true) (fun y s => bounded T K G loss hl true n _ _ _ s)) ?_)
    unfold J
    rw [disintegrate q u (f true), disintegrate q u (f false), ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg ((u.predictive q).nonneg y)]
    exact mul_le_mul_of_nonneg_left (ih (t.2 y) (y :: h) (B y)) ((u.predictive q).nonneg y)

/-- Compare with the library's fine filter. The fallback can be history dependent. -/
theorem budget_eq_filter (n : ℕ) (t : PolicyTree A Y n) (h : List Y) (p : FiniteLaw X)
    (fallback : List Y → FiniteLaw X) :
    budget T K G n t p =
      filterValue T K fallback (fun _ b a => charge ((T a).predictive b) (K a) (G a))
        (fun _ _ => 0) n t h p := by
  induction n generalizing h p with
  | zero => rfl
  | succ n ih =>
    rw [budget, filterValue]
    dsimp only
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    rcases ((K t.1).predictive ((T t.1).predictive p)).nonneg y |>.eq_or_lt with hy | hy
    · rw [← hy, zero_mul, zero_mul]
    · simp only [sensedBelief, dite_eq_left hy, ih _ (y :: h)]

/-- Local sufficiency is required only along reachable fine histories. -/
def Passes : (n : ℕ) → PolicyTree A Y n → FiniteLaw X → Prop
  | 0, _, _ => True
  | n+1, t, p =>
    let q := (T t.1).predictive p
    (∀ x z, testLoss q (K t.1) (G t.1) x z = 0) ∧
      ∀ y, 0 < (K t.1).predictive q y →
        Passes n (t.2 y) (sensedBelief q (K t.1) y q)

theorem charge_nonneg (p : FiniteLaw X) (L : FiniteKernel X Y) (H : FiniteKernel Y Z) :
    0 ≤ charge p L H :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => JointRiskMargins.opposed_nonneg _

theorem charge_zero_iff (p : FiniteLaw X) (L : FiniteKernel X Y) (H : FiniteKernel Y Z) :
    charge p L H = 0 ↔ ∀ x z, testLoss p L H x z = 0 := by
  have hn (x : X) (z : Z) : 0 ≤ localLoss p L H x z :=
    JointRiskMargins.opposed_nonneg _
  constructor
  · intro hz
    rw [tests_iff_recovery]
    refine ⟨DecisionRisk.bayesReverse (L.predictive p) H (fun _ => L.predictive p), ?_⟩
    intro x hx
    have hu := (Finset.sum_eq_zero_iff_of_nonneg
      (f := fun i => ∑ z, localLoss p L H i z)
      (fun i _ => Finset.sum_nonneg fun z _ => hn i z)).mp hz x (Finset.mem_univ x)
    have hb := row_bound p L H x
    rw [hu, mul_zero] at hb
    apply FiniteLaw.ext_mass
    funext y
    have he := (Finset.single_le_sum
      (f := fun j => |p x * (L x j - decoded p L H x j)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ y)).trans hb
    exact (sub_eq_zero.mp ((mul_eq_zero.mp (abs_nonpos_iff.mp he)).resolve_left hx.ne')).symm
  · intro ht
    exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun z _ =>
      le_antisymm ((localLoss_le p L H x z).trans (ht x z).le) (hn x z)

theorem budget_nonneg (n : ℕ) (t : PolicyTree A Y n) (p : FiniteLaw X) :
    0 ≤ budget T K G n t p := by
  induction n generalizing p with
  | zero => exact le_rfl
  | succ n ih =>
    rw [budget]
    exact add_nonneg (charge_nonneg _ _ _) (Finset.sum_nonneg fun y _ =>
      mul_nonneg (((K t.1).predictive _).nonneg y) (ih _ _))

theorem budget_zero_iff (n : ℕ) (t : PolicyTree A Y n) (p : FiniteLaw X) :
    budget T K G n t p = 0 ↔ Passes T K G n t p := by
  induction n generalizing p with
  | zero => simp [budget, Passes]
  | succ n ih =>
    let q := (T t.1).predictive p
    let B := fun y => sensedBelief q (K t.1) y q
    let m := (K t.1).predictive q
    have hn (y : Y) : 0 ≤ m y * budget T K G n (t.2 y) (B y) :=
      mul_nonneg (m.nonneg y) (budget_nonneg T K G n _ _)
    rw [budget, Passes]
    dsimp only
    rw [add_eq_zero_iff_of_nonneg (charge_nonneg _ _ _) (Finset.sum_nonneg fun y _ => hn y),
      charge_zero_iff, Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hn y)]
    simp only [Finset.mem_univ, forall_const]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro y
    rcases (m.nonneg y).eq_or_lt with h | h
    · change m y * _ = 0 ↔ (0 < m y → _)
      simp [← h]
    · exact ⟨fun hz _ => (ih _ _).mp ((mul_eq_zero.mp hz).resolve_left h.ne'),
        fun he => mul_eq_zero_of_right _ ((ih _ _).mpr (he h))⟩

theorem exact_simulation (hl : ∀ h x, loss h x ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (t : PolicyTree A Y n) (h : List Y) (p : FiniteLaw X)
    (ht : Passes T K G n t p) :
    mean p (run T K G loss true n t h p) =
      mean p (run T K G loss false n t h p) := by
  have hb := adaptive_bound T K G loss hl n t h p
  rw [(budget_zero_iff T K G n t p).mpr ht] at hb
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hb)

end
end FEP.AdaptiveRecovery
