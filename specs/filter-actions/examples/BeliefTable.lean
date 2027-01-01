import FepSketches.composed

/-!
# From belief feedback to a finite table driven by reports

The controller knows an initial index. It can observe each new report,
but has no access to the true posterior or the hidden state. We charge
approximation loss only on reachable pairs of beliefs and indices.
-/

namespace FilterActions.BeliefTable

open FEP FEPComposed FEPComposed.AverageControl
open FEPComposed.DiscountedControl (Model Policy)
open scoped NNReal

noncomputable section

structure Table (I U Y : Type*) where
  action : I → U
  next : I → Y → I

variable {B I U Y : Type*} (T : Table I U Y)

def run (i : I) (ys : List Y) : I := ys.foldl T.next i

def reports (h : List (B × U × Y)) := h.map fun t ↦ t.2.2

def control (i : I) : Policy B U Y := fun h _ ↦ T.action (run T i (reports h))

theorem observations_only (i : I) (h k : List (B × U × Y)) (b c : B)
    (he : reports h = reports k) : control T i h b = control T i k c := by
  rw [control,control,he]

theorem advance (i : I) (h : List (B × U × Y)) (b : B) (u : U) (y : Y) :
    run T i (reports (h ++ [(b,u,y)])) = T.next (run T i (reports h)) y := by
  simp [reports, run, List.foldl_append]

variable [Fintype Y] (M : Model B U Y)

/-- A local test. An index may represent a whole set of possible beliefs. -/
structure Certificate (holds : B → I → Prop) (v : B → ℝ) (a : ℝ) : Prop where
  invariant : ∀ b j, holds b j → ∀ y,
    holds (M.update b (T.action j) y) (T.next j y)
  bound : ∀ b j, holds b j → step M v b (T.action j) ≤ a + v b

variable {T M} {holds : B → I → Prop} {v : B → ℝ} {a : ℝ}
    (H : Certificate T M holds v a)

include H

theorem cost (i : I) (n : ℕ) (h : List (B × U × Y)) (b : B)
    (hb : holds b (run T i (reports h))) :
    bill M M.stage (control T i) v n h b ≤ n*a + v b := by
  induction n generalizing h b with
  | zero => simp [bill]
  | succ n ih =>
    let j := run T i (reports h)
    let u := T.action j
    have he (y : Y) : holds (M.update b u y) (run T i (reports (h ++ [(b,u,y)]))) := by
      rw [advance]
      exact H.invariant b j hb y
    have ht := Finset.sum_le_sum (s := Finset.univ) fun y _ ↦
      mul_le_mul_of_nonneg_left (ih _ _ (he y)) ((M.observation b u).nonneg y)
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,FiniteLaw.sum_one,one_mul] at ht
    rw [bill]
    refine (add_le_add le_rfl ht).trans ?_
    change M.stage b u + (n*a + expect M v b u) ≤ _
    have ha : M.stage b u + expect M v b u ≤ a + v b := H.bound b j hb
    rw [Nat.cast_succ]
    linarith only [ha]

theorem total_bound (i : I) (b : B) (hb : holds b i) (L : ℝ) (hl : ∀ c, L ≤ v c)
    (n : ℕ) : total M (control T i) n b ≤ n*a + v b - L := by
  have ht := bill_mono M M.stage M.stage (control T i) (fun _ ↦ L) v
    (fun _ _ ↦ le_rfl) hl n [] b
  rw [bill_shift] at ht
  exact le_sub_iff_add_le.mpr (ht.trans (cost H i n [] b hb))

theorem regret {g : ℝ} {f : B → U} (S : Solution M g v f)
    {L R : ℝ} (hL : ∀ c, L ≤ v c) (hR : ∀ c, v c ≤ R)
    (i : I) (b : B) (hb : holds b i) (π : Policy B U Y) (n : ℕ) :
    total M (control T i) n b - total M π n b ≤ n*(a-g) + (R-L) := by
  linarith only [total_bound H i b hb L hL n, lower M g R v hR S.optimal π n b]

omit H

variable [MetricSpace B] (M)

/-- Store an action and a report-indexed successor for each representative.
The exact filter is only used to define the table. -/
def compile (point : I → B) (index : B → I) (f : B → U) : Table I U Y where
  action i := f (point i)
  next i y := index (M.update (point i) (f (point i)) y)

theorem certify (point : I → B) (index : B → I) (f : B → U)
    (r ε δ : ℝ) (hr : 0 ≤ r) (budget : r*δ + ε ≤ δ)
    (grid : ∀ b, dist b (point (index b)) ≤ ε)
    (update : ∀ b c u y, dist (M.update b u y) (M.update c u y) ≤ r * dist b c)
    (localCost : ∀ b c, dist b c ≤ δ → step M v b (f c) ≤ a + v b) :
    Certificate (compile M point index f) M (fun b i ↦ dist b (point i) ≤ δ) v a := by
  refine ⟨?_, fun b i h ↦ localCost b _ h⟩
  intro b i h y
  let u := f (point i)
  exact (dist_triangle _ (M.update (point i) u y) _).trans
    ((add_le_add ((update b (point i) u y).trans (mul_le_mul_of_nonneg_left h hr))
      (grid _)).trans budget)

variable {L r K : ℝ≥0} (S : AverageLimit.Stable M L r K)

include S

theorem score_lipschitz (hv : LipschitzWith K v) (b c : B) (u : U) :
    |step M v b u - step M v c u| ≤ K * dist b c := by
  rw [step,step,add_sub_add_comm]
  apply (abs_add_le _ _).trans
  apply (add_le_add (S.stage b c u) (S.filter v hv b c u)).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right S.budget dist_nonneg

theorem feedback_error (hv : LipschitzWith K v) {g : ℝ} {f : B → U}
    (P : Solution M g v f) (b c : B) :
    step M v b (f c) ≤ g + 2*K*dist b c + v b := by
  have hx := (abs_le.mp (score_lipschitz M S hv b c (f c))).2
  have hy := hv.dist_le_mul b c
  rw [Real.dist_eq] at hy
  rw [P.achieves] at hx
  linarith only [hx,(abs_le.mp hy).1]

/-- The budget for the expected continuation and the per-report contraction
are different hypotheses. Only the second controls the index error. -/
theorem stable_table (hv : LipschitzWith K v) {g : ℝ} {f : B → U}
    (P : Solution M g v f) (point : I → B) (index : B → I)
    (ρ ε δ : ℝ) (hr : 0 ≤ ρ) (budget : ρ*δ + ε ≤ δ)
    (grid : ∀ b, dist b (point (index b)) ≤ ε)
    (update : ∀ b c u y, dist (M.update b u y) (M.update c u y) ≤ ρ * dist b c) :
    Certificate (compile M point index f) M (fun b i ↦ dist b (point i) ≤ δ)
      v (g + 2*K*δ) := by
  apply certify M point index f ρ ε δ hr budget grid update
  intro b c h
  apply (feedback_error M S hv P b c).trans
  gcongr

end

end FilterActions.BeliefTable
