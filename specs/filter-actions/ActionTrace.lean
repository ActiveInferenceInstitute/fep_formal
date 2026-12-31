import FilterBounds
import InformationMargins

/-!
# Closed-loop replay with uncertain initial beliefs

The certificate uses a single reference filter. It forces the same strict
minimizer at every prefix, including the terminal decision. Actions select
both a transition and an observation channel.
-/

namespace FilterActions

open FEP FEP.FiniteMarkovDynamics FEP.TemporalInference FEP.ControlledMarkov
open FEP.VariationalDuality FEP.ActiveInference Finset

variable {S Y A : Type*} [Fintype S] [Fintype Y] [Fintype A]

/-- Each rival loses at every belief within the specified radius. -/
def Wins (score : FiniteLaw S → A → ℝ) (p : FiniteLaw S) (r : ℝ) (a : A) : Prop :=
  ∀ q, totalVariation p q ≤ r → ∀ b, b ≠ a → score q a < score q b

theorem Wins.selected [Nonempty A] {score : FiniteLaw S → A → ℝ}
    {p q : FiniteLaw S} {r : ℝ} {a : A} (h : Wins score p r a)
    (hq : totalVariation p q ≤ r) : finiteArgmin (score q) = a := by
  by_contra hne
  exact (not_lt_of_ge (finiteArgmin_le (score q) a)) (h q hq _ hne)

omit [Fintype A] in
/-- Pairwise contrast ranges suffice, even when the losses have a large
common state-dependent offset. -/
theorem loss_wins (loss : A → S → ℝ) (p : FiniteLaw S) (r : ℝ) (a : A)
    (margin : ∀ b, b ≠ a → ∃ lo hi : ℝ, lo ≤ hi ∧
      (∀ s, loss b s - loss a s ∈ Set.Icc lo hi) ∧
      (hi - lo) * r < expectation p (loss b) - expectation p (loss a)) :
    Wins (fun q b ↦ expectation q (loss b)) p r a := by
  intro q hq b hne
  obtain ⟨lo, hi, hle, hcol, hgap⟩ := margin b hne
  exact PolicyMargins.ranking_stable p q _ _ hcol
    ((mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hle)).trans_lt hgap)

/-- Even when strict agreement fails, a reference minimizer's regret at
the other belief is bounded by the contrast displacement minus its head start. -/
theorem regret [Nonempty A] (loss : A → S → ℝ) (p q : FiniteLaw S) (a b : A)
    (ha : a = finiteArgmin (fun x ↦ expectation p (loss x)))
    {lo hi : ℝ} (hcol : ∀ s, loss a s - loss b s ∈ Set.Icc lo hi) :
    expectation q (loss a) - expectation q (loss b) ≤
      (hi - lo) * totalVariation p q - (expectation p (loss b) - expectation p (loss a)) ∧
    (hi - lo) * totalVariation p q - (expectation p (loss b) - expectation p (loss a)) ≤
      (hi - lo) * totalVariation p q := by
  have h := PolicyMargins.score_bound p q (fun s ↦ loss a s - loss b s) hcol
  have hopt : expectation p (loss a) ≤ expectation p (loss b) := by
    rw [ha]
    exact finiteArgmin_le (fun x ↦ expectation p (loss x)) b
  refine ⟨?_, sub_le_self _ (sub_nonneg.mpr hopt)⟩
  simp only [expectation, mul_sub, sum_sub_distrib] at h ⊢
  linarith [(abs_le.mp h).2]

/-- Recompute the one-step information gain at the new belief. This test
uses the existing clipped tangent margin and its predictive KL penalty. -/
theorem efe_wins (M : GenerativeModel A S Y) (a : A) (r : ℝ)
    (hpref : ∀ y, 0 < M.preferences y)
    (hpos : ∀ b y, 0 < predictedOutcome M b y)
    (lo hi : Y → ℝ)
    (hcol : ∀ s y, InformationMargins.channel M a s y ∈ Set.Icc (lo y) (hi y))
    (margin : ∀ b, b ≠ a → ∃ lower c : ℝ,
      (∀ s, lower ≤ InformationMargins.tangent M b s - InformationMargins.tangent M a s) ∧
      lower ≤ c ∧
      (c - lower) * r + (∑ y, ((hi y - lo y) * r)^2 / predictedOutcome M a y) <
      expectation M.initialState (fun s ↦ min
        (InformationMargins.tangent M b s - InformationMargins.tangent M a s) c)) :
    Wins (fun q b ↦ InformationMargins.score M b q) M.initialState r a := by
  intro q hq b hne
  obtain ⟨lower, c, hlo, hc, hgap⟩ := margin b hne
  exact InformationMargins.ranking_stable M a b hpref (hpos a) (hpos b)
    lo hi hcol lower c r hlo hc hgap q hq

variable [Nonempty A]
variable (score : FiniteLaw S → A → ℝ)
    (T : A → FiniteKernel S S) (L : A → FiniteKernel S Y)

/-- A chronological action/observation log, a final action and the
resulting posterior. Every action must really minimize the current score. -/
inductive Run : FiniteLaw S → List (A × Y) → A → FiniteLaw S → Prop where
  | done (p : FiniteLaw S) (a : A) (chosen : finiteArgmin (score p) = a) :
      Run p [] a p
  | step {p f : FiniteLaw S} {a b : A} {y : Y} {tail : List (A × Y)}
      (chosen : finiteArgmin (score p) = a)
      (hp : 0 < forwardEvidence p (T a) (L a) y)
      (rest : Run (forwardFilter p (T a) (L a) y hp) tail b f) :
      Run p ((a, y) :: tail) b f

/-- Given the initial belief and readings, deterministic minimization
leaves no freedom to change the action log or the last belief. -/
theorem run_unique {p f g : FiniteLaw S} {a b : A} {xs ys : List (A × Y)}
    (left : Run score T L p xs a f) (right : Run score T L p ys b g)
    (same : xs.map Prod.snd = ys.map Prod.snd) :
    xs = ys ∧ a = b ∧ f = g := by
  induction left generalizing ys with
  | done p a ha =>
    cases right with
    | done _ _ hb => exact ⟨rfl, ha.symm.trans hb, rfl⟩
    | step => simp at same
  | step ha _ _ ih =>
    cases right with
    | done => simp at same
    | step hb _ rest =>
      simp only [List.map_cons, List.cons.injEq] at same
      obtain ⟨rfl, htail⟩ := same
      cases ha.symm.trans hb
      obtain ⟨rfl, rfl, rfl⟩ := ih rest htail
      exact ⟨rfl, rfl, rfl⟩

/-- Reference-only checks. Neither a second belief trajectory nor its
evidences or chosen actions are parameters of the certificate. -/
inductive Certified : FiniteLaw S → ℝ → List (A × Y) → A → FiniteLaw S → ℝ → Prop where
  | done (p : FiniteLaw S) (r : ℝ) (a : A) (win : Wins score p r a) :
      Certified p r [] a p r
  | step {p f : FiniteLaw S} {r u : ℝ} {a b : A} {tail : List (A × Y)}
      (w : Reading S Y) (hT : w.T = T a) (hL : w.L = L a)
      (win : Wins score p r a) (hp : 0 < w.evidence p)
      (room : (w.hi - w.lo) * (w.d * r) < w.evidence p)
      (rest : Certified (w.update p hp) (w.radius p r) tail b f u) :
      Certified p r ((a, w.y) :: tail) b f u

/-- Any initial law in the ball can replay this observation word and
necessarily takes the logged greedy actions, including the last one. -/
theorem synchronize {p f : FiniteLaw S} {r u : ℝ} {b : A} {log : List (A × Y)}
    (cert : Certified score T L p r log b f u)
    (q : FiniteLaw S) (hq : totalVariation p q ≤ r) :
    ∃ g, Run score T L q log b g ∧ totalVariation f g ≤ u := by
  induction cert generalizing q with
  | done p r a win => exact ⟨q, .done q a (win.selected hq), hq⟩
  | @step p f r u a b tail w hT hL win hp room _ ih =>
    obtain ⟨hz, hball⟩ := w.reference_step p q hq hp room
    obtain ⟨g, run, last⟩ := ih _ hball
    refine ⟨g, ?_, last⟩
    have hz' : 0 < forwardEvidence q (T a) (L a) w.y := by
      rw [← hT, ← hL]
      exact hz
    apply Run.step (win.selected hq) hz'
    simpa only [Reading.update, hT, hL] using run

end FilterActions
