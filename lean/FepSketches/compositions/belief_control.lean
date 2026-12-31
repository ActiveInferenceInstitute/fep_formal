module
public import FepSketches.compositions.belief_pomdp
public import FepSketches.compositions.compact_control

@[expose] public section

/-!
# Discounted Bayesian control without a grid

On the full simplex, the compact controller minimizes the catalog risk
and ambiguity, a continuous charge and the expected continuation after
Bayesian conditioning. On a closed finite chart it recovers the existing
finite fixed point, even when the chart has duplicate indices.
-/

namespace FEPComposed.BeliefControl

open FEP FEP.FiniteInformation FEPComposed.BeliefPOMDP
open FEPComposed.CompactControl Filter
open scoped Topology

noncomputable section

variable {S U Y : Type*} [Fintype S] [TopologicalSpace U] [Fintype Y] (D : System S U Y)

theorem regular : Regular (process D) :=
  ⟨continuous_stage D, continuous_observation D, continuous_update D⟩

variable [CompactSpace U] [Nonempty U]

def cost : C(Belief S, ℝ) := value (process D) (regular D)

def act : Belief S → U := stationary (process D) (regular D)

def score (v : Belief S → ℝ) (b : Belief S) (u : U) : ℝ :=
  finiteKL (report D b u) D.preferences +
    conditionalEntropy (prediction D b u) (D.likelihood u) + D.charge b u +
    D.discount * ∑ y, report D b u y * v (posterior D b u y)

omit [CompactSpace U] [Nonempty U] in
theorem score_eq (v : Belief S → ℝ) (b : Belief S) (u : U) :
    score D v b u = DiscountedControl.Q (process D) v b u := by
  unfold DiscountedControl.Q DiscountedControl.backup
  rw [risk_form]
  rfl

theorem optimal (b : Belief S) (u : U) : cost D b ≤ score D (cost D) b u := by
  rw [score_eq]
  exact optimal_le _ (regular D) _ _

theorem attained (b : Belief S) : cost D b = score D (cost D) b (act D b) := by
  rw [score_eq]
  exact stationary_eq _ (regular D) _

theorem continuous_act
    (hu : ∀ b u, score D (cost D) b u = cost D b → u = act D b) :
    Continuous (act D) := by
  apply stationary_continuous
  intro b u h
  exact hu b u ((score_eq D _ _ _).trans h)

theorem achieves (b : Belief S) :
    Tendsto (fun n ↦ DiscountedControl.rollout (process D)
      (DiscountedControl.feedback (act D)) 0 n [] b) atTop (𝓝 (cost D b)) :=
  stationary_tendsto _ (regular D) b

theorem competes (π : DiscountedControl.Policy (Belief S) U Y) (b : Belief S) :
    ∃ r : ℝ, cost D b ≤ r ∧
      Tendsto (fun n ↦ DiscountedControl.rollout (process D) π 0 n [] b) atTop (𝓝 r) := by
  obtain ⟨r,hr,ht,_⟩ := policy_cost _ (regular D) π b
  exact ⟨r,hr,ht⟩

/-- Restriction commutes with optimization when the stage, report law
and posterior update agree at every action. No interpolation is involved. -/
theorem restrict_chart {B : Type*} [Fintype B] (M : DiscountedControl.Model B U Y)
    (H : DiscountedControl.Attained M) (e : B → Belief S)
    (hd : M.discount = D.discount)
    (hs : ∀ b a, M.stage b a = (process D).stage (e b) a)
    (ho : ∀ b a, M.observation b a = report D (e b) a)
    (hp : ∀ b a y, e (M.update b a y) = posterior D (e b) a y) :
    (fun b ↦ cost D (e b)) = DiscountedControl.optimalValue M H := by
  let v := fun b ↦ cost D (e b)
  have hq (b : B) (a : U) : DiscountedControl.Q M v b a = score D (cost D) (e b) a := by
    rw [score_eq]
    simp only [DiscountedControl.Q, DiscountedControl.backup, v, hs, hd, ho, hp]
    rfl
  apply DiscountedControl.unique
  funext b
  apply le_antisymm
  · exact (DiscountedControl.bellman_le M H v b (act D (e b))).trans_eq
      ((hq _ _).trans (attained D (e b)).symm)
  exact (optimal D (e b) _).trans_eq (hq b (DiscountedControl.select M H v b)).symm

end

end FEPComposed.BeliefControl
