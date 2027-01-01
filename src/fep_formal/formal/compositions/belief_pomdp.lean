module
public import FepSketches.compositions.discounted_efe

@[expose] public section

/-!
# Active inference on the entire finite-state belief simplex

The state law may have zero coordinates. Every transition row is strictly
positive, and every report is visible from at least one possible next state.
These conditions allow deterministic sensors. Each action fixes a separate
catalog generative model with one policy. The external control set may be
infinite, with both dynamics and sensing depending continuously on control.
-/

namespace FEPComposed.BeliefPOMDP

open FEP FEP.ActiveInference FEP.FiniteInformation FEP.TemporalInference
open FEPComposed.DiscountedControl Finset

noncomputable section

/-- The subspace topology is coordinatewise convergence of all masses. -/
abbrev Belief (S : Type*) [Fintype S] :=
  { p : S → ℝ // (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1 }

variable {S U Y : Type*} [Fintype S] [TopologicalSpace U] [Fintype Y]

def law (b : Belief S) : FiniteLaw S := ⟨b.val, b.property.1, b.property.2⟩

def embed (p : FiniteLaw S) : Belief S := ⟨p.mass, p.nonneg, p.sum_one⟩

theorem law_embed (p : FiniteLaw S) : law (embed p) = p := rfl

theorem embed_law (b : Belief S) : embed (law b) = b := rfl

theorem continuous_mass (s : S) : Continuous (fun b : Belief S ↦ law b s) :=
  (continuous_apply s).comp continuous_subtypeVal

theorem compact_simplex (S : Type*) [Fintype S] :
    IsCompact { p : S → ℝ | (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1 } := by
  apply IsCompact.of_isClosed_subset (s := Set.Icc 0 1) isCompact_Icc
  · exact (isClosed_le (continuous_const (y := (0 : S → ℝ))) continuous_id).inter
      (isClosed_eq (continuous_finsetSum univ fun s _ ↦ continuous_apply s) continuous_const)
  · intro p hp
    exact ⟨hp.1, fun s ↦ (law ⟨p, hp⟩).mass_le_one s⟩

instance compactBelief : CompactSpace (Belief S) :=
  isCompact_iff_compactSpace.mp (compact_simplex S)

instance nonemptyBelief [Nonempty S] : Nonempty (Belief S) :=
  ⟨embed FiniteLaw.uniform⟩

structure System (S U Y : Type*) [Fintype S] [TopologicalSpace U] [Fintype Y] where
  transition : U → FiniteKernel S S
  likelihood : U → FiniteKernel S Y
  preferences : FiniteLaw Y
  charge : Belief S → U → ℝ
  transition_cont : ∀ s t, Continuous (fun u ↦ transition u s t)
  likelihood_cont : ∀ s y, Continuous (fun u ↦ likelihood u s y)
  charge_cont : Continuous (fun z : Belief S × U ↦ charge z.1 z.2)
  transition_pos : ∀ u s t, 0 < transition u s t
  visible : ∀ u y, ∃ s, 0 < likelihood u s y
  preference_pos : ∀ y, 0 < preferences y
  discount : ℝ
  nonneg : 0 ≤ discount
  lt_one : discount < 1

variable (D : System S U Y)

def prediction (b : Belief S) (u : U) : FiniteLaw S :=
  (D.transition u).predictive (law b)

def report (b : Belief S) (u : U) : FiniteLaw Y :=
  (D.likelihood u).predictive (prediction D b u)

theorem prediction_pos (b : Belief S) (u : U) (t : S) : 0 < prediction D b u t := by
  have h : 0 < ∑ s, law b s := by rw [(law b).sum_one]; exact zero_lt_one
  obtain ⟨s, hs, hp⟩ := (sum_pos_iff_of_nonneg (fun i _ ↦ (law b).nonneg i)).mp h
  rw [prediction, FiniteKernel.predictive_mass]
  exact sum_pos' (fun i _ ↦ mul_nonneg ((law b).nonneg i) (D.transition_pos u i t).le)
    ⟨s, hs, mul_pos hp (D.transition_pos u s t)⟩

theorem report_pos (b : Belief S) (u : U) (y : Y) : 0 < report D b u y := by
  obtain ⟨s, hs⟩ := D.visible u y
  rw [report, FiniteKernel.predictive_mass]
  exact sum_pos' (fun i _ ↦ mul_nonneg (prediction_pos D b u i).le ((D.likelihood u).nonneg i y))
    ⟨s, mem_univ _, mul_pos (prediction_pos D b u s) hs⟩

def posterior (b : Belief S) (u : U) (y : Y) : Belief S :=
  embed (forwardFilter (law b) (D.transition u) (D.likelihood u) y (report_pos D b u y))

def slice (b : Belief S) (u : U) : GenerativeModel Unit S Y :=
  ⟨law b, fun _ ↦ D.transition u, D.likelihood u, D.preferences, FiniteLaw.uniform⟩

theorem support (b : Belief S) (u : U) : FullSupport (slice D b u) :=
  ⟨fun _ ↦ prediction_pos D b u, fun _ ↦ report_pos D b u, D.preference_pos⟩

def process : Model (Belief S) U Y where
  observation := report D
  update := posterior D
  stage b u := expectedFreeEnergy (slice D b u) () + D.charge b u
  discount := D.discount
  nonneg := D.nonneg
  lt_one := D.lt_one

theorem risk_form (b : Belief S) (u : U) :
    (process D).stage b u =
      finiteKL (report D b u) D.preferences +
      conditionalEntropy (prediction D b u) (D.likelihood u) + D.charge b u := by
  change expectedFreeEnergy (slice D b u) () + D.charge b u = _
  rw [expectedFreeEnergy_eq_risk_add_ambiguity _ _ (support D b u)]
  rfl

theorem reconstruction (b : Belief S) (u : U) (y : Y) (s : S) :
    law ((process D).update b u y) s * (process D).observation b u y =
      prediction D b u s * D.likelihood u s y :=
  forwardFilter_reconstruction _ _ _ _ (report_pos D b u y) s

theorem continuous_prediction (s : S) :
    Continuous (fun z : Belief S × U ↦ prediction D z.1 z.2 s) := by
  simp only [prediction, FiniteKernel.predictive_mass]
  exact continuous_finsetSum _ fun t _ ↦
    ((continuous_mass t).comp continuous_fst).mul ((D.transition_cont t s).comp continuous_snd)

theorem continuous_observation (y : Y) :
    Continuous (fun z : Belief S × U ↦ (process D).observation z.1 z.2 y) := by
  change Continuous (fun z : Belief S × U ↦ report D z.1 z.2 y)
  simp only [report, FiniteKernel.predictive_mass]
  exact continuous_finsetSum _ fun s _ ↦
    (continuous_prediction D s).mul ((D.likelihood_cont s y).comp continuous_snd)

theorem continuous_update (y : Y) :
    Continuous (fun z : Belief S × U ↦ (process D).update z.1 z.2 y) := by
  apply continuous_induced_rng.2
  apply continuous_pi
  intro s
  exact ((continuous_prediction D s).mul ((D.likelihood_cont s y).comp continuous_snd)).div
    (continuous_observation D y) (fun z ↦ (report_pos D z.1 z.2 y).ne')

theorem continuous_risk :
    Continuous (fun z : Belief S × U ↦ finiteKL (report D z.1 z.2) D.preferences) := by
  unfold finiteKL
  exact continuous_finsetSum _ fun y _ ↦ continuous_const.mul
    (InformationTheory.continuous_klFun.comp
      ((continuous_observation D y).div_const (D.preferences y)))

theorem continuous_ambiguity :
    Continuous (fun z : Belief S × U ↦
      conditionalEntropy (prediction D z.1 z.2) (D.likelihood z.2)) := by
  unfold conditionalEntropy entropy
  exact continuous_finsetSum _ fun s _ ↦ (continuous_prediction D s).mul
    (continuous_finsetSum _ fun y _ ↦
      Real.continuous_negMulLog.comp ((D.likelihood_cont s y).comp continuous_snd))

theorem continuous_stage :
    Continuous (fun z : Belief S × U ↦ (process D).stage z.1 z.2) := by
  simp only [risk_form]
  exact ((continuous_risk D).add (continuous_ambiguity D)).add D.charge_cont

/-- Before the report, averaging posteriors recovers the prediction. -/
theorem posterior_mean (b : Belief S) (u : U) (s : S) :
    ∑ y, (process D).observation b u y * law ((process D).update b u y) s =
      prediction D b u s := by
  simp_rw [mul_comm ((process D).observation b u _), reconstruction]
  rw [← mul_sum, (D.likelihood u).sum_one, mul_one]

/-- The identity holds for every real latent feature, including signed costs. -/
theorem tower (b : Belief S) (u : U) (f : S → ℝ) :
    ∑ y, (process D).observation b u y * (∑ s, law ((process D).update b u y) s * f s) =
      ∑ s, prediction D b u s * f s := by
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, posterior_mean]

/-- One positive denominator bound works simultaneously at every prior,
action and report. Compactness of the action space matters here. -/
theorem evidence_floor [CompactSpace U] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b u y, ε ≤ (process D).observation b u y := by
  have h (y : Y) := isCompact_univ.exists_forall_le'
    (continuous_observation D y).continuousOn
    (fun z _ ↦ report_pos D z.1 z.2 y)
  choose δ hδ hm using h
  have hY : (univ : Finset Y).Nonempty := by
    apply nonempty_of_sum_ne_zero (f := D.preferences.mass)
    rw [D.preferences.sum_one]
    exact one_ne_zero
  obtain ⟨y, _, hy⟩ := exists_min_image univ δ hY
  exact ⟨δ y, hδ y, fun b u t ↦ (hy t (mem_univ t)).trans (hm t (b,u) (Set.mem_univ _))⟩

/-- Follow a report word in chronological order. The outputs are the
word likelihood and the final posterior. Only the first `ys.length`
actions enter the calculation. -/
def scan : List Y → Belief S → (ℕ → U) → ℝ × Belief S
  | [], b, _ => (1, b)
  | y :: ys, b, a =>
      let z := scan ys ((process D).update b (a 0) y) (fun i ↦ a (i+1))
      ((process D).observation b (a 0) y * z.1, z.2)

/-- Joint continuity in the initial belief and the entire action stream
for a fixed report word. The stream carries the product topology. -/
theorem continuous_scan (ys : List Y) :
    Continuous (fun z : Belief S × (ℕ → U) ↦ scan D ys z.1 z.2) := by
  induction ys with
  | nil => exact continuous_const.prodMk continuous_fst
  | cons y ys ih =>
    have h : Continuous (fun z : Belief S × (ℕ → U) ↦ (z.1, z.2 0)) :=
      continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd)
    have ht : Continuous (fun z : Belief S × (ℕ → U) ↦ fun i : ℕ ↦ z.2 (i+1)) :=
      continuous_pi fun i ↦ (continuous_apply (i+1)).comp continuous_snd
    have hc := ih.comp (((continuous_update D y).comp h).prodMk ht)
    exact (((continuous_observation D y).comp h).mul hc.fst).prodMk hc.snd

theorem word_floor [CompactSpace U] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (ys : List Y) b a, ε ^ ys.length ≤ (scan D ys b a).1 := by
  obtain ⟨ε, hp, hm⟩ := evidence_floor D
  refine ⟨ε, hp, ?_⟩
  intro ys b a
  induction ys generalizing b a with
  | nil => simp [scan]
  | cons y ys ih =>
    rw [List.length_cons, pow_succ']
    exact mul_le_mul (hm b (a 0) y) (ih _ _) (pow_nonneg hp.le _) (report_pos D b (a 0) y).le

end

end FEPComposed.BeliefPOMDP
