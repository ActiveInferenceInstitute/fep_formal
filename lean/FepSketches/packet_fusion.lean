module
public import FepSketches.jet_transport
public import FepSketches.temporal_inference

@[expose] public section

/-!
# Asynchronous evidence on a finite set of trajectories

Each x indexes a whole hypothesis, including any hidden history. A packet
may represent a joint sensor block. Multiplication across blocks is a model
assumption. An unavailable packet contributes one. Unique packet IDs are
the caller's responsibility. Informative silence requires its own factor.
-/
namespace FEP.PacketFusion

open FEP.TemporalInference Finset

noncomputable section

variable {X Y : Type*}

structure Packet (X : Type*) where
  sampled : ℝ
  arrived : ℝ
  causal : sampled ≤ arrived
  score : X → ℝ
  nonneg : ∀ x, 0 ≤ score x
  bounded : ∀ x, score x ≤ 1

/-- The score is evaluated at sampling time, even when delivered later. -/
def sensor (path : X → Polynomial ℝ) (i : ℕ) (s r : ℝ) (h : s ≤ r)
    (L : ℝ → ℝ) (hL : ∀ z, L z ∈ Set.Icc (0:ℝ) 1) : Packet X where
  sampled := s
  arrived := r
  causal := h
  score x := L (JetTransport.coord (JetTransport.advance (path x) s) i)
  nonneg _ := (hL _).1
  bounded _ := (hL _).2

def factor (t : ℝ) (e : Packet X) (x : X) : ℝ :=
  if e.arrived ≤ t then e.score x else 1

def weight (t : ℝ) (es : List (Packet X)) (x : X) : ℝ :=
  (es.map (fun e => factor t e x)).prod

theorem weight_nonneg (t : ℝ) (es : List (Packet X)) (x : X) :
    0 ≤ weight t es x := by
  induction es with
  | nil => simp [weight]
  | cons e es ih =>
    change 0 ≤ factor t e x * weight t es x
    exact mul_nonneg (by unfold factor; split; exact e.nonneg x; exact zero_le_one) ih

theorem weight_append (t : ℝ) (u v : List (Packet X)) (x : X) :
    weight t (u ++ v) x = weight t u x * weight t v x := by
  simp [weight]

theorem pending (t : ℝ) (e : Packet X) (es : List (Packet X)) (h : t < e.arrived) :
    weight t (e :: es) = weight t es := by
  funext x
  simp [weight, factor, not_le.mpr h]

/-- Incremental replay needs only packets that crossed the arrival cutoff.
This partition includes the right endpoint and excludes the left. -/
theorem arrival_split (s t : ℝ) (hst : s ≤ t) (es : List (Packet X)) (x : X) :
    weight t es x =
      weight s es x * weight t (es.filter (fun e => decide (s < e.arrived))) x := by
  induction es with
  | nil => simp [weight]
  | cons e es ih =>
    change factor t e x * weight t es x = factor s e x * weight s es x * _
    rw [ih]
    by_cases h : s < e.arrived
    · simp [h, weight, factor, not_le.mpr h, mul_left_comm]
    · have he := le_of_not_gt h
      simp [h, weight, factor, he, he.trans hst, mul_assoc]

variable [Fintype X]

def evidence (p : FiniteLaw X) (t : ℝ) (es : List (Packet X)) : ℝ :=
  smoothingNormalizer p (weight t es)

def fuse (p : FiniteLaw X) (t : ℝ) (es : List (Packet X))
    (h : 0 < evidence p t es) : FiniteLaw X :=
  forwardBackwardSmoothing p (weight t es) (weight_nonneg t es) h

theorem fuse_mass (p : FiniteLaw X) (t : ℝ) (es : List (Packet X))
    (h : 0 < evidence p t es) (x : X) :
    fuse p t es h x = p x * weight t es x / evidence p t es := rfl

theorem fuse_perm (p : FiniteLaw X) (t : ℝ) {u v : List (Packet X)}
    (hp : u.Perm v) (hu : 0 < evidence p t u) (hv : 0 < evidence p t v) :
    fuse p t u hu = fuse p t v hv := by
  have he : weight t u = weight t v :=
    funext fun x => (hp.map (fun e => factor t e x)).prod_eq
  apply FiniteLaw.ext_mass
  funext x
  rw [fuse_mass, fuse_mass, evidence, evidence, he]

theorem empty_fusion (p : FiniteLaw X) (t : ℝ) (h : 0 < evidence p t []) :
    fuse p t [] h = p := by
  apply FiniteLaw.ext_mass
  funext x
  simp [fuse_mass, evidence, smoothingNormalizer, weight, p.sum_one]

/-- Normalization telescopes, even when some individual paths are impossible. -/
theorem evidence_split (p : FiniteLaw X) (s t : ℝ) (u v z : List (Packet X))
    (hu : 0 < evidence p s u)
    (hsplit : ∀ x, weight t z x = weight s u x * weight t v x) :
    evidence (fuse p s u hu) t v = evidence p t z / evidence p s u := by
  change (∑ x, fuse p s u hu x * weight t v x) =
    (∑ x, p x * weight t z x) / evidence p s u
  rw [sum_div]
  apply sum_congr rfl
  intro x _
  rw [fuse_mass, hsplit]
  ring

/-- Batch replay and sequential conditioning on the same path space agree.
Only the two batch normalizers need positive support. -/
theorem replay (p : FiniteLaw X) (s t : ℝ) (u v z : List (Packet X))
    (hu : 0 < evidence p s u) (hz : 0 < evidence p t z)
    (hsplit : ∀ x, weight t z x = weight s u x * weight t v x) :
    ∃ hv : 0 < evidence (fuse p s u hu) t v,
      fuse (fuse p s u hu) t v hv = fuse p t z hz := by
  have he := evidence_split p s t u v z hu hsplit
  refine ⟨he.symm ▸ div_pos hz hu, FiniteLaw.ext_mass ?_⟩
  funext x
  rw [fuse_mass, fuse_mass, fuse_mass, he, hsplit]
  field_simp

theorem replay_late (p : FiniteLaw X) (s t : ℝ) (hst : s ≤ t) (es : List (Packet X))
    (hs : 0 < evidence p s es) (ht : 0 < evidence p t es) :
    let delta := es.filter (fun e => decide (s < e.arrived))
    ∃ h : 0 < evidence (fuse p s es hs) t delta,
      fuse (fuse p s es hs) t delta h = fuse p t es ht :=
  replay p s t es _ es hs ht (arrival_split s t hst es)

/-- Push the smoothed trajectory law to any finite readout, including
a past state. Histories that share the readout are summed, not discarded. -/
theorem smoothed_readout [Fintype Y] [DecidableEq Y] (p : FiniteLaw X)
    (t : ℝ) (es : List (Packet X)) (h : 0 < evidence p t es) (g : X → Y) (y : Y) :
    (FiniteLaw.map g (fuse p t es h)) y =
      (∑ x, if g x = y then p x * weight t es x else 0) / evidence p t es := by
  rw [FiniteLaw.map_mass, sum_div]
  apply sum_congr rfl
  intro x _
  split <;> simp [fuse_mass]

/-- A realized list can be calibrated to a row of a joint observation model.
This bridge allows dependent reports within a sensor block. -/
theorem posterior_of_channel [Fintype Y] (p : FiniteLaw X) (K : FiniteKernel X Y)
    (y : Y) (t : ℝ) (es : List (Packet X)) (he : ∀ x, weight t es x = K x y)
    (h : 0 < evidence p t es) (hy : 0 < K.predictive p y) :
    fuse p t es h = K.posterior p y hy := by
  have hz : evidence p t es = K.predictive p y := by
    simp only [evidence, smoothingNormalizer, FiniteKernel.predictive_mass, he]
  apply FiniteLaw.ext_mass
  funext x
  rw [fuse_mass, hz, he]
  rfl

/-- Joint versus product likelihood error in prior-weighted L1. -/
def discrepancy (p : FiniteLaw X) (t : ℝ) (u v : List (Packet X)) : ℝ :=
  ∑ x, p x * |weight t u x - weight t v x|

theorem evidence_error (p : FiniteLaw X) (t : ℝ) (u v : List (Packet X)) :
    |evidence p t u - evidence p t v| ≤ discrepancy p t u v := by
  unfold evidence smoothingNormalizer discrepancy
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro x _
  rw [← mul_sub, abs_mul, abs_of_nonneg (p.nonneg x)]

/-- The L1 error of normalized beliefs is at most twice the raw error
divided by the reference evidence. Swap the arguments for the other bound. -/
theorem fusion_error (p : FiniteLaw X) (t : ℝ) (u v : List (Packet X))
    (hu : 0 < evidence p t u) (hv : 0 < evidence p t v) :
    (∑ x, |fuse p t u hu x - fuse p t v hv x|) ≤
      2 * discrepancy p t u v / evidence p t u := by
  apply (le_div_iff₀ hu).mpr
  rw [sum_mul]
  have hb (x : X) :
      |fuse p t u hu x - fuse p t v hv x| * evidence p t u ≤
      p x * |weight t u x - weight t v x| +
      fuse p t v hv x * |evidence p t u - evidence p t v| := by
    have ha : fuse p t u hu x * evidence p t u = p x * weight t u x :=
      div_mul_cancel₀ _ hu.ne'
    have hc : fuse p t v hv x * evidence p t v = p x * weight t v x :=
      div_mul_cancel₀ _ hv.ne'
    have he : (fuse p t u hu x - fuse p t v hv x) * evidence p t u =
        p x * (weight t u x - weight t v x) -
          fuse p t v hv x * (evidence p t u - evidence p t v) := by
      linear_combination ha - hc
    rw [← abs_of_pos hu, ← abs_mul, he, abs_of_pos hu]
    simpa only [abs_mul, abs_of_nonneg (p.nonneg x),
      abs_of_nonneg ((fuse p t v hv).nonneg x)] using
      abs_sub (p x * (weight t u x - weight t v x))
        (fuse p t v hv x * (evidence p t u - evidence p t v))
  refine (sum_le_sum (fun x _ => hb x)).trans ?_
  rw [sum_add_distrib, ← sum_mul, (fuse p t v hv).sum_one, one_mul]
  change discrepancy p t u v + _ ≤ _
  linarith [evidence_error p t u v]

end

end FEP.PacketFusion
