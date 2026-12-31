import FepSketches.compositions.gaussian_control

/-!
# Irregular scalar OU filtering and robust quadratic decisions

Each tick can change the elapsed time, OU parameters and measurement noise.
A missing observation means prediction alone. All filter updates use the
catalog's closed version. Its native posterior identity is almost everywhere.
-/

namespace FilterActions.GaussianActions

open FEPComposed.GaussianFilter FEPComposed.GaussianControl FEP.ControlledMarkov
open FEP.ScalarGaussianSemigroup
open scoped NNReal

noncomputable section

structure Tick where
  model : ScalarGaussianFilterModel
  reading : Option ℝ

def variance (p : ScalarGaussianBelief) : ℝ := p.family.variance

variable (w : Tick) (p q : ScalarGaussianBelief)

def decay : ℝ := w.model.dynamics.decay w.model.stepDuration

def process : ℝ := w.model.dynamics.transitionVariance w.model.stepDuration

def precision : ℝ :=
  match w.reading with
  | none => 0
  | some _ => (w.model.observationNoise.variance : ℝ)⁻¹

def next : ScalarGaussianBelief :=
  match w.reading with
  | none => predictionBelief w.model p
  | some y => posteriorBelief w.model p y

def denominator : ℝ := 1 + precision w * variance (predictionBelief w.model p)

def floorDen : ℝ := 1 + precision w * process w

theorem decay_pos : 0 < decay w := Real.exp_pos _

theorem precision_nonneg : 0 ≤ precision w := by
  unfold precision
  split <;> positivity

theorem prediction : variance (predictionBelief w.model p) =
    decay w ^ 2 * variance p + process w := by
  simp only [variance, predictionBelief, predictionVariance, NNReal.coe_add,
    NNReal.coe_mul, decay, process, NNReal.coe_mk]

theorem floor_one : 1 ≤ floorDen w :=
  le_add_of_nonneg_right (mul_nonneg (precision_nonneg w)
    (w.model.dynamics.transitionVariance w.model.stepDuration).2)

theorem den_lower : floorDen w ≤ denominator w p := by
  rw [denominator, prediction]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) p.family.variance.2))
    (precision_nonneg w))

theorem den_pos : 0 < denominator w p :=
  lt_of_lt_of_le zero_lt_one ((floor_one w).trans (den_lower w p))

/-- The natural-parameter identities also cover prediction-only ticks. -/
theorem scaled :
    (next w p).mean * denominator w p =
      (predictionBelief w.model p).mean +
      precision w * variance (predictionBelief w.model p) * w.reading.getD 0 ∧
    variance (next w p) * denominator w p = variance (predictionBelief w.model p) := by
  have hr : 0 < (w.model.observationNoise.variance : ℝ) := by
    exact_mod_cast w.model.observationNoise.variance_pos
  have hp : 0 < ((predictionBelief w.model p).family.variance : ℝ) := by
    exact_mod_cast (predictionBelief w.model p).family.variance_pos
  have hi := add_pos hp hr
  unfold next denominator precision
  cases w.reading with
  | none => simp
  | some y =>
    simp only [Option.getD_some, variance, posteriorBelief, posteriorMean, gain,
      innovationVariance, posteriorFamily, posteriorVariance, NNReal.coe_div,
      NNReal.coe_mul, NNReal.coe_add]
    constructor <;> field_simp <;> ring

/-- The unknown mean multiplies no unknown variance. The residual is
evaluated at the reference update, so the bound needs only one trajectory. -/
theorem mean_identity :
    ((next w q).mean - (next w p).mean) * denominator w q =
      decay w * (q.mean - p.mean) + precision w * decay w ^ 2 *
        (variance q - variance p) * (w.reading.getD 0 - (next w p).mean) := by
  have hm : (predictionBelief w.model q).mean - (predictionBelief w.model p).mean =
      decay w * (q.mean - p.mean) := by
    simp only [predictionBelief, ScalarOUParameters.transitionMean, decay]
    ring
  have h := (scaled w p).1
  rw [sub_mul, (scaled w q).1]
  unfold denominator at h ⊢
  simp only [prediction] at h ⊢
  linarith only [h, hm]

theorem variance_identity :
    (variance (next w q) - variance (next w p)) * (denominator w p * denominator w q) =
      decay w ^ 2 * (variance q - variance p) := by
  rw [sub_mul, mul_left_comm, (scaled w q).2,
    ← mul_assoc (variance (next w p)), (scaled w p).2]
  simp only [denominator, prediction]
  ring

structure Radius where
  mean : ℝ
  var : ℝ

def Covers (b : Radius) : Prop :=
  |q.mean - p.mean| ≤ b.mean ∧ |variance q - variance p| ≤ b.var

def propagate (b : Radius) : Radius where
  mean := (decay w * b.mean + precision w * decay w ^ 2 * b.var *
    |w.reading.getD 0 - (next w p).mean|) / floorDen w
  var := decay w ^ 2 * b.var / (denominator w p * floorDen w)

theorem step_cover (b : Radius) (h : Covers p q b) :
    Covers (next w p) (next w q) (propagate w p b) := by
  have hd := decay_pos w
  have hk := precision_nonneg w
  have hf := zero_lt_one.trans_le (floor_one w)
  have hp := den_pos w p
  have hq := den_pos w q
  constructor
  · apply (le_div_iff₀ hf).mpr
    apply (mul_le_mul_of_nonneg_left (den_lower w q) (abs_nonneg _)).trans
    rw [← abs_of_pos hq, ← abs_mul, mean_identity]
    apply (abs_add_le _ _).trans
    simp only [abs_mul, abs_of_pos hd, abs_of_nonneg hk, abs_of_nonneg (sq_nonneg (decay w))]
    exact add_le_add (mul_le_mul_of_nonneg_left h.1 hd.le)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.2 (by positivity))
        (abs_nonneg _))
  · apply (le_div_iff₀ (mul_pos hp hf)).mpr
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (den_lower w q) hp.le) (abs_nonneg _)).trans
    rw [← abs_of_pos (mul_pos hp hq), ← abs_mul, variance_identity, abs_mul,
      abs_of_nonneg (sq_nonneg (decay w))]
    exact mul_le_mul_of_nonneg_left h.2 (sq_nonneg _)

def run (prior : ScalarGaussianBelief) : List Tick → ScalarGaussianBelief
  | [] => prior
  | u :: us => run (next u prior) us

def budget (prior : ScalarGaussianBelief) (b : Radius) : List Tick → Radius
  | [] => b
  | u :: us => budget (next u prior) (propagate u prior b) us

theorem run_cover (b : Radius) (h : Covers p q b) (ws : List Tick) :
    Covers (run p ws) (run q ws) (budget p b ws) := by
  induction ws generalizing p q b with
  | nil => exact h
  | cons u us ih => exact ih _ _ _ (step_cover u p q b h)

/-- Discount by elapsed time, even if some or all readings are missing.
With equal starting variances no bound on the readings is needed. -/
theorem equal_variance (hv : variance p = variance q) (ws : List Tick) :
    variance (run p ws) = variance (run q ws) ∧
    |(run q ws).mean - (run p ws).mean| ≤
      Real.exp (-(ws.map fun u ↦ u.model.dynamics.rate * (u.model.stepDuration : ℝ)).sum) *
        |q.mean - p.mean| := by
  induction ws generalizing p q with
  | nil => simp [run, hv]
  | cons u us ih =>
    have h := variance_identity u p q
    rw [hv, sub_self, mul_zero] at h
    have hv' := (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right
      (mul_pos (den_pos u p) (den_pos u q)).ne')).symm
    have hμ : |(next u q).mean - (next u p).mean| ≤ decay u * |q.mean - p.mean| := by
      have hs := mean_identity u p q
      rw [hv, sub_self, mul_zero, zero_mul, add_zero] at hs
      calc
        _ ≤ _ * denominator u q :=
          le_mul_of_one_le_right (abs_nonneg _) ((floor_one u).trans (den_lower u q))
        _ = _ := by rw [← abs_of_pos (den_pos u q), ← abs_mul, hs, abs_mul,
          abs_of_pos (decay_pos u)]
    obtain ⟨heq, hle⟩ := ih _ _ hv'
    refine ⟨heq, hle.trans ?_⟩
    rw [List.map_cons, List.sum_cons, neg_add, Real.exp_add, mul_comm (Real.exp _) (Real.exp _),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa [decay, ScalarOUParameters.decay] using hμ)
      (Real.exp_pos _).le

/-- Convex interpolation concerns the two scalar parameters. A mixture
of Gaussian probability measures need not be Gaussian. -/
def Segment (m : ScalarGaussianBelief) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ m.mean = (1 - t) * p.mean + t * q.mean ∧
    variance m = (1 - t) * variance p + t * variance q

/-- Update the barycentric weight by the positive normalizing factors.
This works because both posterior parameters share one denominator. -/
theorem next_segment (m : ScalarGaussianBelief) (h : Segment p q m) :
    Segment (next w p) (next w q) (next w m) := by
  obtain ⟨t, ht, ht', hm, hv⟩ := h
  have hv' : variance (predictionBelief w.model m) =
      (1-t) * variance (predictionBelief w.model p) +
        t * variance (predictionBelief w.model q) := by
    simp only [prediction, hv]
    ring
  have hm' : (predictionBelief w.model m).mean =
      (1-t) * (predictionBelief w.model p).mean +
        t * (predictionBelief w.model q).mean := by
    simp only [predictionBelief, ScalarOUParameters.transitionMean, hm]
    ring
  have hd : denominator w m = (1-t) * denominator w p + t * denominator w q := by
    simp only [denominator, hv']
    ring
  let u := t * denominator w q / denominator w m
  have hu : u * denominator w m = t * denominator w q :=
    div_mul_cancel₀ _ (den_pos w m).ne'
  have hc : (1-u) * denominator w m = (1-t) * denominator w p := by
    rw [sub_mul, one_mul, hu]
    linarith only [hd]
  refine ⟨u, div_nonneg (mul_nonneg ht (den_pos w q).le) (den_pos w m).le, ?_, ?_, ?_⟩
  · exact (div_le_iff₀ (den_pos w m)).mpr (by
      rw [one_mul, hd]
      exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr ht') (den_pos w p).le))
  · apply mul_right_cancel₀ (den_pos w m).ne'
    rw [(scaled w m).1, add_mul, mul_right_comm (1-u), hc, mul_right_comm u, hu,
      mul_assoc (1-t), mul_assoc t, mul_comm (denominator w p), mul_comm (denominator w q),
      (scaled w p).1, (scaled w q).1, hv', hm']
    ring
  · apply mul_right_cancel₀ (den_pos w m).ne'
    rw [(scaled w m).2, add_mul, mul_right_comm (1-u), hc, mul_right_comm u, hu,
      mul_assoc (1-t), mul_assoc t, mul_comm (denominator w p), mul_comm (denominator w q),
      (scaled w p).2, (scaled w q).2, hv']

theorem run_segment (m : ScalarGaussianBelief) (h : Segment p q m) (ws : List Tick) :
    Segment (run p ws) (run q ws) (run m ws) := by
  induction ws generalizing p q m with
  | nil => exact h
  | cons u us ih => exact ih _ _ _ (next_segment u p q m h)

variable {A : Type*} (C : FiniteGaussianControlModel A) (a b : A)

def rate (i : A) : ℝ := (C.dynamics i).decay C.duration

def gap : ℝ := quadraticActionRisk C p b - quadraticActionRisk C p a

def curvature : ℝ := rate C b ^ 2 - rate C a ^ 2

def slope : ℝ :=
  2 * (rate C b * (controlledMean C p b - C.target) -
       rate C a * (controlledMean C p a - C.target))

/-- The contrast of the native integrated losses has the same coefficient
on a variance change and a squared mean change. -/
theorem gap_identity :
    gap q C a b - gap p C a b =
      slope p C a b * (q.mean - p.mean) +
      curvature C a b * ((q.mean - p.mean)^2 + (variance q - variance p)) := by
  simp only [gap, quadraticActionRisk_eq_closedForm, controlledVariance, controlledMean,
    NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, slope, curvature, rate,
    ScalarOUParameters.transitionMean, variance]
  ring

def penalty (r : Radius) : ℝ :=
  |slope p C a b| * r.mean + |curvature C a b| * r.var +
    max 0 (-curvature C a b) * r.mean^2

/-- A nonnegative curvature contributes no adverse quadratic mean term. -/
theorem gap_bound (r : Radius) (h : Covers p q r) :
    gap p C a b - penalty p C a b r ≤ gap q C a b := by
  have lin : -(|slope p C a b| * r.mean) ≤ slope p C a b * (q.mean - p.mean) := by
    apply neg_le.mp
    exact (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h.1 (abs_nonneg _))
  have var : -(|curvature C a b| * r.var) ≤
      curvature C a b * (variance q - variance p) := by
    apply neg_le.mp
    exact (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h.2 (abs_nonneg _))
  have quad : -curvature C a b * (q.mean - p.mean)^2 ≤
      max 0 (-curvature C a b) * r.mean^2 :=
    mul_le_mul (le_max_right _ _) (sq_le_sq.mpr (h.1.trans (le_abs_self _)))
      (sq_nonneg _) (le_max_left _ _)
  unfold penalty
  linarith only [gap_identity p q C a b, lin, var, quad]

def Winner : Prop := ∀ i, i ≠ a → 0 < gap p C a i

theorem selected [Fintype A] [Nonempty A] (h : Winner p C a) :
    finiteArgmin (quadraticActionRisk C p) = a := by
  by_contra hne
  exact (not_lt_of_ge (finiteArgmin_le (quadraticActionRisk C p) a)) (sub_pos.mp (h _ hne))

theorem certified (ws : List Tick) (r : Radius) (h : Covers p q r)
    (margin : ∀ i, i ≠ a → penalty (run p ws) C a i (budget p r ws) < gap (run p ws) C a i) :
    Winner (run q ws) C a := by
  intro i hi
  exact (sub_pos.mpr (margin i hi)).trans_le
    (gap_bound _ _ C a i _ (run_cover p q r h ws))

/-- With common control decay the gap is affine in the posterior mean,
even with unrelated centers, diffusion rates and penalties. -/
theorem winner_segment (m : ScalarGaussianBelief) (h : Segment p q m)
    (same : ∀ i, rate C i = rate C a) (hp : Winner p C a) (hq : Winner q C a) :
    Winner m C a := by
  intro i hi
  obtain ⟨t, ht, hu, hm, _⟩ := h
  have hc : curvature C a i = 0 := by rw [curvature, same i, sub_self]
  have hq' := gap_identity p q C a i
  have hm' := gap_identity p m C a i
  rw [hc, zero_mul, add_zero] at hq'
  rw [hc, zero_mul, add_zero, hm] at hm'
  have mix : gap m C a i = (1-t) * gap p C a i + t * gap q C a i := by
    linarith only [hm', congrArg (fun z : ℝ ↦ t * z) hq']
  rw [mix]
  rcases hu.eq_or_lt with h' | h'
  · simpa [h'] using hq i hi
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h') (hp i hi))
      (mul_nonneg ht (hq i hi).le)

def recenter (z : ℝ) : ScalarGaussianBelief := {p with mean := z}

def Inside (m : ScalarGaussianBelief) : Prop :=
  m.mean ∈ Set.Icc p.mean q.mean ∧ variance m ∈ Set.Icc (variance p) (variance q)

theorem interpolate {u v z : ℝ} (h : z ∈ Set.Icc u v) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = (1-t) * u + t * v := by
  rcases (h.1.trans h.2).eq_or_lt with he | hl
  · exact ⟨0, le_rfl, zero_le_one, by linarith [h.1, h.2]⟩
  · have hd := sub_pos.mpr hl
    refine ⟨(z - u) / (v - u), div_nonneg (sub_nonneg.mpr h.1) hd.le,
      (div_le_one hd).mpr (by linarith [h.2]), ?_⟩
    field_simp
    ring

/-- Four strict comparisons suffice for an entire rectangular
uncertainty set of initial mean and variance, including its boundary.
No continuous optimization or enumeration of interior priors is needed. -/
theorem four_corners (ws : List Tick)
    (hm : p.mean ≤ q.mean) (hv : variance p ≤ variance q)
    (same : ∀ i, rate C i = rate C a) :
    (∀ m, Inside p q m → Winner (run m ws) C a) ↔
      Winner (run p ws) C a ∧ Winner (run (recenter p q.mean) ws) C a ∧
      Winner (run (recenter q p.mean) ws) C a ∧ Winner (run q ws) C a := by
  constructor
  · intro h
    exact ⟨h _ ⟨⟨le_rfl, hm⟩, le_rfl, hv⟩, h _ ⟨⟨hm, le_rfl⟩, le_rfl, hv⟩,
      h _ ⟨⟨le_rfl, hm⟩, hv, le_rfl⟩, h _ ⟨⟨hm, le_rfl⟩, hv, le_rfl⟩⟩
  · rintro ⟨h00, h10, h01, h11⟩ m h
    obtain ⟨s, hs, hs', hmean⟩ := interpolate h.1
    obtain ⟨t, ht, ht', hvar⟩ := interpolate h.2
    have lo : Segment p (recenter p q.mean) (recenter p m.mean) :=
      ⟨s, hs, hs', hmean, by change variance p = (1-s) * variance p + s * variance p; ring⟩
    have hi : Segment (recenter q p.mean) q (recenter q m.mean) :=
      ⟨s, hs, hs', hmean, by change variance q = (1-s) * variance q + s * variance q; ring⟩
    have both : Segment (recenter p m.mean) (recenter q m.mean) m :=
      ⟨t, ht, ht', by simp only [recenter]; ring, hvar⟩
    exact winner_segment _ _ C a _ (run_segment _ _ _ both ws) same
      (winner_segment _ _ C a _ (run_segment _ _ _ lo ws) same h00 h10)
      (winner_segment _ _ C a _ (run_segment _ _ _ hi ws) same h01 h11)

end

end FilterActions.GaussianActions
