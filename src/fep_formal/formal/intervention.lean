module
public import FepSketches.controlled_markov
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-!
# Intervention, saturation and delayed nonlinear feedback

The gate probability and the response amplitude are separate parameters.
Only weights in [0,1] denote experiments. Derivatives use the real extension
of the posterior ratio on its open nonzero-evidence domain.
-/
namespace FEP.Intervention

open FEP.ControlledMarkov Finset Filter Topology

noncomputable section

def mix (a b w : ℝ) : ℝ := (1-w)*a + w*b

theorem mix_deriv (a b w : ℝ) : HasDerivAt (mix a b) (b-a) w := by
  have h := (((hasDerivAt_const w (1:ℝ)).sub (hasDerivAt_id' w)).mul_const a).add
    ((hasDerivAt_id' w).mul_const b)
  convert h using 1
  · rfl
  ring

/-- Joint masses j,k and marginal evidence u,v at the endpoints. -/
def ratio (j k u v w : ℝ) : ℝ := mix j k w / mix u v w

def slope (j k u v w : ℝ) : ℝ := (k*u-j*v) / (mix u v w)^2

theorem ratio_deriv (j k u v w : ℝ) (h : mix u v w ≠ 0) :
    HasDerivAt (ratio j k u v) (slope j k u v w) w := by
  have hd := (mix_deriv j k w).fun_div (mix_deriv u v w) h
  convert hd using 1
  · rfl
  unfold slope mix
  ring

theorem slope_deriv (j k u v w : ℝ) (h : mix u v w ≠ 0) :
    HasDerivAt (slope j k u v)
      (-2*(v-u)*(k*u-j*v)/(mix u v w)^3) w := by
  have hd := (hasDerivAt_const w (k*u-j*v)).fun_div
    ((mix_deriv u v w).pow 2) (pow_ne_zero _ h)
  convert hd using 1
  · rfl
  norm_num [Pi.pow_apply]
  field_simp

/-- Exact error beyond the price-taking (or passive) linear response. -/
theorem ratio_remainder (j k u v w : ℝ) (hu : u ≠ 0) (h : mix u v w ≠ 0) :
    ratio j k u v w - j/u - w*slope j k u v 0 =
      -w^2*(v-u)*(k*u-j*v)/(u^2*mix u v w) := by
  have h0 : mix u v 0 = u := by simp [mix]
  rw [ratio, slope, h0]
  field_simp
  unfold mix
  ring

variable {X A O : Type*} [Fintype X] [Fintype A] [Fintype O]

theorem ratio_is_posterior (p : FiniteLaw X) (b : FiniteKernel X X)
    (d : ControlledKernel X A) (e : FiniteKernel X O) (a : A) (o : O)
    (w : ℝ) (l : 0 ≤ w) (h : w ≤ 1)
    (hm : 0 < actionEvidence p (authority b d w l h) e a o) (x : X) :
    actionBeliefUpdate p (authority b d w l h) e a o hm x =
    ratio (b.predictive p x * e x o) (actionPrediction p d a x * e x o)
      (e.predictive (b.predictive p) o) (actionEvidence p d e a o) w := by
  change actionPrediction p (authority b d w l h) a x * e x o /
      actionEvidence p (authority b d w l h) e a o = _
  rw [authority_prediction, authority_evidence]
  unfold ratio mix
  ring

/-- A separating event that is impossible under autonomy can give a
constant posterior for all positive gate probabilities, down to the limit. -/
theorem rare_branch (k v w : ℝ) (hw : 0 < w) :
    ratio 0 k 0 v w = k / v := by
  simp only [ratio, mix, mul_zero, zero_add]
  exact mul_div_mul_left _ _ hw.ne'

theorem prediction_contrast (p : FiniteLaw X) (b : FiniteKernel X X)
    (d : ControlledKernel X A) (a c : A) (x : X)
    (w : ℝ) (l : 0 ≤ w) (h : w ≤ 1) :
    actionPrediction p (authority b d w l h) a x -
      actionPrediction p (authority b d w l h) c x =
      w * (actionPrediction p d a x - actionPrediction p d c x) := by
  rw [authority_prediction, authority_prediction]
  ring

/-- Under partial authority, passive leakage can obstruct sure reachability
even when a successful command hits the target with certainty. -/
theorem sure_target_iff (p : FiniteLaw X) (b : FiniteKernel X X)
    (d : ControlledKernel X A) (a : A) (x : X) (w : ℝ) (l : 0 ≤ w) (h : w ≤ 1)
    (hb : b.predictive p x < 1) :
    actionPrediction p (authority b d w l h) a x = 1 ↔
      w = 1 ∧ actionPrediction p d a x = 1 := by
  rw [authority_prediction]
  by_cases hw : w = 1
  · simp [hw]
  · have ht := mul_lt_mul_of_pos_left hb (sub_pos.mpr (lt_of_le_of_ne h hw))
    have hu := mul_le_mul_of_nonneg_left ((actionPrediction p d a).mass_le_one x) l
    exact iff_of_false (by linarith) (fun H => hw H.1)

/-- A universally effective reset command realizes any target distribution
by randomizing the target, regardless of the initial state. -/
def reset : ControlledKernel X X := fun target =>
  { mass := fun _ y => by classical exact if target = y then 1 else 0
    nonneg := by classical intro x y; split <;> simp
    sum_one := by classical intro x; simp }

theorem randomized_reset (p q : FiniteLaw X) (b : FiniteKernel X X)
    (x : X) (w : ℝ) (l : 0 ≤ w) (h : w ≤ 1) :
    (∑ a, q a * actionPrediction p (authority b reset w l h) a x) =
      mix (b.predictive p x) (q x) w := by
  classical
  have he (a : X) : actionPrediction p reset a x = if a = x then 1 else 0 := by
    unfold actionPrediction
    rw [FiniteKernel.predictive_mass]
    change (∑ y, p y * (if a = x then (1:ℝ) else 0)) = _
    rw [← sum_mul, p.sum_one, one_mul]
  simp_rw [authority_prediction, he, mul_add]
  rw [sum_add_distrib, ← sum_mul, q.sum_one]
  simp [mix, mul_ite, mul_comm]

/-- Backward evaluation of a list of state-dependent, gated responses.
A state may be a continuous jet or include a queue and account inventory. -/
structure Gate (S : Type*) where
  passive : S → S
  driven : S → S
  w : ℝ
  lo : 0 ≤ w
  hi : w ≤ 1

variable {S : Type*}

def rollout (f : S → ℝ) : List (Gate S) → S → ℝ
  | [], x => f x
  | g :: gs, x => mix (rollout f gs (g.passive x)) (rollout f gs (g.driven x)) g.w

/-- Concatenation is backward composition of value functions. -/
theorem rollout_append (f : S → ℝ) (gs hs : List (Gate S)) :
    rollout f (gs ++ hs) = rollout (rollout f hs) gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    funext x
    rw [List.cons_append, rollout, ih]
    rfl

/-- The single-gate value is the expectation under the existing
controlled kernel when both state updates are deterministic. -/
theorem gate_kernel [DecidableEq X] (g : Gate X) (f : X → ℝ) (x : X) :
    rollout f [g] x =
      ∑ y, authority (FiniteKernel.deterministic g.passive)
        (fun _ : Unit => FiniteKernel.deterministic g.driven) g.w g.lo g.hi () x y * f y := by
  simp only [rollout, mix, authority, FiniteKernel.deterministic, add_mul, sum_add_distrib,
    mul_assoc, ← mul_sum]
  simp [ite_mul]

def freeRun : List (Gate S) → S → S
  | [], x => x
  | g :: gs, x => freeRun gs (g.passive x)

def noEffect (gs : List (Gate S)) : ℝ := (gs.map (fun g => 1-g.w)).prod

theorem rollout_unit (f : S → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (gs : List (Gate S)) (x : S) : rollout f gs x ∈ Set.Icc (0:ℝ) 1 := by
  induction gs generalizing x with
  | nil => exact hf x
  | cons g gs ih =>
    obtain ⟨hl, hu⟩ := ih (g.passive x)
    obtain ⟨hl', hu'⟩ := ih (g.driven x)
    have hg := sub_nonneg.mpr g.hi
    rw [rollout, mix]
    exact ⟨add_nonneg (mul_nonneg hg hl) (mul_nonneg g.lo hl'),
      by linarith [mul_le_mul_of_nonneg_left hu hg, mul_le_mul_of_nonneg_left hu' g.lo]⟩

/-- Finite-horizon coupling bound, uniform in nonlinear responses. -/
theorem rollout_bound (f : S → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (gs : List (Gate S)) (x : S) :
    |rollout f gs x - f (freeRun gs x)| ≤ 1 - noEffect gs := by
  induction gs generalizing x with
  | nil => simp [freeRun, rollout, noEffect]
  | cons g gs ih =>
    have hu := rollout_unit f hf gs (g.driven x)
    have hv := hf (freeRun gs (g.passive x))
    have hd : |rollout f gs (g.driven x) - f (freeRun gs (g.passive x))| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
    have hg := sub_nonneg.mpr g.hi
    have ha (a b c : ℝ) : mix a b g.w - c = (1-g.w)*(a-c) + g.w*(b-c) := by
      unfold mix
      ring
    have hn : noEffect (g::gs) = (1-g.w)*noEffect gs := rfl
    rw [rollout, freeRun, ha, hn]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hg, abs_of_nonneg g.lo]
    linarith [mul_le_mul_of_nonneg_left (ih (g.passive x)) hg,
      mul_le_mul_of_nonneg_left hd g.lo]

/-- Success resets a Boolean latch forever. This attains the coupling
bound and witnesses nonuniformity in the horizon at weak authority. -/
def latch (w : ℝ) (l : 0 ≤ w) (h : w ≤ 1) : Gate Bool :=
  ⟨id, fun _ => true, w, l, h⟩

theorem latch_probability (w : ℝ) (l : 0 ≤ w) (h : w ≤ 1) (n : ℕ) (x : Bool) :
    rollout (fun y => if y then 1 else 0) (List.replicate n (latch w l h)) x =
      if x then 1 else 1-(1-w)^n := by
  induction n generalizing x with
  | zero => cases x <;> simp [rollout]
  | succ n ih =>
    rw [List.replicate_succ, rollout, ih, ih]
    cases x <;> simp [mix, latch, pow_succ]
    ring

theorem eventual_capture (w : ℝ) (l : 0 < w) (h : w ≤ 1) :
    Tendsto (fun n => rollout (fun y => if y then 1 else 0)
      (List.replicate n (latch w l.le h)) false) atTop (𝓝 1) := by
  simp only [latch_probability, Bool.false_eq_true, ↓reduceIte]
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
    (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr h) (by linarith : 1-w < 1))

/-- The finite-horizon success polynomial tends to zero at zero
authority. At any fixed positive authority the long-run limit is one. -/
theorem fixed_horizon_weak (n : ℕ) :
    Tendsto (fun w : ℝ => 1-(1-w)^n) (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous (fun w : ℝ => 1-(1-w)^n) := by fun_prop
  simpa using (h.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto

/-- Clipping of any signed input to a symmetric saturation interval. -/
def clip (B x : ℝ) : ℝ := min (max x (-B)) B

theorem clip_nonexpansive (B x y : ℝ) :
    |clip B x - clip B y| ≤ |x - y| :=
  (abs_min_sub_min_le_max _ B _ B).trans
    (max_le (abs_max_sub_max_le_abs x y (-B)) (by simp [abs_nonneg]))

/-- Nonlinear controller with simultaneous present and stale inputs. -/
def feedback (B a b x z : ℝ) : ℝ := clip B (a*x + b*z)

theorem feedback_gain (B a b x y u v : ℝ) :
    |feedback B a b x u - feedback B a b y v| ≤
      (|a|+|b|) * max |x-y| |u-v| := by
  apply (clip_nonexpansive B _ _).trans
  rw [show a*x + b*u - (a*y + b*v) = a*(x-y)+b*(u-v) by ring, add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))

/-- Robust incremental stability for time-varying delay up to d steps.
The two trajectories use the same feedback and schedule. A bounded
difference between disturbances leaves a nonzero error floor R. -/
theorem delayed_envelope (F : ℝ → ℝ → ℝ) (x y u v : ℕ → ℝ)
    (τ : ℕ → ℕ) (d : ℕ) (ρ L R : ℝ)
    (hr : 0 ≤ ρ) (hr' : ρ < 1) (hL : 0 ≤ L)
    (ht : ∀ n, τ n ≤ n ∧ n ≤ τ n + d)
    (hg : ∀ a b c e, |F a c - F b e| ≤ ρ^(d+1) * max |a-b| |c-e|)
    (hu : ∀ n, |u n - v n| ≤ (1-ρ^(d+1))*R)
    (hx : ∀ n, x (n+1) = F (x n) (x (τ n)) + u n)
    (hy : ∀ n, y (n+1) = F (y n) (y (τ n)) + v n)
    (hi : |x 0-y 0| ≤ L+R) (n : ℕ) : |x n - y n| ≤ ρ^n*L + R := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa using hi
    | succ n =>
      obtain ⟨ha,hb⟩ := ht n
      have bound (i : ℕ) (hin : i ≤ n) (hdi : n ≤ i+d) :
          ρ^(d+1) * |x i - y i| ≤ ρ^(n+1)*L + ρ^(d+1)*R := by
        apply (mul_le_mul_of_nonneg_left (ih i (Nat.lt_succ_of_le hin))
          (pow_nonneg hr (d+1))).trans
        rw [mul_add, ← mul_assoc, ← pow_add]
        exact add_le_add (mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hr hr'.le (by omega)) hL) le_rfl
      rw [hx, hy, add_sub_add_comm]
      apply (abs_add_le _ _).trans
      have hF := hg (x n) (y n) (x (τ n)) (y (τ n))
      rw [mul_max_of_nonneg _ _ (pow_nonneg hr (d+1))] at hF
      have ht' := hF.trans (max_le (bound n le_rfl (Nat.le_add_right _ _)) (bound _ ha hb))
      linarith [hu n]

end

end FEP.Intervention
