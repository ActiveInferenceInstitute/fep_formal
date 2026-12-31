module
public import FepSketches.compositions.average_control

@[expose] public section

/-!
# Potentials for report-driven control

Add the current potential and subtract the expected next potential.
For any deterministic policy on full histories the change in total cost
is the initial potential less its expected terminal value. Bounded
potentials preserve average costs uniformly over policies and states.

The discounted variant weights the next potential by the same discount
as the future cost. Its effect on the limiting value is the full initial
potential. Neither identity assumes that the stage cost is bounded.
-/

namespace FEPComposed.PotentialControl

open FEP FEPComposed.AverageControl FEPComposed.DiscountedControl
open Finset (sum_add_distrib sum_sub_distrib sum_mul mul_sum)
open Filter
open scoped Topology

noncomputable section

variable {B U Y : Type*} [Fintype Y] (M : Model B U Y) (v : B → ℝ)

def adjust : Model B U Y :=
  {M with stage := fun b a ↦ M.stage b a + v b - expect M v b a}

theorem step_eq (h : B → ℝ) (b : B) (a : U) :
    step (adjust M v) (h + v) b a = step M h b a + v b := by
  simp only [step, adjust, expect, Pi.add_apply, mul_add, sum_add_distrib]
  ring

theorem gap_eq (g : ℝ) (h : B → ℝ) (b : B) (a : U) :
    gap (adjust M v) g (h + v) b a = gap M g h b a := by
  rw [gap, step_eq, Pi.add_apply, gap]
  ring

theorem minimizer_iff (h : B → ℝ) (b : B) (a : U) :
    (∀ u, step (adjust M v) (h + v) b a ≤ step (adjust M v) (h + v) b u) ↔
      ∀ u, step M h b a ≤ step M h b u := by
  simp only [step_eq, add_le_add_iff_right]

variable {C : ℝ} (hv : ∀ b, |v b| ≤ C)

include hv in
theorem transfer {g : ℝ} {h : B → ℝ} {f : B → U} (S : Solution M g h f) :
    Solution (adjust M v) g (h + v) f := by
  obtain ⟨D,hD⟩ := S.bounded
  refine ⟨⟨D + C, fun b ↦ ?_⟩, fun b a ↦ ?_, fun b ↦ ?_⟩
  · exact (abs_add_le _ _).trans (add_le_add (hD b) (hv b))
  · rw [step_eq, Pi.add_apply, ← add_assoc]
    exact add_le_add_left (S.optimal b a) _
  rw [step_eq, S.achieves, Pi.add_apply, add_assoc]

include hv in
theorem restore {g : ℝ} {h : B → ℝ} {f : B → U} (S : Solution (adjust M v) g h f) :
    Solution M g (h - v) f := by
  obtain ⟨D,hD⟩ := S.bounded
  have he (b : B) (a : U) : step (adjust M v) h b a = step M (h - v) b a + v b := by
    simpa only [sub_add_cancel] using step_eq M v (h-v) b a
  refine ⟨⟨D + C, fun b ↦ ?_⟩, fun b a ↦ ?_, fun b ↦ ?_⟩
  · exact (abs_sub _ _).trans (add_le_add (hD b) (hv b))
  · rw [Pi.sub_apply]
    linarith only [he b a, S.optimal b a]
  rw [Pi.sub_apply]
  linarith only [he b (f b), S.achieves b]

include hv in
theorem solution_iff (g : ℝ) (h : B → ℝ) (f : B → U) :
    Solution (adjust M v) g (h + v) f ↔ Solution M g h f := by
  refine ⟨fun S ↦ ?_, transfer M v hv⟩
  simpa only [add_sub_cancel_right] using restore M v hv S

/-- Use the matching terminal potential to get an exact identity at
every finite horizon, for every initial history. -/
theorem bill_eq (π : Policy B U Y) (h : B → ℝ) (n : ℕ)
    (xs : List (B × U × Y)) (b : B) :
    bill (adjust M v) (adjust M v).stage π (h + v) n xs b =
      bill M M.stage π h n xs b + v b := by
  induction n generalizing xs b with
  | zero => rfl
  | succ n ih =>
    rw [bill, bill]
    simp only [ih]
    simp only [adjust, expect, mul_add, sum_add_distrib]
    ring

/-- A zero stage cost isolates the expected terminal potential. -/
theorem terminal_eq (π : Policy B U Y) (h : B → ℝ) (n : ℕ)
    (xs : List (B × U × Y)) (b : B) :
    bill (adjust M v) (adjust M v).stage π h n xs b =
      bill M M.stage π h n xs b + v b - bill M 0 π v n xs b := by
  induction n generalizing xs b with
  | zero => simp only [bill, add_sub_cancel_right]
  | succ n ih =>
    rw [bill, bill, bill]
    simp only [ih]
    simp only [adjust, expect, Pi.zero_apply, mul_sub, mul_add,
      sum_add_distrib, sum_sub_distrib]
    ring

theorem total_eq (π : Policy B U Y) (n : ℕ) (b : B) :
    total (adjust M v) π n b = total M π n b + v b - bill M 0 π v n [] b :=
  terminal_eq M v π 0 n [] b

/-- An interval bound can be tighter than a symmetric absolute bound. -/
theorem terminal_bounds {L R : ℝ} (hr : ∀ b, v b ∈ Set.Icc L R)
    (π : Policy B U Y) (n : ℕ) (xs : List (B × U × Y)) (b : B) :
    bill M 0 π v n xs b ∈ Set.Icc L R := by
  have h₁ := bill_mono M 0 0 π (fun _ ↦ L) v (fun _ _ ↦ le_rfl) (fun c ↦ (hr c).1) n xs b
  have h₂ := bill_mono M 0 0 π v (fun _ ↦ R) (fun _ _ ↦ le_rfl) (fun c ↦ (hr c).2) n xs b
  rw [bill_shift, bill_zero, zero_add] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem total_bounds {L R : ℝ} (hr : ∀ b, v b ∈ Set.Icc L R)
    (π : Policy B U Y) (n : ℕ) (b : B) :
    total M π n b + v b - R ≤ total (adjust M v) π n b ∧
      total (adjust M v) π n b ≤ total M π n b + v b - L := by
  obtain ⟨hl,hu⟩ := terminal_bounds M v hr π n [] b
  rw [total_eq]
  exact ⟨sub_le_sub_left hu _, sub_le_sub_left hl _⟩

theorem total_span {L R : ℝ} (hr : ∀ b, v b ∈ Set.Icc L R)
    (π : Policy B U Y) (n : ℕ) (b : B) :
    |total (adjust M v) π n b - total M π n b| ≤ R-L := by
  obtain ⟨hl,hu⟩ := total_bounds M v hr π n b
  rw [abs_le]
  constructor <;> linarith only [hl,hu,(hr b).1,(hr b).2]

theorem average_span {L R : ℝ} (hr : ∀ b, v b ∈ Set.Icc L R)
    (π : Policy B U Y) (n : ℕ) (b : B) :
    |average (adjust M v) π b n - average M π b n| ≤ (R-L)/n := by
  rw [average, average, ← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  exact div_le_div_of_nonneg_right (total_span M v hr π n b) (Nat.cast_nonneg _)

/-- Two policies share the initial potential. The regret bound pays
only one copy of the range width. -/
theorem regret_span {L R : ℝ} (hr : ∀ b, v b ∈ Set.Icc L R)
    (π τ : Policy B U Y) (n : ℕ) (b : B) :
    |(total (adjust M v) π n b - total (adjust M v) τ n b) -
      (total M π n b - total M τ n b)| ≤ R-L := by
  obtain ⟨hp,hq⟩ := total_bounds M v hr π n b
  obtain ⟨ht,hu⟩ := total_bounds M v hr τ n b
  rw [abs_le]
  constructor <;> linarith only [hp,hq,ht,hu]

include hv in
theorem average_bound (π : Policy B U Y) (n : ℕ) (b : B) :
    |average (adjust M v) π b n - average M π b n| ≤ (2*C)/n := by
  rw [two_mul, ← sub_neg_eq_add]
  exact average_span M v (fun x ↦ abs_le.mp (hv x)) π n b

include hv in
theorem average_uniform (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (π : Policy B U Y) (b : B),
      |average (adjust M v) π b n - average M π b n| < ε := by
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (2*C)).eventually
    (gt_mem_nhds hε)] with n hn
  exact fun π b ↦ (average_bound M v hv π n b).trans_lt hn

include hv in
theorem average_delta (π : ℕ → Policy B U Y) (b : ℕ → B) :
    Tendsto (fun n ↦ average (adjust M v) (π n) (b n) n - average M (π n) (b n) n)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [average_uniform M v hv ε hε] with n hn
  simpa only [Real.dist_eq, sub_zero] using hn (π n) (b n)

include hv in
/-- The policy and the initial state may both vary with the horizon. -/
theorem varying_iff (π : ℕ → Policy B U Y) (b : ℕ → B) (g : ℝ) :
    Tendsto (fun n ↦ average (adjust M v) (π n) (b n) n) atTop (𝓝 g) ↔
      Tendsto (fun n ↦ average M (π n) (b n) n) atTop (𝓝 g) := by
  have ht := average_delta M v hv π b
  constructor
  · exact fun h ↦ by simpa only [sub_zero,sub_sub_cancel] using h.sub ht
  exact fun h ↦ by simpa only [zero_add,sub_add_cancel] using ht.add h

include hv in
theorem average_iff (π : Policy B U Y) (b : B) (g : ℝ) :
    Tendsto (average (adjust M v) π b) atTop (𝓝 g) ↔
      Tendsto (average M π b) atTop (𝓝 g) :=
  varying_iff M v hv (fun _ ↦ π) (fun _ ↦ b) g

include hv in
/-- This uniform comparison also covers competing policies for which
the sequence of average costs fails to converge. -/
theorem history_iff (b : B) (g : ℝ) :
    (∀ r < g, ∀ᶠ n : ℕ in atTop, ∀ π, r < average (adjust M v) π b n) ↔
      ∀ r < g, ∀ᶠ n : ℕ in atTop, ∀ π, r < average M π b n := by
  constructor
  · intro h r hr
    obtain ⟨s,hs,ht⟩ := exists_between hr
    filter_upwards [h s ht, average_uniform M v hv _ (sub_pos.mpr hs)] with n hn he
    intro π
    linarith only [hn π,(abs_lt.mp (he π b)).2]
  intro h r hr
  obtain ⟨s,hs,ht⟩ := exists_between hr
  filter_upwards [h s ht, average_uniform M v hv _ (sub_pos.mpr hs)] with n hn he
  intro π
  linarith only [hn π,(abs_lt.mp (he π b)).1]

/-- In a discounted objective the expectation uses the model discount. -/
def discounted : Model B U Y :=
  {M with stage := fun b a ↦ M.stage b a + v b - M.discount * expect M v b a}

theorem backup_eq (b : B) (a : U) (k : Y → ℝ) :
    backup (discounted M v) b a (fun y ↦ k y + v (M.update b a y)) =
      backup M b a k + v b := by
  simp only [backup, discounted, expect, mul_add, sum_add_distrib]
  ring

theorem Q_eq (h : B → ℝ) (b : B) (a : U) :
    Q (discounted M v) (h + v) b a = Q M h b a + v b :=
  backup_eq M v b a (fun y ↦ h (M.update b a y))

theorem attained (H : Attained M) : Attained (discounted M v) := by
  intro h b
  obtain ⟨a,ha⟩ := H (h-v) b
  refine ⟨a,fun u ↦ ?_⟩
  rw [← sub_add_cancel h v, Q_eq, Q_eq]
  exact add_le_add_left (ha u) _

/-- Ties may be broken differently. The minimizing sets coincide. -/
theorem discounted_minimizer_iff (h : B → ℝ) (b : B) (a : U) :
    (∀ u, Q (discounted M v) (h + v) b a ≤ Q (discounted M v) (h + v) b u) ↔
      ∀ u, Q M h b a ≤ Q M h b u := by
  simp only [Q_eq, add_le_add_iff_right]

theorem bellman_eq (H : Attained M) (K : Attained (discounted M v)) (h : B → ℝ) :
    bellman (discounted M v) K (h + v) = bellman M H h + v := by
  funext b
  rw [Pi.add_apply]
  apply le_antisymm
  · apply (bellman_le _ K _ b (select M H h b)).trans
    rw [Q_eq]
    exact le_rfl
  conv => rhs; unfold bellman
  rw [Q_eq]
  exact add_le_add_left (bellman_le _ H _ _ _) _

theorem iterate_eq (H : Attained M) (K : Attained (discounted M v)) (h : B → ℝ) (n : ℕ) :
    (bellman (discounted M v) K)^[n] (h + v) = (bellman M H)^[n] h + v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, bellman_eq, Function.iterate_succ_apply']

theorem optimalValue_eq [Fintype B] (H : Attained M) (K : Attained (discounted M v)) :
    optimalValue (discounted M v) K = optimalValue M H + v := by
  symm
  apply DiscountedControl.unique
  rw [bellman_eq _ _ H, fixed]

theorem optimal_action_iff [Fintype B] (H : Attained M) (K : Attained (discounted M v))
    (b : B) (a : U) :
    Q (discounted M v) (optimalValue (discounted M v) K) b a =
        optimalValue (discounted M v) K b ↔
      Q M (optimalValue M H) b a = optimalValue M H b := by
  rw [optimalValue_eq _ _ H, Q_eq, Pi.add_apply, add_left_inj]

theorem rollout_eq (π : Policy B U Y) (h : B → ℝ) (n : ℕ)
    (xs : List (B × U × Y)) (b : B) :
    rollout (discounted M v) π (h + v) n xs b = rollout M π h n xs b + v b := by
  induction n generalizing xs b with
  | zero => rfl
  | succ n ih =>
    rw [rollout, rollout]
    simp only [ih]
    exact backup_eq M v b (π xs b)
      (fun y ↦ rollout M π h n (xs ++ [(b,π xs b,y)]) (M.update b (π xs b) y))

/-- The terminal expectation is under the unchanged report law.
Discounting multiplies it by exactly the horizon power. -/
theorem rollout_terminal (π : Policy B U Y) (h : B → ℝ) (n : ℕ)
    (xs : List (B × U × Y)) (b : B) :
    rollout (discounted M v) π h n xs b = rollout M π h n xs b + v b -
      M.discount^n * bill M 0 π v n xs b := by
  induction n generalizing xs b with
  | zero => simp only [rollout, bill, pow_zero, one_mul, add_sub_cancel_right]
  | succ n ih =>
    rw [rollout, rollout, bill]
    simp only [ih]
    simp only [discounted, backup, expect, Pi.zero_apply, zero_add, mul_sub, mul_add,
      sum_add_distrib, sum_sub_distrib, pow_succ']
    simp_rw [mul_left_comm (M.observation b (π xs b) _) (M.discount ^ n), ← mul_sum]
    ring

include hv in
theorem rollout_bound (π : Policy B U Y) (h : B → ℝ) (n : ℕ)
    (xs : List (B × U × Y)) (b : B) :
    |rollout (discounted M v) π h n xs b - (rollout M π h n xs b + v b)| ≤
      M.discount^n * C := by
  rw [rollout_terminal, sub_right_comm, sub_self, zero_sub, abs_neg, abs_mul,
    abs_of_nonneg (pow_nonneg M.nonneg n)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg M.nonneg _)
  exact abs_le.mpr (terminal_bounds M v (fun x ↦ abs_le.mp (hv x)) π n xs b)

include hv in
theorem rollout_delta (π : Policy B U Y) (h : B → ℝ) (xs : List (B × U × Y)) (b : B) :
    Tendsto (fun n ↦ rollout (discounted M v) π h n xs b - rollout M π h n xs b)
      atTop (𝓝 (v b)) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one M.nonneg M.lt_one).mul_const C
  rw [zero_mul] at ht
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) ht
  rw [Real.dist_eq, sub_sub]
  exact rollout_bound M v hv π h n xs b

include hv in
theorem rollout_iff (π : Policy B U Y) (h : B → ℝ) (xs : List (B × U × Y)) (b : B) (g : ℝ) :
    Tendsto (fun n ↦ rollout (discounted M v) π h n xs b) atTop (𝓝 (g + v b)) ↔
      Tendsto (fun n ↦ rollout M π h n xs b) atTop (𝓝 g) := by
  have ht := rollout_delta M v hv π h xs b
  constructor
  · exact fun hg ↦ by simpa only [add_sub_cancel_right, sub_sub_cancel] using hg.sub ht
  intro hg
  simpa only [sub_add_cancel, add_comm (v b) g] using ht.add hg

end

end FEPComposed.PotentialControl
