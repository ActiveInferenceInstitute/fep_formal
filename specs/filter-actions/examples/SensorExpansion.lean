import FepSketches.composed

/-!
# Uniform vanishing-discount expansion of the binary sensor value

The discounted and average objectives share the square-root feedback.
The expected potential after that action is 3/20 of its current value.
This gives uniform estimates after subtracting the divergent gain term.
-/

namespace FilterActions.SensorExpansion

open FEP FEPComposed.BeliefControl FEPComposed.NonlinearSensor
open FEPComposed.NonlinearAverage FEPComposed.NonlinearFeedback
open FEPComposed.SensorLimit FEPComposed.AverageControl
open Filter
open Finset (sum_le_sum sum_mul sum_sub_distrib sum_congr mul_sum)
open scoped Topology

noncomputable section

def P (v : State → ℝ) (b : State) : ℝ := expect plant v b (myopic b)

theorem P_mono {v w : State → ℝ} (h : ∀ b, v b ≤ w b) (b : State) : P v b ≤ P w b := by
  unfold P expect
  exact sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (h _) ((plant.observation b (myopic b)).nonneg y)

theorem P_const (r : ℝ) (b : State) : P (fun _ ↦ r) b = r := by
  unfold P expect
  rw [← sum_mul, FiniteLaw.sum_one, one_mul]

theorem P_sub (v w : State → ℝ) (b : State) :
    P (fun s ↦ v s - w s) b = P v b - P w b := by
  simp only [P, expect, mul_sub, sum_sub_distrib]

theorem P_scale (r : ℝ) (v : State → ℝ) (b : State) :
    P (fun s ↦ r * v s) b = r * P v b := by
  rw [P, P, expect, expect, mul_sum]
  exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem P_potential (b : State) : P potential b = 3 / 20 * potential b := by
  change P (fun s ↦ 4 / 85 * band s) b = 3 / 20 * potential b
  rw [P_scale, P, band_decay, potential]
  ring

theorem continuous_potential : Continuous potential := by
  change Continuous (fun b : State ↦ 4 / 85 * max 0 (|b.val true - 1 / 2| - 1 / 4))
  have ht : Continuous (fun b : State ↦ b.val true) := FEPComposed.BeliefPOMDP.continuous_mass true
  have hb := (ht.sub (continuous_const (y := (1 / 2 : ℝ)))).abs.sub
    (continuous_const (y := (1 / 4 : ℝ)))
  exact (continuous_const (y := (4 / 85 : ℝ))).mul ((continuous_const (y := (0:ℝ))).max hb)

variable {d : ℝ} (hd : 0 ≤ d) (hl : d < 1)

include hd hl in
theorem comparison (v : State → ℝ) (hv : Continuous v)
    (h : ∀ b, v b ≤ d * P v b) (b : State) : v b ≤ 0 := by
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hv.continuousOn
  have he : P v x ≤ v x :=
    (P_mono (w := fun _ ↦ v x) (fun y ↦ hx (Set.mem_univ y)) x).trans_eq (P_const _ _)
  have hj := (h x).trans (mul_le_mul_of_nonneg_left he hd)
  apply (hx (Set.mem_univ b)).trans
  by_contra! hn
  exact (not_lt_of_ge hj) (mul_lt_of_lt_one_left hn hl)

include hd hl in
/-- If v is bounded above by c times the potential, the expected discounted
sum starting one transition later costs at most 3c/17 times the potential. -/
theorem barrier {v : State → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hv : ∀ b, 0 ≤ v b ∧ v b ≤ c * potential b)
    (w : C(State, ℝ)) (hw : ∀ b, w b = P v b + d * P w b) (b : State) :
    0 ≤ w b ∧ w b ≤ c * (3 / 17) * potential b := by
  constructor
  · have ht (x : State) : 0 - w x ≤ d * P (fun y ↦ 0 - w y) x := by
      have hz := P_mono (v := fun _ ↦ 0) (w := v) (fun y ↦ (hv y).1) x
      rw [P_const] at hz
      rw [P_sub _ _ x, P_const]
      linarith only [hw x, hz]
    exact sub_nonpos.mp (comparison hd hl _ (continuous_const.sub w.continuous) ht b)
  · have ht (x : State) :
        w x - c * (3 / 17) * potential x ≤
          d * P (fun y ↦ w y - c * (3 / 17) * potential y) x := by
      have hh := P_mono (v := v) (w := fun y ↦ c * potential y) (fun y ↦ (hv y).2) x
      rw [P_scale, P_potential] at hh
      rw [P_sub _ _ x, P_scale, P_potential]
      have hp := (potential_bounds x).1
      have hq := mul_le_mul_of_nonneg_right hl.le (mul_nonneg hc hp)
      linarith only [hw x, hh, hq]
    exact sub_nonpos.mp (comparison hd hl _
      (w.continuous.sub (continuous_const.mul continuous_potential)) ht b)

def shifted (d : ℝ) (hd : 0 ≤ d) (hl : d < 1) : C(State, ℝ) :=
  cost (system d hd hl) - ContinuousMap.const State (gain / (1 - d))

theorem shifted_equation (b : State) :
    shifted d hd hl b = plant.stage b (myopic b) - gain + d * P (shifted d hd hl) b := by
  have he := FEPComposed.BeliefControl.attained (system d hd hl) b
  rw [stationary_feedback, score_eq] at he
  let v := cost (system d hd hl)
  change v b = plant.stage b (myopic b) + d * P v b at he
  let g := gain / (1 - d)
  change v b - g = plant.stage b (myopic b) - gain + d * P (fun y ↦ v y - g) b
  rw [P_sub v (fun _ ↦ g), P_const]
  have hg : g * (1 - d) = gain := div_mul_cancel₀ _ (sub_pos.mpr hl).ne'
  linarith only [he, hg]

variable {h : C(State, ℝ)} (H : Bias h)

def scaled (h : C(State, ℝ)) (d : ℝ) (hd : 0 ≤ d) (hl : d < 1) : C(State, ℝ) :=
  (1 - d)⁻¹ • (h - shifted d hd hl)

theorem scale_back (b : State) :
    (1 - d) * scaled h d hd hl b = h b - shifted d hd hl b := by
  change (1 - d) * ((1 - d)⁻¹ * (h b - shifted d hd hl b)) = _
  exact mul_inv_cancel_left₀ (sub_pos.mpr hl).ne' _

include H

theorem scaled_equation (b : State) :
    scaled h d hd hl b = P h b + d * P (scaled h d hd hl) b := by
  have he := H.equation.achieves b
  change plant.stage b (myopic b) + P h b = gain + h b at he
  have hp : (1 - d) * P (scaled h d hd hl) b = P h b - P (shifted d hd hl) b := by
    rw [← P_scale]
    simp_rw [scale_back hd hl]
    exact P_sub h (shifted d hd hl) b
  apply mul_left_cancel₀ (sub_pos.mpr hl).ne'
  rw [scale_back]
  linarith only [he, shifted_equation hd hl b, congrArg (d * ·) hp]

theorem scaled_bounds (b : State) :
    0 ≤ scaled h d hd hl b ∧ scaled h d hd hl b ≤ (3 / 17) * potential b := by
  simpa only [one_mul] using barrier hd hl (v := h) zero_le_one
    (fun x ↦ ⟨bias_nonneg H x, by rw [one_mul]; exact bias_le H x⟩)
    (scaled h d hd hl) (scaled_equation hd hl H) b

/-- The bias is an upper bound on the discounted transient part.
The error bound vanishes on the whole central interval. -/
theorem expansion (b : State) :
    0 ≤ h b - (cost (system d hd hl) b - gain / (1 - d)) ∧
      h b - (cost (system d hd hl) b - gain / (1 - d)) ≤
        (1 - d) * (3 / 17) * potential b := by
  change 0 ≤ h b - shifted d hd hl b ∧ h b - shifted d hd hl b ≤ _
  rw [← scale_back hd hl, mul_assoc (1 - d) (3 / 17)]
  obtain ⟨hx,hy⟩ := scaled_bounds hd hl H b
  exact ⟨mul_nonneg (sub_pos.mpr hl).le hx, mul_le_mul_of_nonneg_left hy (sub_pos.mpr hl).le⟩

theorem uniform_rate :
    dist (shifted d hd hl) h ≤ (1 - d) * (3 / 17) * (1 / 85) := by
  rw [dist_comm, dist_eq_norm]
  apply (ContinuousMap.norm_le _ (by have := sub_pos.mpr hl; positivity)).mpr
  intro b
  obtain ⟨hx, hy⟩ := expansion hd hl H b
  change ‖h b - (cost (system d hd hl) b - gain / (1 - d))‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg hx]
  exact hy.trans (mul_le_mul_of_nonneg_left (potential_bounds b).2
    (mul_nonneg (sub_pos.mpr hl).le (by norm_num)))

theorem center_exact : cost (system d hd hl) center = gain / (1 - d) := by
  obtain ⟨hx,hy⟩ := expansion hd hl H center
  rw [H.zero, potential, center_band] at hy
  rw [H.zero] at hx
  linarith

theorem relative_eq :
    FEPComposed.VanishingDiscount.relative plant FEPComposed.SensorLimit.regular
      center d hd hl = shifted d hd hl := by
  change cost (system d hd hl) - ContinuousMap.const State (cost (system d hd hl) center) = _
  rw [center_exact hd hl H]
  rfl

theorem uniform_limit {ι : Type*} {l : Filter ι} (r : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, r i < 1) (ht : Tendsto r l (𝓝 1)) :
    Tendsto (fun i ↦ shifted (r i) (hr i) (hs i)) l (𝓝 h) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hz := ((tendsto_const_nhds (x := (1:ℝ))).sub ht).mul_const (3 / 17)
  rw [sub_self, zero_mul] at hz
  have hx := hz.mul_const (1 / 85)
  rw [zero_mul] at hx
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun i ↦ uniform_rate (hr i) (hs i) H) hx

theorem relative_limit {ι : Type*} {l : Filter ι} (r : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, r i < 1) (ht : Tendsto r l (𝓝 1)) :
    Tendsto (fun i ↦ FEPComposed.VanishingDiscount.relative plant
      FEPComposed.SensorLimit.regular center (r i) (hr i) (hs i)) l (𝓝 h) := by
  simp_rw [relative_eq _ _ H]
  exact uniform_limit H r hr hs ht

/-- The scaled error is monotone and Lipschitz in the discount. The
second factor 3/17 arises from propagating the first bound through the
same one-step potential estimate. -/
theorem scaled_difference {e : ℝ} (he : 0 ≤ e) (hk : e < 1) (hde : d ≤ e) (b : State) :
    0 ≤ scaled h e he hk b - scaled h d hd hl b ∧
      scaled h e he hk b - scaled h d hd hl b ≤
        (e - d) * (9 / 289) * potential b := by
  let u := scaled h e he hk
  let v := scaled h d hd hl
  have hp (x : State) : 0 ≤ (e - d) * u x ∧
      (e - d) * u x ≤ (e - d) * (3 / 17) * potential x := by
    obtain ⟨hx,hy⟩ := scaled_bounds he hk H x
    rw [mul_assoc (e - d) (3 / 17)]
    exact ⟨mul_nonneg (sub_nonneg.mpr hde) hx, mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hde)⟩
  have hw (x : State) : (u - v) x = P (fun y ↦ (e - d) * u y) x + d * P (u - v) x := by
    change u x - v x = P (fun y ↦ (e - d) * u y) x + d * P (fun y ↦ u y - v y) x
    rw [P_scale, P_sub u v]
    unfold u v
    linarith only [scaled_equation he hk H x, scaled_equation hd hl H x]
  have hs := barrier hd hl (mul_nonneg (sub_nonneg.mpr hde) (by norm_num : (0:ℝ) ≤ 3 / 17))
    hp (u - v) hw b
  rw [show (e - d) * (3 / 17) * (3 / 17) = (e - d) * (9 / 289) by ring] at hs
  exact hs

theorem scaled_distance {e : ℝ} (he : 0 ≤ e) (hk : e < 1) (hde : d ≤ e) :
    dist (scaled h d hd hl) (scaled h e he hk) ≤ (1 - d) * (9 / 289) * (1 / 85) := by
  rw [dist_comm, dist_eq_norm]
  apply (ContinuousMap.norm_le _ (by have := sub_pos.mpr hl; positivity)).mpr
  intro b
  obtain ⟨hx,hy⟩ := scaled_difference hd hl H he hk hde b
  change ‖scaled h e he hk b - scaled h d hd hl b‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg hx]
  refine hy.trans (mul_le_mul ?_ (potential_bounds b).2 (potential_bounds b).1 ?_)
  · exact mul_le_mul_of_nonneg_right (sub_le_sub hk.le le_rfl) (by norm_num)
  · exact mul_nonneg (sub_pos.mpr hl).le (by norm_num)

omit H in
theorem discount_sequence :
    ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n) ∧ (∀ n, r n < 1) ∧ Tendsto r atTop (𝓝 1) ∧ Monotone r := by
  let r := fun n : ℕ ↦ (n:ℝ) / (n + 1)
  have hr (n : ℕ) : 0 ≤ r n := by unfold r; positivity
  have hs (n : ℕ) : r n < 1 :=
    (div_lt_one (by positivity : (0:ℝ) < n + 1)).mpr (by linarith)
  have ht : Tendsto r atTop (𝓝 1) := tendsto_natCast_div_add_atTop 1
  have hm : Monotone r := by
    intro n m hnm
    unfold r
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [show (n:ℝ) ≤ m by exact_mod_cast hnm]
  exact ⟨r, hr, hs, ht, hm⟩

theorem scaled_complete :
    ∃ L : C(State, ℝ), ∀ (r : ℝ) (hr : 0 ≤ r) (hs : r < 1) (b : State),
      0 ≤ L b - scaled h r hr hs b ∧ L b - scaled h r hr hs b ≤
        (1 - r) * (9 / 289) * potential b := by
  obtain ⟨r, hr, hs, ht, hm⟩ := discount_sequence
  let z := fun n ↦ scaled h (r n) (hr n) (hs n)
  have hc : CauchySeq z := by
    apply cauchySeq_of_le_tendsto_0' (fun n ↦ (1 - r n) * (9 / 289) * (1 / 85))
    · exact fun n m hnm ↦ scaled_distance (hr n) (hs n) H (hr m) (hs m) (hm hnm)
    · have hu := (((tendsto_const_nhds (x := (1:ℝ))).sub ht).mul_const (9 / 289)).mul_const
        (1 / 85)
      simpa only [sub_self, zero_mul] using hu
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L, fun d hd hl b ↦ ?_⟩
  have hv : Tendsto (fun n ↦ z n b - scaled h d hd hl b) atTop
      (𝓝 (L b - scaled h d hd hl b)) :=
    (((continuous_eval_const b).tendsto L).comp hL).sub_const _
  have hu := ht.eventually (lt_mem_nhds hl)
  constructor
  · exact ge_of_tendsto hv (hu.mono fun n hn ↦
      (scaled_difference hd hl H (hr n) (hs n) hn.le b).1)
  · refine le_of_tendsto hv (hu.mono fun n hn ↦ ?_)
    apply (scaled_difference hd hl H (hr n) (hs n) hn.le b).2.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sub_le_sub (hs n).le le_rfl) (by norm_num))
      (potential_bounds b).1

/-- Magnitude of the linear correction as the discount approaches one. -/
def coefficient {v : C(State, ℝ)} (w : Bias v) : C(State, ℝ) :=
  (scaled_complete w).choose

theorem coefficient_limit {ι : Type*} {l : Filter ι} (r : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, r i < 1) (ht : Tendsto r l (𝓝 1)) :
    Tendsto (fun i ↦ scaled h (r i) (hr i) (hs i)) l (𝓝 (coefficient H)) := by
  have hz := (((tendsto_const_nhds (x := (1:ℝ))).sub ht).mul_const (9 / 289)).mul_const
    (1 / 85)
  rw [sub_self, zero_mul, zero_mul] at hz
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun i ↦ ?_) hz
  rw [dist_comm, dist_eq_norm]
  apply (ContinuousMap.norm_le _ (by have := sub_pos.mpr (hs i); positivity)).mpr
  intro b
  have hp := (scaled_complete H).choose_spec (r i) (hr i) (hs i) b
  change ‖(scaled_complete H).choose b - scaled h (r i) (hr i) (hs i) b‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg hp.1]
  exact hp.2.trans (mul_le_mul_of_nonneg_left (potential_bounds b).2
    (mul_nonneg (sub_pos.mpr (hs i)).le (by norm_num)))

theorem coefficient_bounds (b : State) :
    0 ≤ coefficient H b ∧ coefficient H b ≤ 3 / 17 * potential b := by
  obtain ⟨r, hr, hs, ht, _⟩ := discount_sequence
  have hy : Tendsto (fun n ↦ scaled h (r n) (hr n) (hs n) b) atTop (𝓝 (coefficient H b)) :=
    ((continuous_eval_const b).tendsto (coefficient H)).comp (coefficient_limit H r hr hs ht)
  exact ⟨ge_of_tendsto hy (Eventually.of_forall fun n ↦ (scaled_bounds (hr n) (hs n) H b).1),
    le_of_tendsto hy (Eventually.of_forall fun n ↦ (scaled_bounds (hr n) (hs n) H b).2)⟩

/-- The linear coefficient satisfies a second Poisson equation under
the same feedback, with the expected next bias as the source term. -/
theorem coefficient_equation (b : State) :
    coefficient H b = P h b + P (coefficient H) b := by
  obtain ⟨r, hr, hs, ht, _⟩ := discount_sequence
  have hy (x : State) : Tendsto (fun n ↦ scaled h (r n) (hr n) (hs n) x)
      atTop (𝓝 (coefficient H x)) :=
    ((continuous_eval_const x).tendsto (coefficient H)).comp (coefficient_limit H r hr hs ht)
  have hz : Tendsto (fun n ↦ P (scaled h (r n) (hr n) (hs n)) b)
      atTop (𝓝 (P (coefficient H) b)) := by
    unfold P expect
    exact tendsto_finsetSum _ fun y _ ↦ (hy _).const_mul _
  have hw := (ht.mul hz).const_add (P h b)
  rw [one_mul] at hw
  refine tendsto_nhds_unique (hy b) (hw.congr' ?_)
  exact Eventually.of_forall fun n ↦ (scaled_equation (hr n) (hs n) H b).symm

/-- After the linear correction the remaining error is nonnegative and
bounded by a quadratic, uniformly since the potential never exceeds 1/85. -/
theorem quadratic_remainder (b : State) :
    0 ≤ cost (system d hd hl) b - gain / (1 - d) - h b + (1 - d) * coefficient H b ∧
      cost (system d hd hl) b - gain / (1 - d) - h b + (1 - d) * coefficient H b ≤
        (1 - d)^2 * (9 / 289) * potential b := by
  have hp : 0 ≤ coefficient H b - scaled h d hd hl b ∧
      coefficient H b - scaled h d hd hl b ≤ (1 - d) * (9 / 289) * potential b :=
    (scaled_complete H).choose_spec d hd hl b
  have he : shifted d hd hl b - h b + (1 - d) * coefficient H b =
      (1 - d) * (coefficient H b - scaled h d hd hl b) := by
    rw [mul_sub, scale_back]
    ring
  change 0 ≤ shifted d hd hl b - h b + (1 - d) * coefficient H b ∧
    shifted d hd hl b - h b + (1 - d) * coefficient H b ≤ _
  rw [he]
  refine ⟨mul_nonneg (sub_pos.mpr hl).le hp.1, ?_⟩
  exact (mul_le_mul_of_nonneg_left hp.2 (sub_pos.mpr hl).le).trans_eq (by ring)

theorem uniform_quadratic :
    dist (shifted d hd hl) (h - (1 - d) • coefficient H) ≤
      (1 - d)^2 * (9 / 289) * (1 / 85) := by
  rw [dist_eq_norm]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro b
  obtain ⟨hx,hy⟩ := quadratic_remainder hd hl H b
  change ‖cost (system d hd hl) b - gain / (1 - d) - (h b - (1 - d) * coefficient H b)‖ ≤ _
  rw [sub_sub_eq_add_sub, add_sub_right_comm, Real.norm_eq_abs, abs_of_nonneg hx]
  exact hy.trans (mul_le_mul_of_nonneg_left (potential_bounds b).2 (by positivity))

end

end FilterActions.SensorExpansion
