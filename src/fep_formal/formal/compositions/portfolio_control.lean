module
public import FepSketches.compositions.potential_control
public import FepSketches.compositions.portfolio_impact
public import FepSketches.compositions.sensor_limit

@[expose] public section

/-!
# Joint inference and persistent portfolio control

The sufficient state records both a continuous posterior and the previous
inventory. Rebalancing sets tomorrow's inventory, independently of the next
report. The physical market ledger can move even when the conditional
distribution of reports is unchanged. We solve the equation for costs net
of permanent impact first, then restore the exact wealth term.
-/

namespace FEPComposed.PortfolioControl

open FEP FEPComposed.BeliefPOMDP FEPComposed.ContinuousGate
open FEPComposed.AverageControl FEPComposed.PortfolioImpact
open FEPComposed.DiscountedControl (Model feedback Policy)
open FEPComposed.NonlinearAverage (plant)
open Filter Finset
open scoped Topology NNReal

noncomputable section

abbrev Holdings (I : Type) := I → Set.Icc (-1 : ℝ) 1
abbrev State (I : Type) := Belief Bool × Holdings I
abbrev Action (I : Type) := Intensity × Holdings I

structure Terms (I : Type) where
  up : I → ℝ
  down : I → ℝ
  fee : I → ℝ≥0
  slip : I → ℝ≥0
  risk : I → ℝ≥0
  riskLoad : I → ℝ
  weight : ℝ≥0

structure Impact (I : Type) where
  strength : ℝ≥0
  loading : I → ℝ

variable {I : Type}

def flat (I : Type) : Holdings I := fun _ ↦ ⟨0, by constructor <;> norm_num⟩

instance inhabitedHoldings : Nonempty (Holdings I) := ⟨flat I⟩

def pos (q : Holdings I) (i : I) : ℝ := q i

theorem position_bound (q : Holdings I) (i : I) : |pos q i| ≤ 1 :=
  abs_le.mpr (q i).property

def mass (s : State I) := s.1.val true

def forecast (t : Terms I) (x : ℝ) (i : I) : ℝ := x * t.up i + (1-x) * t.down i

variable [Fintype I] (t : Terms I) (p : Impact I)

def penalty (q : I → ℝ) : ℝ :=
  (∑ i, (t.risk i : ℝ) * (q i)^2) + (factor t.riskLoad q)^2

def cost (x : ℝ) (old q : I → ℝ) : ℝ :=
  penalty t q + friction t.fee t.slip old q - ∑ i, q i * forecast t x i

def base : Model (State I) (Action I) Bool where
  observation s a := plant.observation s.1 a.1
  update s a y := (plant.update s.1 a.1 y, a.2)
  stage s a := plant.stage s.1 a.1 + t.weight * cost t (mass s) (pos s.2) (pos a.2)
  discount := 0
  nonneg := le_rfl
  lt_one := zero_lt_one

def reserve (q : Holdings I) : ℝ := t.weight * potential p.strength p.loading (pos q)

def joint := PotentialControl.adjust (base t) (fun s ↦ reserve t p s.2)

theorem stage_eq (s : State I) (a : Action I) :
    (joint t p).stage s a = (base t).stage s a + reserve t p s.2 - reserve t p a.2 := by
  change _ - (∑ y, (base t).observation s a y * reserve t p a.2) = _
  rw [← sum_mul, FiniteLaw.sum_one, one_mul]

/-- A book at any marks and any cash balance realizes precisely this stage
cost when the exogenous move is the forecast. -/
theorem settlement (s : State I) (a : Action I) (book : Book I)
    (h : book.units = pos s.2) :
    (joint t p).stage s a = plant.stage s.1 a.1 + t.weight *
      (penalty t (pos a.2) - (wealth (after p.strength p.loading t.fee t.slip book
        (pos a.2) (forecast t (mass s))) - wealth book)) := by
  rw [stage_eq, one_step, h]
  simp only [base, reserve, cost]
  ring

theorem continuous_cost : Continuous (fun z : State I × Action I ↦
    cost t (mass z.1) (pos z.1.2) (pos z.2.2)) := by
  have hm : Continuous (fun z : State I × Action I ↦ mass z.1) :=
    (continuous_mass true).comp (continuous_fst.comp continuous_fst)
  have hq (i : I) : Continuous (fun z : State I × Action I ↦ pos z.2.2 i) :=
    continuous_subtypeVal.comp ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
  have ho (i : I) : Continuous (fun z : State I × Action I ↦ pos z.1.2 i) :=
    continuous_subtypeVal.comp ((continuous_apply i).comp (continuous_snd.comp continuous_fst))
  unfold cost penalty friction factor forecast
  refine Continuous.sub (Continuous.add (Continuous.add ?_ ?_) ?_) ?_
  · exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul ((hq i).pow 2)
  · exact (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hq i)).pow 2
  · exact continuous_finsetSum _ fun i _ ↦
      (continuous_const.mul ((hq i).sub (ho i)).abs).add
        (continuous_const.mul (((hq i).sub (ho i)).pow 2))
  exact continuous_finsetSum _ fun i _ ↦ (hq i).mul ((hm.mul continuous_const).add
    ((continuous_const.sub hm).mul continuous_const))

theorem regular : CompactControl.Regular (base t) := by
  have hc : Continuous (fun z : State I × Action I ↦ (z.1.1, z.2.1)) := by fun_prop
  have hq : Continuous (fun z : State I × Action I ↦ z.2.2) := by fun_prop
  have h₁ := (SensorLimit.regular.stage.comp hc).add
    ((continuous_const (y := (t.weight : ℝ))).mul (continuous_cost t))
  have h₂ (y : Bool) := (SensorLimit.regular.observation y).comp hc
  have h₃ (y : Bool) := ((SensorLimit.regular.update y).comp hc).prodMk hq
  simp only [Function.comp_def] at h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

theorem reserve_continuous : Continuous (reserve t p) := by
  unfold reserve potential factor pos
  fun_prop

theorem regular_joint : CompactControl.Regular (joint t p) := by
  refine ⟨?_, (regular t).observation, (regular t).update⟩
  simp_rw [stage_eq]
  exact ((regular t).stage.add ((reserve_continuous t p).comp
    (continuous_snd.comp continuous_fst))).sub ((reserve_continuous t p).comp
      (continuous_snd.comp continuous_snd))

theorem change (x y q : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hq : |q| ≤ 1) :
    |(q-x)^2-(q-y)^2| ≤ 4 * |x-y| := by
  have h : (q-x)^2-(q-y)^2 = (y-x)*(2*q-x-y) := by ring
  rw [h, abs_mul, abs_sub_comm y, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [abs_le] at *
  constructor <;> linarith

def sensitivity (i : I) : ℝ≥0 :=
  t.fee i + 4 * t.slip i + ⟨|t.up i - t.down i|, abs_nonneg _⟩

def L : ℝ≥0 := SensorStability.L + t.weight * ∑ i, sensitivity t i

def K : ℝ≥0 := 5/3 * L t

def component (s : State I) (q : Holdings I) (i : I) :=
  (t.fee i : ℝ) * |pos q i - pos s.2 i| + (t.slip i : ℝ) * (pos q i - pos s.2 i)^2 -
    pos q i * forecast t (mass s) i

theorem decompose (s : State I) (q : Holdings I) :
    cost t (mass s) (pos s.2) (pos q) = penalty t (pos q) + ∑ i, component t s q i := by
  simp only [cost, friction, component, sum_sub_distrib]
  rw [add_sub_assoc]

theorem component_bound (s r : State I) (q : Holdings I) (i : I) :
    |component t s q i - component t r q i| ≤ (sensitivity t i : ℝ) * dist s r := by
  have hx : |pos s.2 i - pos r.2 i| ≤ dist s r := by
    change dist (s.2 i) (r.2 i) ≤ _
    exact (dist_le_pi_dist s.2 r.2 i).trans (le_max_right _ _)
  have hm : |mass s - mass r| ≤ dist s r := by
    rw [Prod.dist_eq, SensorStability.belief_dist]
    exact le_max_left _ _
  have hd : abs (|pos q i - pos s.2 i| - |pos q i - pos r.2 i|) ≤ dist s r := by
    apply (abs_abs_sub_abs_le _ _).trans
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact hx
  have hs := (change _ _ _ (position_bound s.2 i) (position_bound r.2 i)
    (position_bound q i)).trans (mul_le_mul_of_nonneg_left hx (by norm_num))
  have hf : |pos q i * (forecast t (mass s) i - forecast t (mass r) i)| ≤
      |t.up i - t.down i| * dist s r := by
    have he : forecast t (mass s) i - forecast t (mass r) i =
        (t.up i - t.down i) * (mass s - mass r) := by unfold forecast; ring
    rw [he, abs_mul, abs_mul]
    exact (mul_le_of_le_one_left (by positivity) (position_bound q i)).trans
      (mul_le_mul_of_nonneg_left hm (abs_nonneg _))
  unfold component
  rw [sub_sub_sub_comm, add_sub_add_comm, ← mul_sub, ← mul_sub, ← mul_sub]
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  rw [abs_mul, abs_of_nonneg (t.fee i).coe_nonneg, abs_mul (t.slip i : ℝ),
    abs_of_nonneg (t.slip i).coe_nonneg]
  change _ ≤ ((t.fee i : ℝ) + 4 * (t.slip i : ℝ) + |t.up i - t.down i|) * dist s r
  linarith only [mul_le_mul_of_nonneg_left hd (t.fee i).coe_nonneg,
    mul_le_mul_of_nonneg_left hs (t.slip i).coe_nonneg, hf]

theorem cost_bound (s r : State I) (q : Holdings I) :
    |cost t (mass s) (pos s.2) (pos q) - cost t (mass r) (pos r.2) (pos q)| ≤
      ((∑ i, sensitivity t i : ℝ≥0) : ℝ) * dist s r := by
  rw [decompose, decompose, add_sub_add_left_eq_sub, ← sum_sub_distrib,
    NNReal.coe_sum, Finset.sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ component_bound t s r q i)

theorem stable : AverageLimit.Stable (base t) (L t) (2/5) (K t) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold K
    push_cast
    linarith
  · intro s r a
    have h := (SensorStability.stage_bound 0 le_rfl zero_lt_one s.1 r.1 a.1).trans
      (mul_le_mul_of_nonneg_left (show dist s.1 r.1 ≤ dist s r from le_max_left _ _)
        SensorStability.L.coe_nonneg)
    simp only [base, L, NNReal.coe_add, NNReal.coe_mul]
    rw [add_sub_add_comm, ← mul_sub, add_mul, mul_assoc]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg t.weight.coe_nonneg]
    exact add_le_add h (mul_le_mul_of_nonneg_left (cost_bound t s r a.2) t.weight.coe_nonneg)
  intro v hv s r a
  have hl : LipschitzWith (K t) (fun b ↦ v (b, a.2)) := by
    apply LipschitzWith.of_dist_le_mul
    intro b c
    simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using
      hv.dist_le_mul (b, a.2) (c, a.2)
  push_cast
  exact (SensorStability.filter_bound 0 le_rfl zero_lt_one (K t)
    (fun b ↦ v (b, a.2)) hl s.1 r.1 a.1).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))

def cap : ℝ := t.weight * (p.strength / 2 * (∑ i, |p.loading i|)^2)

theorem reserve_range (q : Holdings I) : reserve t p q ∈ Set.Icc 0 (cap t p) := by
  have h : |factor p.loading (pos q)| ≤ ∑ i, |p.loading i| := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (position_bound q i)
  unfold reserve potential cap
  refine ⟨by positivity, mul_le_mul_of_nonneg_left ?_ t.weight.coe_nonneg⟩
  exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [neg_le_abs (factor p.loading (pos q))])
    ((le_abs_self _).trans h)) (by positivity)

theorem transient (π : Policy (State I) (Action I) Bool) (n : ℕ) (s : State I) :
    |average (joint t p) π s n - average (base t) π s n| ≤ cap t p / n := by
  simpa only [joint, sub_zero] using PotentialControl.average_span (base t)
    (fun r ↦ reserve t p r.2) (fun r ↦ reserve_range t p r.2) π n s

def start (I : Type) : State I := (SensorLimit.center, flat I)

theorem existence :
    ∃ (g : ℝ) (h : C(State I, ℝ)) (k : State I → Action I),
      h (start I) = 0 ∧ LipschitzWith (K t) h ∧ Solution (base t) g h k := by
  obtain ⟨h,g,k,H⟩ := AverageLimit.solve (base t) (stable t) (regular t) (start I)
  exact ⟨g,h,k,H⟩

def value : ℝ := Classical.choose (existence t)

theorem solved : ∃ (h : C(State I, ℝ)) (k : State I → Action I),
    h (start I) = 0 ∧ LipschitzWith (K t) h ∧ Solution (base t) (value t) h k :=
  Classical.choose_spec (existence t)

/-- One feedback works for *all* strengths and loadings of midpoint impact.
Its bias depends on the ledger, but its Bellman gaps do not. -/
theorem common_feedback :
    ∃ k : State I → Action I, ∀ j : Impact I,
      ∃ h : C(State I, ℝ), Solution (joint t j) (value t) h k := by
  obtain ⟨v,k,_,_,H⟩ := solved t
  refine ⟨k, fun j ↦ ⟨v + ⟨fun s ↦ reserve t j s.2,
    (reserve_continuous t j).comp continuous_snd⟩, ?_⟩⟩
  exact PotentialControl.transfer (base t) (fun s ↦ reserve t j s.2)
    (C := cap t j) (fun s ↦ by
      rw [abs_of_nonneg (reserve_range t j s.2).1]
      exact (reserve_range t j s.2).2) H

theorem average_optimum :
    ∃ k : State I → Action I, ∀ j : Impact I, ∀ s : State I,
      Tendsto (average (joint t j) (feedback k) s) atTop (𝓝 (value t)) ∧
      ∀ r < value t, ∀ᶠ n : ℕ in atTop, ∀ π : Policy (State I) (Action I) Bool,
        r < average (joint t j) π s n := by
  obtain ⟨k,hk⟩ := common_feedback t
  refine ⟨k, fun j s ↦ ?_⟩
  obtain ⟨_,H⟩ := hk j
  exact ⟨optimal_average H s, all_histories H s⟩

theorem gain_limit (d : ℕ → ℝ) (hd : ∀ n, 0 ≤ d n) (hl : ∀ n, d n < 1)
    (ht : Tendsto d atTop (𝓝 1)) (s : ℕ → State I) :
    Tendsto (fun n ↦ (1-d n)*VanishingDiscount.discounted (joint t p)
      (regular_joint t p) (d n) (hd n) (hl n) (s n)) atTop (𝓝 (value t)) := by
  obtain ⟨k,hk⟩ := common_feedback t
  obtain ⟨v,H⟩ := hk p
  exact AverageLimit.gain_limit _ (regular_joint t p) v (value t) k H d hd hl ht s

end

end FEPComposed.PortfolioControl
