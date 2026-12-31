import ActionTrace
import Mathlib.Tactic.FinCases

/-!
# A sharp filter with a noisy sensor

With probability d retain the state, otherwise reset to state 2. A hit
has probability 1/2 on either live state and e/2 after reset. Even for
positive e the hit can cancel all contraction, indefinitely.
-/

namespace FilterActions.PersistentSignal

open FEP FEP.FiniteMarkovDynamics FEP.TemporalInference FEP.ControlledMarkov
open FEP.VariationalDuality Finset

structure Model where
  d : ℝ
  e : ℝ
  noise : 0 ≤ e
  retention : 0 < d
  bounded : e < 1
  mixing : d < 1

variable (m : Model)

noncomputable def reset : FiniteKernel (Fin 3) (Fin 3) where
  mass i j := (if j = i then m.d else 0) + (if j = 2 then 1 - m.d else 0)
  nonneg i j := by
    have hd := m.retention
    have h := m.mixing
    split_ifs <;> linarith
  sum_one i := by simp [sum_add_distrib]

theorem predicted (p : FiniteLaw (Fin 3)) (i : Fin 3) :
    (reset m).predictive p i = p i * m.d + (if i = 2 then 1 - m.d else 0) := by
  simp only [FiniteKernel.predictive_mass, reset, mul_add, sum_add_distrib]
  rw [← sum_mul, p.sum_one, one_mul]
  simp

theorem contraction (p q : FiniteLaw (Fin 3)) :
    totalVariation ((reset m).predictive p) ((reset m).predictive q) =
      m.d * totalVariation p q := by
  unfold totalVariation
  simp_rw [predicted, add_sub_add_right_eq_sub, ← sub_mul, abs_mul, abs_of_pos (m.retention)]
  rw [← sum_mul]
  ring

noncomputable def sensor : FiniteKernel (Fin 3) Bool where
  mass i y := let x := if i = 2 then m.e / 2 else 1 / 2
              if y then x else 1 - x
  nonneg i y := by
    have he := m.noise
    have h := m.bounded
    dsimp
    split_ifs <;> linarith
  sum_one i := by simp

theorem positive_sensor (he : 0 < m.e) (i : Fin 3) (y : Bool) : 0 < sensor m i y := by
  have h := m.bounded
  simp only [sensor]
  split_ifs <;> linarith

noncomputable def hit : Reading (Fin 3) Bool where
  T := reset m
  L := sensor m
  y := true
  d := m.d
  lo := m.e / 2
  hi := 1 / 2
  mixes := ⟨(m.retention).le, fun p q ↦ (contraction m p q).le⟩
  bounds i := by
    have h := m.bounded
    simp only [sensor, Set.mem_Icc]
    split_ifs <;> constructor <;> linarith

/-- The conditional probability of still being live at the nonzero fixed point. -/
noncomputable def live : ℝ := (m.d - m.e) / (m.d * (1 - m.e))

theorem live_pos (hs : m.e < m.d) : 0 < live m :=
  div_pos (sub_pos.mpr hs) (mul_pos (m.retention) (sub_pos.mpr (m.bounded)))

theorem live_le : live m ≤ 1 := by
  rw [live, div_le_iff₀ (mul_pos (m.retention) (sub_pos.mpr (m.bounded)))]
  nlinarith [mul_nonneg m.noise (sub_nonneg.mpr m.mixing.le)]

theorem balance : m.d * live m * (1 - m.e) = m.d - m.e := by
  rw [mul_right_comm, live]
  exact mul_div_cancel₀ _ (mul_pos (m.retention) (sub_pos.mpr (m.bounded))).ne'

variable (hs : m.e < m.d)

/-- False indexes the left live state and true the right one. -/
noncomputable def side (b : Bool) : FiniteLaw (Fin 3) where
  mass i := if i = 2 then 1 - live m else if i = (if b then 1 else 0) then live m else 0
  nonneg i := by
    have h := live_le m
    have h' := live_pos m hs
    split_ifs <;> linarith
  sum_one := by cases b <;> norm_num [Fin.sum_univ_three]

theorem hit_mass (b : Bool) : (hit m).evidence (side m hs b) = m.d / 2 := by
  have h := balance m
  change (sensor m).predictive ((reset m).predictive (side m hs b)) true = _
  rw [FiniteKernel.predictive_mass, Fin.sum_univ_three]
  simp_rw [predicted]
  cases b <;> norm_num [sensor, side] <;> linarith

theorem hit_pos (b : Bool) : 0 < (hit m).evidence (side m hs b) := by
  rw [hit_mass]
  exact half_pos (m.retention)

theorem fixed (b : Bool) : (hit m).update (side m hs b) (hit_pos m hs b) = side m hs b := by
  apply FiniteLaw.ext_mass
  funext i
  apply mul_right_cancel₀ (hit_pos m hs b).ne'
  have h : (hit m).update (side m hs b) (hit_pos m hs b) i * (hit m).evidence (side m hs b) =
      (reset m).predictive (side m hs b) i * sensor m i true :=
    forwardFilter_reconstruction (side m hs b) (reset m) (sensor m) true (hit_pos m hs b) i
  rw [h, hit_mass, predicted]
  have hb := balance m
  by_cases hi : i = 2
  · subst i
    norm_num [sensor, side]
    linarith
  · simp [sensor, hi]
    ring

theorem distance : totalVariation (side m hs false) (side m hs true) = live m := by
  norm_num [totalVariation, Fin.sum_univ_three, side, abs_of_pos (live_pos m hs)]
  ring

theorem factor_one : (hit m).factor (side m hs false) (side m hs true) = 1 := by
  rw [Reading.factor, hit_mass, hit_mass, max_self]
  change m.d * (1 / 2) / (m.d / 2) = 1
  rw [← div_eq_mul_one_div, div_self (half_pos (m.retention)).ne']

/-- Guess left or right. Neither action pays a mismatch cost at reset. -/
def wrong (b : Bool) (i : Fin 3) : ℝ := if i = (if b then 0 else 1) then 1 else 0

def risk (p : FiniteLaw (Fin 3)) (b : Bool) : ℝ := expectation p (wrong b)

theorem wrong_action_gap (b : Bool) :
    risk (side m hs b) (!b) - risk (side m hs b) b = live m := by
  cases b <;> norm_num [risk, expectation, side, wrong, Fin.sum_univ_three]

theorem choice (b : Bool) : finiteArgmin (risk (side m hs b)) = b := by
  have h := finiteArgmin_le (risk (side m hs b)) b
  have hgap := wrong_action_gap m hs b
  have hp := live_pos m hs
  by_contra hne
  have ho : finiteArgmin (risk (side m hs b)) = !b := by
    cases b <;> cases hval : finiteArgmin (risk (side m hs _)) <;> simp_all
  rw [ho] at h
  linarith

/-- At every finite length the same hit word admits two different
strictly optimal action traces. This is not an almost-sure claim. -/
theorem persistent_run (b : Bool) (n : ℕ) :
    Run risk (fun _ ↦ reset m) (fun _ ↦ sensor m) (side m hs b)
      (List.replicate n (b, true)) b (side m hs b) := by
  induction n with
  | zero => exact .done _ _ (choice m hs b)
  | succ n ih =>
    rw [List.replicate_succ]
    refine Run.step (choice m hs b) ?_ ?_
    · exact hit_pos m hs b
    · have he : forwardFilter (side m hs b) (reset m) (sensor m) true (hit_pos m hs b) =
          side m hs b := fixed m hs b
      rw [he]
      exact ih

end FilterActions.PersistentSignal
