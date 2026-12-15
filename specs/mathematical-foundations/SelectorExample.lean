import SelectorMargin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases

/-!
# A realizable obstruction to optimizing two preferences separately

The two initial states have equal mass. A state-dependent choice always
leads to the noisy next state. Either fixed action reaches it half the time.
-/

open FEP Robustness
open HiddenTransition (allowed score)

namespace SelectorMargin
noncomputable section

def initial : FiniteLaw (Fin 2) where
  mass _ := 1 / 2
  nonneg _ := by norm_num
  sum_one := by norm_num [Fin.sum_univ_two]

def sensor : FiniteKernel (Fin 3) (Fin 3) where
  mass := ![![1/3, 1/3, 1/3], ![1, 0, 0], ![0, 1, 0]]
  nonneg s i := by fin_cases s <;> fin_cases i <;> norm_num
  sum_one s := by fin_cases s <;> norm_num [Fin.sum_univ_three]

def action₀ : FiniteKernel (Fin 2) (Fin 3) := FiniteKernel.deterministic ![0, 1]
def action₁ : FiniteKernel (Fin 2) (Fin 3) := FiniteKernel.deterministic ![2, 0]

def selected : FiniteKernel (Fin 2) (Fin 3) :=
  choose action₀ action₁ ![1, 0] (by intro a; fin_cases a <;> norm_num [unit])

def fixed₀ := action₀.predictive initial
def fixed₁ := action₁.predictive initial
def chosen := selected.predictive initial

def physical := experiment sensor fixed₀ fixed₁ chosen 0

theorem nextStates :
    fixed₀.mass = ![1/2, 1/2, 0] ∧ fixed₁.mass = ![1/2, 0, 1/2] ∧
    chosen.mass = ![1, 0, 0] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext s <;> fin_cases s <;>
    norm_num [fixed₀, fixed₁, chosen, selected, choose, action₀, action₁, initial,
      FiniteKernel.predictive_mass, FiniteKernel.deterministic, Fin.sum_univ_two]

theorem forecasts :
    physical.p.mass = ![2/3, 1/6, 1/6] ∧ physical.q.mass = ![1/6, 2/3, 1/6] ∧
    physical.r.mass = ![1/3, 1/3, 1/3] := by
  obtain ⟨a, b, c⟩ := nextStates
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
    norm_num [physical, experiment, FiniteKernel.predictive_mass, sensor,
      Fin.sum_univ_three, a, b, c]

theorem logRecip (x : ℝ) : Real.log (1 / x) = -Real.log x := by
  rw [one_div, Real.log_inv]

theorem ambiguities :
    ambiguity sensor fixed₀ = Real.log 3 / 2 ∧ ambiguity sensor fixed₁ = Real.log 3 / 2 ∧
    ambiguity sensor chosen = Real.log 3 := by
  obtain ⟨a, b, c⟩ := nextStates
  simp only [ambiguity, a, b, c, FiniteInformation.entropy, FiniteKernel.row, sensor,
    Fin.sum_univ_three, Real.negMulLog_eq_neg]
  norm_num [logRecip]
  constructor <;> ring

def baseline := Real.log 2 / 3 - Real.log 3 / 2

theorem neutralScore (x : FiniteLaw (Fin 3)) :
    score sensor x 0 = negEntropy (sensor.predictive x) + ambiguity sensor x := by
  simp [score, cost, ambiguity]

theorem baselines : physical.b₀ = baseline ∧ physical.b₁ = baseline := by
  obtain ⟨a, b, c⟩ := forecasts
  obtain ⟨e, f, g⟩ := ambiguities
  change score sensor fixed₀ 0 - score sensor chosen 0 = baseline ∧
    score sensor fixed₁ 0 - score sensor chosen 0 = baseline
  change (sensor.predictive fixed₀).mass = _ at a
  change (sensor.predictive fixed₁).mass = _ at b
  change (sensor.predictive chosen).mass = _ at c
  simp only [neutralScore, e, f, g, negEntropy, Fin.sum_univ_three, a, b, c]
  have h : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  norm_num [baseline, logRecip, h, Real.log_div (show (2 : ℝ) ≠ 0 by norm_num)
    (show (3 : ℝ) ≠ 0 by norm_num)]
  constructor <;> ring

theorem logBounds : -0.319 < baseline ∧ baseline < -0.318 := by
  unfold baseline
  constructor
  · linarith only [Real.log_two_gt_d9, Real.log_three_lt_d9]
  · linarith only [Real.log_two_lt_d9, Real.log_three_gt_d9]

theorem individual {I : Type*} [Fintype I] (p r : FiniteLaw I) (b : ℝ)
    {L : ℝ} (hL : 0 ≤ L) :
    IsGreatest {v | ∃ d, allowed L d ∧ b + delta p r d = v} (b + L * tv p r) := by
  have mass := p.sum_one.trans r.sum_one.symm
  obtain ⟨d, hd, he⟩ := attain p r L mass
  rw [abs_of_nonneg hL] at hd
  refine ⟨⟨d, hd, by rw [he]⟩, ?_⟩
  rintro _ ⟨e, h, rfl⟩
  have a := oscillation p r e 0 L mass h
  rw [sub_zero] at a
  exact add_le_add_right ((le_abs_self _).trans a) _

theorem pairOptima {L : ℝ} (hL : 0 ≤ L) :
    IsGreatest {v | ∃ d, allowed L d ∧ first physical d = v} (baseline + L / 3) ∧
    IsGreatest {v | ∃ d, allowed L d ∧ second physical d = v} (baseline + L / 3) := by
  obtain ⟨a, b, c⟩ := forecasts
  obtain ⟨e, f⟩ := baselines
  have h : tv physical.p physical.r = 1 / 3 ∧ tv physical.q physical.r = 1 / 3 := by
    norm_num [tv, Fin.sum_univ_three, a, b, c]
  have x := individual physical.p physical.r physical.b₀ hL
  have z := individual physical.q physical.r physical.b₁ hL
  have x' : physical.b₀ + L * tv physical.p physical.r = baseline + L / 3 := by
    rw [e, h.1]
    ring
  have z' : physical.b₁ + L * tv physical.q physical.r = baseline + L / 3 := by
    rw [f, h.2]
    ring
  rw [x'] at x
  rw [z'] at z
  exact ⟨x, z⟩

def witness (L : ℝ) : Fin 3 → ℝ := ![0, 0, L]

theorem sharedWitness {L : ℝ} (hL : 0 ≤ L) :
    allowed L (witness L) ∧ common physical (witness L) = baseline + L / 6 := by
  obtain ⟨a, b, c⟩ := forecasts
  obtain ⟨e, f⟩ := baselines
  constructor
  · intro i
    fin_cases i <;> simp [witness, hL]
  · norm_num [common, first, second, delta, witness, Fin.sum_univ_three, a, b, c, e, f]
    ring

theorem halfWeight (L : ℝ) : dual physical L (1 / 2) = baseline + L / 6 := by
  obtain ⟨a, b, c⟩ := forecasts
  obtain ⟨e, f⟩ := baselines
  norm_num [dual, tv, blend, Fin.sum_univ_three, a, b, c, e, f]
  ring

/-- The two separate gains L/3 cannot generally be realized together. -/
theorem jointOptimum {L : ℝ} (hL : 0 ≤ L) :
    IsGreatest {v | ∃ d, allowed L d ∧ common physical d = v} (baseline + L / 6) ∧
    IsLeast {v | ∃ s, unit s ∧ dual physical L s = v} (baseline + L / 6) := by
  obtain ⟨hd, he⟩ := sharedWitness hL
  have hw : unit (1/2) := by norm_num [unit]
  constructor
  · refine ⟨⟨_, hd, he⟩, ?_⟩
    rintro _ ⟨d, h, rfl⟩
    exact (weakDuality physical hw h).trans_eq (halfWeight L)
  · refine ⟨⟨_, hw, halfWeight L⟩, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rw [← he]
    exact weakDuality physical hs hd

theorem boundary : Real.log (27 / 4) = -6 * baseline := by
  have h : Real.log 27 = 3 * Real.log 3 := by
    rw [show (27 : ℝ) = 3 ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [Real.log_div (by norm_num) (by norm_num), h, Real.log_four_eq, baseline]
  ring

theorem threshold {L : ℝ} (hL : 0 ≤ L) :
    (∃ d, boundedSpan L d ∧ 0 < first physical d ∧ 0 < second physical d) ↔
      Real.log (27 / 4) < L := by
  have h := (jointOptimum hL).1
  rw [← spanRange] at h
  rw [boundary]
  constructor
  · rintro ⟨d, hd, h₀, h₁⟩
    have a : 0 < common physical d := lt_min h₀ h₁
    have b := h.2 (show common physical d ∈ {v | ∃ e, boundedSpan L e ∧ common physical e = v}
      from ⟨d, hd, rfl⟩)
    linarith only [a, b]
  · intro hL'
    obtain ⟨d, hd, he⟩ := h.1
    have hp : 0 < common physical d := by rw [he]; linarith only [hL']
    exact ⟨d, hd, lt_min_iff.mp hp⟩

/-- Each separate test succeeds at one nat. Even a joint weak win fails
there. At two nats the common vector succeeds strictly. -/
theorem obstruction :
    (∃ d, allowed 1 d ∧ 0 < first physical d) ∧
    (∃ d, allowed 1 d ∧ 0 < second physical d) ∧
    (∀ d, boundedSpan 1 d → common physical d < 0) ∧
    (allowed 2 (witness 2) ∧ 0 < common physical (witness 2)) := by
  obtain ⟨h₀, h₁⟩ := pairOptima zero_le_one
  obtain ⟨d, hd, a⟩ := h₀.1
  obtain ⟨e, he, b⟩ := h₁.1
  have h := (jointOptimum zero_le_one).1
  rw [← spanRange] at h
  obtain ⟨hf, c⟩ := sharedWitness (show (0 : ℝ) ≤ 2 by norm_num)
  refine ⟨⟨d, hd, ?_⟩, ⟨e, he, ?_⟩, ?_, hf, ?_⟩
  · linarith only [a, logBounds.1]
  · linarith only [b, logBounds.1]
  · intro f hspan
    exact lt_of_le_of_lt (h.2 ⟨f, hspan, rfl⟩) (by linarith only [logBounds.2])
  · linarith only [c, logBounds.1]

end
end SelectorMargin
