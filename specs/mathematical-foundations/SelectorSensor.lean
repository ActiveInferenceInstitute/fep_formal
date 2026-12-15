import Frontier

/-!
# Two selectors with the same forecast and opposite plateau signs

Each selector acts on the initial state before the observation is drawn.
The fixed actions use that same prior. All scores use the same final logits.
Logarithms are natural. Costs omit only the common log partition.
-/

open FEP Robustness SelectorMargin
open HiddenTransition (allowed score)
open Frontier (rho wins)

namespace SelectorSensor
noncomputable section

inductive Mode where
  | clear
  | noisy

open Mode

/-- The three next states are D₀, D₁ and U, in this order. -/
def channel : FiniteKernel (Fin 3) (Fin 2) where
  mass := ![![1, 0], ![0, 1], ![1/2, 1/2]]
  nonneg s i := by fin_cases s <;> fin_cases i <;> norm_num
  sum_one s := by fin_cases s <;> norm_num [Fin.sum_univ_two]

def P : FiniteKernel (Fin 2) (Fin 3) := FiniteKernel.deterministic ![0, 2]
def Q : FiniteKernel (Fin 2) (Fin 3) := FiniteKernel.deterministic ![2, 1]

def pick : Mode → Fin 2 → ℝ
  | clear => ![1, 0]
  | noisy => ![0, 1]

def policy (m : Mode) : FiniteKernel (Fin 2) (Fin 3) :=
  choose P Q (pick m) (by intro i; cases m <;> fin_cases i <;> norm_num [pick, unit])

def x := P.predictive initial
def z := Q.predictive initial
def y (m : Mode) := (policy m).predictive initial

def logits : Fin 2 → ℝ := ![4 * Real.log 2, 0]
def model (m : Mode) := experiment channel x z (y m) logits

theorem transitions :
    initial.mass = ![1/2, 1/2] ∧ x.mass = ![1/2, 0, 1/2] ∧
    z.mass = ![0, 1/2, 1/2] ∧ (y clear).mass = ![1/2, 1/2, 0] ∧
    (y noisy).mass = ![0, 0, 1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> funext s <;> fin_cases s <;>
    norm_num [x, z, y, policy, choose, pick, P, Q, initial, FiniteKernel.predictive_mass,
      FiniteKernel.deterministic, Fin.sum_univ_two]

theorem predictions (m : Mode) :
    (model m).p.mass = ![3/4, 1/4] ∧ (model m).q.mass = ![1/4, 3/4] ∧
    (model m).r.mass = ![1/2, 1/2] := by
  obtain ⟨_, a, b, c, d⟩ := transitions
  cases m <;> refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
    norm_num [model, experiment, FiniteKernel.predictive_mass, channel,
      Fin.sum_univ_three, a, b, c, d]

theorem expectedAmbiguity :
    ambiguity channel x = Real.log 2 / 2 ∧ ambiguity channel z = Real.log 2 / 2 ∧
    ambiguity channel (y clear) = 0 ∧ ambiguity channel (y noisy) = Real.log 2 := by
  obtain ⟨_, a, b, c, d⟩ := transitions
  simp only [ambiguity, a, b, c, d, FiniteInformation.entropy, FiniteKernel.row, channel,
    Fin.sum_univ_three, Fin.sum_univ_two, Real.negMulLog_eq_neg]
  norm_num [logRecip]
  repeat' apply And.intro
  all_goals ring

/-- Fixed minus selected negative forecast entropy, common to both selectors. -/
def J := 3 * Real.log 3 / 4 - Real.log 2

def sign : Mode → ℝ
  | clear => 1
  | noisy => -1

def level (m : Mode) := J + sign m * Real.log 2 / 2

theorem entropyGaps (m : Mode) :
    negEntropy (model m).p - negEntropy (model m).r = J ∧
    negEntropy (model m).q - negEntropy (model m).r = J := by
  obtain ⟨a, b, c⟩ := predictions m
  norm_num [negEntropy, Fin.sum_univ_two, a, b, c, J, logRecip, Real.log_four_eq,
    Real.log_div (show (3 : ℝ) ≠ 0 by norm_num) (show (4 : ℝ) ≠ 0 by norm_num)]
  repeat' apply And.intro
  all_goals ring

theorem ambiguityGaps (m : Mode) :
    ambiguity channel x - ambiguity channel (y m) = sign m * Real.log 2 / 2 ∧
    ambiguity channel z - ambiguity channel (y m) = sign m * Real.log 2 / 2 := by
  obtain ⟨a, b, c, d⟩ := expectedAmbiguity
  cases m <;> simp only [a, b, c, d, sign] <;> constructor <;> ring

theorem scoreTerms (v : FiniteLaw (Fin 3)) :
    score channel v logits = negEntropy (channel.predictive v) + ambiguity channel v -
      4 * Real.log 2 * (channel.predictive v) 0 := by
  simp [score, cost, ambiguity, logits, Fin.sum_univ_two]

theorem baselines (m : Mode) :
    (model m).b₀ = level m - Real.log 2 ∧ (model m).b₁ = level m + Real.log 2 := by
  obtain ⟨ep, eq⟩ := entropyGaps m
  obtain ⟨ap, aq⟩ := ambiguityGaps m
  obtain ⟨p, q, r⟩ := predictions m
  have p₀ : (channel.predictive x) 0 = 3/4 := congrFun p 0
  have q₀ : (channel.predictive z) 0 = 1/4 := congrFun q 0
  have r₀ : (channel.predictive (y m)) 0 = 1/2 := congrFun r 0
  simp only [model, experiment] at ep eq ⊢
  rw [scoreTerms, scoreTerms, scoreTerms, p₀, q₀, r₀]
  unfold level
  constructor <;> linarith only [ep, eq, ap, aq]

/-- The forecast gap is strictly positive, but smaller than half the ambiguity
of U. Both inequalities reduce to comparing positive integers. -/
theorem logSigns : 0 < Real.log 2 ∧ 0 < J ∧ J < Real.log 2 / 2 := by
  have a := Real.log_lt_log (show 0 < (2 : ℝ) ^ 4 by norm_num)
    (show (2 : ℝ) ^ 4 < 3 ^ 3 by norm_num)
  have b := Real.log_lt_log (show 0 < (3 : ℝ) ^ 3 by norm_num)
    (show (3 : ℝ) ^ 3 < 2 ^ 6 by norm_num)
  rw [Real.log_pow, Real.log_pow] at a b
  norm_num at a b
  unfold J
  exact ⟨Real.log_pos (by norm_num), by linarith only [a], by linarith only [b]⟩

theorem oppositeLevels : 0 < level clear ∧ level noisy < 0 := by
  obtain ⟨a, b, c⟩ := logSigns
  simp only [level, sign]
  constructor <;> linarith only [a, b, c]

def cap := 4 * Real.log 2
def threshold := 3 * Real.log (4 / 3)
def margin (m : Mode) (L : ℝ) := level m - max (cap - L) 0 / 4
def increment (L : ℝ) : Fin 2 → ℝ := ![0, min L cap]

theorem thresholds :
    threshold = cap - 4 * level clear ∧ 0 < threshold ∧
    threshold < 2 * Real.log 2 ∧ 2 * Real.log 2 < cap := by
  obtain ⟨a, b, c⟩ := logSigns
  have eq : threshold = cap - 4 * level clear := by
    rw [threshold, Real.log_div (by norm_num) (by norm_num), Real.log_four_eq]
    unfold cap level J
    rw [sign]
    ring
  refine ⟨eq, ?_, ?_, ?_⟩ <;> simp only [eq, cap, level, sign] <;> linarith only [a, b, c]

theorem differences (m : Mode) (d : Fin 2 → ℝ) :
    first (model m) d = level m - (cap - (d 1 - d 0)) / 4 ∧
    second (model m) d = level m + (cap - (d 1 - d 0)) / 4 := by
  obtain ⟨p, q, r⟩ := predictions m
  obtain ⟨a, b⟩ := baselines m
  norm_num [first, second, delta, Fin.sum_univ_two, p, q, r, a, b, cap]
  constructor <;> ring

theorem commonFormula (m : Mode) (d : Fin 2 → ℝ) :
    common (model m) d = level m - |cap - (d 1 - d 0)| / 4 := by
  obtain ⟨a, b⟩ := differences m d
  rw [common, a, b]
  rcases le_total 0 (cap - (d 1 - d 0)) with h | h
  · rw [abs_of_nonneg h, min_eq_left (by linarith only [h])]
  · rw [abs_of_nonpos h, min_eq_right (by linarith only [h])]
    ring

theorem witness (m : Mode) {L : ℝ} (hL : 0 ≤ L) :
    allowed L (increment L) ∧ common (model m) (increment L) = margin m L := by
  have pos : 0 ≤ cap := by unfold cap; exact mul_nonneg (by norm_num) logSigns.1.le
  constructor
  · intro i
    fin_cases i
    · exact ⟨le_rfl, hL⟩
    · exact ⟨le_min hL pos, min_le_left _ _⟩
  · rw [commonFormula, margin]
    change level m - |cap - (min L cap - 0)| / 4 = _
    rw [sub_zero]
    rcases le_total L cap with le | le
    · rw [min_eq_left le, abs_of_nonneg (sub_nonneg.mpr le), max_eq_left (sub_nonneg.mpr le)]
    · rw [min_eq_right le, sub_self, abs_zero, max_eq_right (sub_nonpos.mpr le)]

theorem optimal (m : Mode) {L : ℝ} (hL : 0 ≤ L) :
    IsGreatest {v | ∃ d, boundedSpan L d ∧ common (model m) d = v} (margin m L) := by
  obtain ⟨hd, he⟩ := witness m hL
  refine ⟨⟨_, boxSpan hd, he⟩, ?_⟩
  rintro _ ⟨d, h, rfl⟩
  rw [commonFormula, margin]
  have h' : max (cap - L) 0 ≤ |cap - (d 1 - d 0)| :=
    max_le ((sub_le_sub_left (h 1 0) cap).trans (le_abs_self _)) (abs_nonneg _)
  linarith only [h']

theorem curve (m : Mode) {L : ℝ} (hL : 0 ≤ L) :
    rho (model m) L = level m - max (4 * Real.log 2 - L) 0 / 4 :=
  (Frontier.extremum (model m) hL).1.unique (optimal m hL)

theorem scientificOptimum (m : Mode) {L : ℝ} (hL : 0 ≤ L) :
    IsGreatest {v | ∃ d, boundedSpan L d ∧ advantage channel x z (y m) logits d = v}
      (margin m L) ∧
    IsLeast {v | ∃ t, unit t ∧ dual (model m) L t = v} (margin m L) := by
  have h : rho (model m) L = margin m L := curve m hL
  simp_rw [comparison]
  rw [← h]
  exact Frontier.extremum (model m) hL

theorem matchOnlyMidpoint (m : Mode) (t : ℝ) :
    (∀ i, (model m).r i = blend (model m) t i) ↔ t = 1/2 := by
  obtain ⟨p, q, r⟩ := predictions m
  constructor
  · intro h
    specialize h 0
    norm_num [blend, p, q, r] at h
    linarith only [h]
  · rintro rfl i
    fin_cases i <;> norm_num [blend, p, q, r]

theorem risingPart (m : Mode) {L : ℝ} (hL : 0 ≤ L) (h : L ≤ cap) :
    rho (model m) L = level m - (cap - L) / 4 := by
  have eq : rho (model m) L = margin m L := curve m hL
  rw [eq, margin, max_eq_left (sub_nonneg.mpr h)]

theorem plateau (m : Mode) {L : ℝ} (hL : 0 ≤ L) :
    rho (model m) L = level m ↔ cap ≤ L := by
  have eq : rho (model m) L = margin m L := curve m hL
  rw [eq, margin]
  constructor
  · intro h
    linarith only [h, le_max_left (cap - L) 0]
  · intro h
    rw [max_eq_right (sub_nonpos.mpr h)]
    ring

theorem onset (m : Mode) {L : ℝ} (hL : 0 ≤ L) :
    (∀ K, L ≤ K → rho (model m) K = rho (model m) L) ↔ cap ≤ L := by
  constructor
  · intro h
    by_contra! h'
    have eq := h cap h'.le
    have atCap := (plateau m (hL.trans h'.le)).mpr le_rfl
    exact h'.not_ge ((plateau m hL).mp (eq.symm.trans atCap))
  · intro h K hK
    exact ((plateau m (hL.trans hK)).mpr (h.trans hK)).trans ((plateau m hL).mpr h).symm

theorem clearSigns {L : ℝ} (hL : 0 ≤ L) :
    (rho (model clear) L < 0 ↔ L < threshold) ∧
    (rho (model clear) L = 0 ↔ L = threshold) ∧
    (0 < rho (model clear) L ↔ threshold < L) := by
  rcases le_total L cap with h | h
  · rw [risingPart clear hL h, thresholds.1]
    refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro g <;> linarith only [g]
  · rw [(plateau clear hL).mpr h]
    have a := oppositeLevels.1
    have b := (thresholds.2.2.1.trans thresholds.2.2.2).trans_le h
    refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro g <;> linarith only [a, b, g]

theorem clearStrict {L : ℝ} (hL : 0 ≤ L) :
    wins (model clear) L ↔ 3 * Real.log (4 / 3) < L :=
  (Frontier.wins_iff _ hL).trans (clearSigns hL).2.2

theorem noisyNegative {L : ℝ} (hL : 0 ≤ L) : rho (model noisy) L < 0 := by
  have eq : rho (model noisy) L = margin noisy L := curve noisy hL
  rw [eq, margin]
  exact lt_of_le_of_lt (sub_le_self _ (div_nonneg (le_max_right _ _) (by norm_num))) oppositeLevels.2

theorem noisyObstruction {L : ℝ} (hL : 0 ≤ L) (d : Fin 2 → ℝ) (hd : boundedSpan L d) :
    advantage channel x z (y noisy) logits d < 0 := by
  rw [comparison]
  exact lt_of_le_of_lt ((Frontier.extremum (model noisy) hL).1.2 ⟨d, hd, rfl⟩) (noisyNegative hL)

theorem noisyNever {L : ℝ} (hL : 0 ≤ L) : ¬ wins (model noisy) L :=
  fun h => (noisyNegative hL).not_gt ((Frontier.wins_iff _ hL).mp h)

theorem clearPhysical {L : ℝ} (hL : 0 ≤ L) :
    (∃ d, boundedSpan L d ∧ score channel (y clear) (logits + d) < score channel x (logits + d) ∧
      score channel (y clear) (logits + d) < score channel z (logits + d)) ↔
    3 * Real.log (4/3) < L := by
  rw [← clearStrict hL]
  unfold wins
  apply exists_congr
  intro d
  rw [← lt_min_iff, ← lt_min_iff]
  have h := comparison channel x z (y clear) logits d
  rw [advantage, common] at h
  change (_ ∧ _) ↔ _ ∧ 0 < min (first (model clear) d) (second (model clear) d)
  rw [show min (first (model clear) d) (second (model clear) d) = _ from h.symm,
    lt_min_iff, lt_min_iff, sub_pos, sub_pos]

/-- At the threshold the optimizing increment ties the first action.
It still ties if reused at a larger budget. Raising the second coordinate
further, up to the cap, gives the strict win proved by clearPhysical. -/
theorem tie :
    common (model clear) (increment threshold) = 0 ∧
    ¬ wins (model clear) threshold := by
  have pos := thresholds.2.1.le
  have eq : rho (model clear) threshold = margin clear threshold := curve clear pos
  refine ⟨(witness clear pos).2.trans (eq.symm.trans ((clearSigns pos).2.1.mpr rfl)), ?_⟩
  exact fun h => (lt_irrefl threshold) ((clearStrict pos).mp h)

/-- Omitting the forecast entropy term would incorrectly predict a tie. -/
theorem entropyControl :
    rho (model clear) (2 * Real.log 2) = J ∧ wins (model clear) (2 * Real.log 2) := by
  have h : 0 ≤ 2 * Real.log 2 := mul_nonneg (by norm_num) logSigns.1.le
  refine ⟨?_, (clearStrict h).mpr thresholds.2.2.1⟩
  rw [risingPart clear h thresholds.2.2.2.le, level, sign, cap]
  ring

/-- Span permits arbitrary shared shifts of the increment. Only the
difference between its coordinates is identified by optimality. -/
theorem optimizerIff (m : Mode) {L : ℝ} (hL : 0 ≤ L) (d : Fin 2 → ℝ)
    (hd : boundedSpan L d) :
    common (model m) d = rho (model m) L ↔ d 1 - d 0 = min L cap := by
  have h : rho (model m) L = margin m L := curve m hL
  rw [commonFormula, h, margin]
  rcases le_total L cap with le | le
  · rw [min_eq_left le, max_eq_left (sub_nonneg.mpr le),
      abs_of_nonneg (sub_nonneg.mpr ((hd 1 0).trans le))]
    constructor <;> intro he <;> linarith only [he]
  · rw [min_eq_right le, max_eq_right (sub_nonpos.mpr le)]
    constructor
    · intro he
      have eq : |cap - (d 1 - d 0)| = 0 := by linarith only [he]
      exact (sub_eq_zero.mp (abs_eq_zero.mp eq)).symm
    · intro he
      rw [he, sub_self, abs_zero]

theorem dualWitness (m : Mode) {L : ℝ} (hL : 0 ≤ L) :
    (L ≤ cap → Frontier.active (model m) L 1) ∧
    (cap ≤ L → Frontier.active (model m) L (1/2)) := by
  obtain ⟨p, q, r⟩ := predictions m
  obtain ⟨a, b⟩ := baselines m
  constructor
  · intro h
    refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [risingPart m hL h]
    norm_num [dual, tv, blend, Fin.sum_univ_two, p, q, r, a, b, cap]
    ring
  · intro h
    refine ⟨by norm_num [unit], ?_⟩
    rw [(plateau m hL).mpr h]
    norm_num [dual, tv, blend, Fin.sum_univ_two, p, q, r, a, b]
    ring

theorem thresholdWitness :
    first (model clear) (increment threshold) = 0 ∧
    second (model clear) (increment threshold) = 2 * level clear ∧
    0 < second (model clear) (increment threshold) := by
  have h := thresholds.2.2.1.trans thresholds.2.2.2
  obtain ⟨a, b⟩ := differences clear (increment threshold)
  rw [a, b]
  simp only [increment, Matrix.cons_val_zero, Matrix.cons_val_one, min_eq_left h.le]
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [thresholds.1, oppositeLevels.1]

/-- Both policies give the same outcome law for the same prior. The
different expected row entropies produce a gap at every logit vector. -/
theorem distinguishingScore (u : Fin 2 → ℝ) :
    channel.predictive (y clear) = channel.predictive (y noisy) ∧
    score channel (y noisy) u - score channel (y clear) u = Real.log 2 := by
  have eq : channel.predictive (y clear) = channel.predictive (y noisy) :=
    FiniteLaw.ext_mass ((predictions clear).2.2.trans (predictions noisy).2.2.symm)
  refine ⟨eq, ?_⟩
  have formula (v) : score channel v u = negEntropy (channel.predictive v) +
      ambiguity channel v - ∑ i, u i * (channel.predictive v) i := rfl
  rw [formula, formula, eq, expectedAmbiguity.2.2.1, expectedAmbiguity.2.2.2]
  ring

theorem differentFromCoin (m : Mode) (w : HiddenTransition.Weight) :
    ¬ linearCase w channel x z (y m) := by
  rintro ⟨_, eq⟩
  obtain ⟨a, b, c, d⟩ := expectedAmbiguity
  rw [a, b] at eq
  cases m
  · rw [c] at eq
    linarith only [eq, logSigns.1]
  · rw [d] at eq
    linarith only [eq, logSigns.1]

theorem marginContrast {L : ℝ} (hL : 0 ≤ L) :
    rho (model clear) L - rho (model noisy) L = Real.log 2 := by
  rw [curve clear hL, curve noisy hL, level, level, sign, sign]
  ring

end
end SelectorSensor
