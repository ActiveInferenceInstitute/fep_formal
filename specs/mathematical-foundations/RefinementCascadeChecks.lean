import RefinementCascade

/-! A decodable split with an arbitrarily large imbalance in cell size. -/

open FEP FEP.ActiveInference FEP.FiniteInformation FEP.ControlledMarkov
  FEP.PreferenceCorrection FEP.PolicyDistortion FEP.ConditionalRefinement
  FEP.RefinementCascade ObservationLoss

namespace RefinementCascadeChecks
noncomputable section

def coin : FiniteKernel Unit Bool where
  mass _ _ := 1 / 2
  nonneg _ _ := by norm_num
  sum_one _ := by norm_num

def start : FiniteLaw Unit := FiniteLaw.pointMass ()

variable (T : Type) [Fintype T] [Nonempty T]

/-- False stays a singleton. True is split into as many labels as T has. -/
def split : FiniteKernel Bool (Option T) where
  mass b z := if b then z.elim 0 (FiniteLaw.uniform : FiniteLaw T).mass
    else z.elim 1 (fun _ => 0)
  nonneg b z := by
    cases b <;> cases z <;> simp [FiniteLaw.uniform]
  sum_one b := by
    cases b <;> simp [Fintype.sum_option, FiniteLaw.uniform]

private theorem split_decodes : Decodes (split T) Option.isSome := by
  intro b z
  cases b <;> cases z <;> simp [split]

private theorem split_entropy (b : Bool) :
    entropy ((split T).row b) = if b then Real.log (Fintype.card T) else 0 := by
  cases b
  · simp [entropy, Fintype.sum_option, FiniteKernel.row, split]
  · have he := (entropy_eq_log_card_iff (FiniteLaw.uniform : FiniteLaw T)).mpr rfl
    simpa [entropy, Fintype.sum_option, FiniteKernel.row, split] using he

private theorem middle : corrected start coin = fairBoolLaw := by
  apply FiniteLaw.ext_mass
  funext z
  simp [corrected, tilted, boltzmannPosterior, boltzmannWeight, boltzmannPartition,
    start, FiniteLaw.pointMass, coin, fairBoolLaw, FiniteKernel.row]

def two : Chain 2 start ((split T).comp coin) (corrected (corrected start coin) (split T))
    (logNormalizer start coin + logNormalizer (corrected start coin) (split T)) :=
  .step start coin (fun _ => ()) (fun _ _ _ => Subsingleton.elim _ _)
    (.single _ _ _ (split_decodes T))

theorem exact_gap :
    finiteKL (corrected start ((split T).comp coin)) (corrected (corrected start coin) (split T)) =
      Real.log ((Fintype.card T + 1 : ℝ) / 2) - Real.log (Fintype.card T) / 2 := by
  have one (Y : Type) [Fintype Y] (K : FiniteKernel Unit Y) :
      logNormalizer start K = entropy (K.row ()) := by
    simp [logNormalizer, boltzmannPartition, boltzmannWeight, start, FiniteLaw.pointMass]
  have twoCost : logNormalizer fairBoolLaw (split T) =
      Real.log ((Fintype.card T + 1 : ℝ) / 2) := by
    simp only [logNormalizer, boltzmannPartition, boltzmannWeight, Fintype.sum_bool,
      split_entropy, neg_neg, ite_true, Bool.false_eq_true, ite_false, Real.exp_zero,
      Real.exp_log (show 0 < (Fintype.card T : ℝ) by positivity)]
    congr 1
    change 1 / 2 * _ + 1 / 2 * _ = _
    ring
  rw [← gap_eq_kl (two T), one, one, middle, twoCost,
    entropy_comp coin (split T) Option.isSome (split_decodes T) ()]
  simp only [conditionalEntropy, Fintype.sum_bool, split_entropy]
  norm_num [FiniteKernel.row, coin]
  ring

/-- For any target gap a finite alphabet suffices. -/
theorem unbounded (a : ℝ) :
    ∃ (T : Type) (_ : Fintype T) (_ : Nonempty T),
      a < finiteKL (corrected start ((split T).comp coin))
        (corrected (corrected start coin) (split T)) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp (2 * (a + Real.log 2)))
  have hpos : 0 < (n : ℝ) := (Real.exp_pos _).trans hn
  have : NeZero n := ⟨(Nat.cast_pos.mp hpos).ne'⟩
  refine ⟨Fin n, inferInstance, inferInstance, ?_⟩
  rw [exact_gap, Fintype.card_fin, Real.log_div (by positivity) (by norm_num)]
  have ha := (Real.lt_log_iff_exp_lt hpos).mpr hn
  have hb := Real.log_lt_log hpos (show (n : ℝ) < n + 1 by linarith)
  linarith

end
end RefinementCascadeChecks

#print axioms FEP.RefinementCascade.decoder
#print axioms FEP.RefinementCascade.stagewise
#print axioms FEP.RefinementCascade.stagewise_efe
#print axioms FEP.RefinementCascade.gap_eq_kl
#print axioms FEP.RefinementCascade.gap_nonneg
#print axioms FEP.RefinementCascade.gap_eq_sum
#print axioms FEP.RefinementCascade.length_penalties
#print axioms FEP.RefinementCascade.penalties_nonneg
#print axioms FEP.RefinementCascade.gap_zero_iff_balanced
#print axioms FEP.RefinementCascade.corrected_iff_balanced
#print axioms FEP.RefinementCascade.entropy_le_width
#print axioms FEP.RefinementCascade.cost_le_width
#print axioms FEP.RefinementCascade.gap_le_width

#print axioms RefinementCascadeChecks.exact_gap
#print axioms RefinementCascadeChecks.unbounded
