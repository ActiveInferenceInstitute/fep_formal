import RangeCore
import ProductComparison
import VariableChannel

/-!
# All flip probabilities, two preference constraints

A fair hidden bit and a fair first report generate a second report by
parity and an independent flip. The separate preferences stay fair. The
pair preference may vary in the normalized ratio box, with its two
marginals either unconstrained or both fixed to uniform. All logs are natural.
-/

namespace NoiseRange
open PreferenceBounds VariableChannel RangeCore ProductComparison InformationTheory FEP
noncomputable section

private theorem scaled_log (x : ℝ) :
    klFun (2*x) = 2*x*(Real.log 2 + Real.log x) + 1 - 2*x := by
  by_cases h : x = 0
  · simp [h, klFun_zero]
  rw [klFun_apply,Real.log_mul (by norm_num) h]

theorem signal_as_divergence (e : ℝ) :
    signal e = (klFun (2*e) + klFun (2*(1-e))) / 2 := by
  rw [scaled_log, scaled_log, signal]
  ring

theorem signal_bounds {e : ℝ} (he : e ∈ Set.Icc (0:ℝ) 1) :
    signal e ∈ Set.Icc 0 (Real.log 2) := by
  obtain ⟨h0,h1⟩ := he
  have hr : 0 ≤ 1-e := by linarith
  constructor
  · rw [signal_as_divergence]
    exact div_nonneg (add_nonneg (klFun_nonneg (by positivity)) (klFun_nonneg (by positivity))) (by norm_num)
  unfold signal
  linarith [mul_nonpos_of_nonneg_of_nonpos h0 (Real.log_nonpos h0 h1),
    mul_nonpos_of_nonneg_of_nonpos hr (Real.log_nonpos hr (by linarith))]

theorem zero_iff_fair {e : ℝ} (he : e ∈ Set.Icc (0:ℝ) 1) :
    signal e = 0 ↔ e = 1/2 := by
  rw [signal_as_divergence]
  have h0 : 0 ≤ 2*e := by linarith [he.1]
  have h1 : 0 ≤ 2*(1-e) := by linarith [he.2]
  constructor
  · intro h
    have hz := (klFun_eq_zero_iff h0).mp (by linarith [klFun_nonneg h0, klFun_nonneg h1])
    linarith
  intro h
  rw [(klFun_eq_zero_iff h0).mpr (by linarith), (klFun_eq_zero_iff h1).mpr (by linarith)]
  norm_num

theorem lower_strict (m : Margins) (s : ℝ) :
    StrictAntiOn (lower m s) (Set.Ici 1) := by
  intro a ha b hb h
  have h1 : 1 ≤ b := hb
  have hl := Real.log_lt_log (leastProduct_pos m h1) (leastProduct_strictAntiOn m ha hb h)
  unfold lower
  linarith

variable {e : ℝ} (he : e ∈ Set.Icc (0:ℝ) 1) (m : Margins)

theorem cost_range {u : ℝ} (hu : 1 ≤ u) (g : ℝ) :
    (∃ p, Allowed m u p ∧ delta e he p = g) ↔
      g ∈ Set.Icc (lower m (signal e) u) (signal e) := by
  have key (p : FiniteLaw (Bool × Bool)) (hp : Allowed m u p) :
      delta e he p = signal e + Real.log (jointProduct p)/4 := by
    apply VariableChannel.four_delta_law
    intro w
    have h : 0 < 1/u := one_div_pos.mpr (by linarith)
    linarith [(hp.1 w).1]
  rw [← translated_range m hu (signal e) g]
  constructor
  · rintro ⟨p,h,rfl⟩
    exact ⟨p,h,(key p h).symm⟩
  rintro ⟨p,h,rfl⟩
  exact ⟨p,h,key p h⟩

/-- For each noise level, each constrained product family has one threshold on
the entire admissible ray. The bound eight is a convenient finite bracket. -/
theorem unique_zero (s : ℝ) (hs : s ∈ Set.Icc 0 (Real.log 2)) :
    ∃! u, 1 ≤ u ∧ lower m s u = 0 := by
  obtain ⟨u,hu,hz⟩ := first_zero_exists m hs
  exact ⟨u,⟨hu.1,hz⟩,fun _ h => (lower_strict m s).injOn h.1 hu.1 (h.2.trans hz.symm)⟩

def firstTie : ℝ := (unique_zero m (signal e) (signal_bounds he)).exists.choose

theorem firstTie_spec :
    1 ≤ firstTie he m ∧ lower m (signal e) (firstTie he m) = 0 :=
  (unique_zero m (signal e) (signal_bounds he)).exists.choose_spec

theorem tie_iff {u : ℝ} (hu : 1 ≤ u) :
    (∃ p, Allowed m u p ∧ delta e he p = 0) ↔ firstTie he m ≤ u := by
  obtain ⟨h,hz⟩ := firstTie_spec he m
  rw [cost_range he m hu, Set.mem_Icc, and_iff_left (signal_bounds he).1]
  constructor
  · intro h0
    by_contra! hn
    have hlt := lower_strict m (signal e) hu h hn
    linarith
  intro hle
  exact (lower_strict m (signal e)).antitoneOn h hu hle |>.trans hz.le

theorem reversal_iff {u : ℝ} (hu : 1 ≤ u) :
    (∃ p, Allowed m u p ∧ delta e he p < 0) ↔ firstTie he m < u := by
  obtain ⟨h,hz⟩ := firstTie_spec he m
  constructor
  · rintro ⟨p,hp,hn⟩
    have h0 := ((cost_range he m hu _).mp ⟨p,hp,rfl⟩).1.trans_lt hn
    by_contra! hle
    have hi := (lower_strict m (signal e)).antitoneOn hu h hle
    linarith
  intro hlt
  have h0 := (lower_strict m (signal e) h hu hlt).trans_eq hz
  obtain ⟨p,hp,heq⟩ := (cost_range he m hu _).mpr ⟨le_rfl,h0.le.trans (signal_bounds he).1⟩
  exact ⟨p,hp,heq.trans_lt h0⟩

theorem threshold_one_iff : firstTie he m = 1 ↔ e = 1/2 := by
  have h1 : lower m (signal e) 1 = signal e := by simp [lower,leastProduct_one]
  obtain ⟨h,hz⟩ := firstTie_spec he m
  rw [← zero_iff_fair he]
  constructor
  · intro heq
    rw [heq,h1] at hz
    exact hz
  intro hn
  exact (lower_strict m _).injOn h (by simp) (hz.trans (h1.trans hn).symm)

/-- For all non-fair flip probabilities, a nonempty interval of box sizes
admits a reversal only when the joint preference margins may move. -/
theorem strict_separation (hne : e ≠ 1/2) :
    firstTie he .free < firstTie he .fixed := by
  obtain ⟨hf,hf0⟩ := firstTie_spec he .free
  obtain ⟨hg,hg0⟩ := firstTie_spec he .fixed
  have hs : 1 < firstTie he .fixed :=
    lt_of_le_of_ne hg (Ne.symm (mt (threshold_one_iff he .fixed).mp hne))
  have hl := Real.log_lt_log (leastProduct_pos .free hg) (free_lt_fixed hs)
  by_contra! hle
  have h := (lower_strict .free (signal e)).antitoneOn hg hf hle
  unfold lower at h hf0 hg0
  linarith

theorem bracket : firstTie he m ∈ Set.Icc (1:ℝ) 8 := by
  obtain ⟨u,hu,h0⟩ := first_zero_exists m (signal_bounds he)
  obtain ⟨h,hz⟩ := firstTie_spec he m
  rw [(lower_strict m _).injOn h hu.1 (hz.trans h0.symm)]
  exact hu

theorem reversal_only_free {u : ℝ}
    (hu : u ∈ Set.Ioo (firstTie he .free) (firstTie he .fixed)) :
    (∃ p, Allowed .free u p ∧ delta e he p < 0) ∧
    (∀ p, Allowed .fixed u p → 0 < delta e he p) := by
  have h := (firstTie_spec he .free).1.trans hu.1.le
  refine ⟨(reversal_iff he .free h).mpr hu.1, ?_⟩
  intro p hp
  obtain ⟨hl,hz⟩ := firstTie_spec he .fixed
  have bound := lower_strict .fixed (signal e) h hl hu.2
  rw [hz] at bound
  exact bound.trans_le ((cost_range he .fixed h _).mp ⟨p,hp,rfl⟩).1

/-- Recover the old analytic cutoffs from the new noise-indexed family. -/
theorem quarter_cutoff (h : (1/4:ℝ) ∈ Set.Icc (0:ℝ) 1) :
    firstTie h m = cutoff m := by
  have eq (u : ℝ) (hu : 1 ≤ u) : firstTie h m ≤ u ↔ cutoff m ≤ u := by
    rw [← tie_iff h m hu,← PreferenceBounds.tie_iff m hu]
    simp only [quarter_delta]
  exact le_antisymm ((eq _ (cutoff_ge_one m)).mpr le_rfl)
    ((eq _ (firstTie_spec h m).1).mp le_rfl)

end
end NoiseRange
