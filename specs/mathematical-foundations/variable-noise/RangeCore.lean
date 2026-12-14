import PreferenceCosts

/-!
# Translated costs and first ties
The four normalized preferences and the constrained products are those
of PreferenceBounds. A signal in [0,log 2] translates the log-product cost.
-/
namespace RangeCore
open FEP PreferenceBounds
noncomputable section

def jointProduct (p : FiniteLaw (Bool × Bool)) :=
  4 * p (false,false) * (4 * p (false,true)) *
    (4 * p (true,false)) * (4 * p (true,true))

def lower (m : Margins) (s u : ℝ) := s + Real.log (leastProduct m u) / 4

theorem translate {m : Margins} {u : ℝ} (hu : 1 ≤ u)
    {p : FiniteLaw (Bool × Bool)} (h : Allowed m u p) (s : ℝ) :
    s + Real.log (jointProduct p) / 4 =
      PreferenceChannel.delta p + (s - Real.log (27/16) / 4) := by
  have hp : 0 < jointProduct p := ((allowed_iff m u p).mp h).product_pos hu
  unfold jointProduct at hp
  rw [cost_gap hu h, gap, Real.log_mul (by norm_num : (27:ℝ)/16 ≠ 0) hp.ne']
  unfold jointProduct
  ring

theorem translated_range (m : Margins) {u : ℝ} (hu : 1 ≤ u) (s g : ℝ) :
    (∃ p, Allowed m u p ∧ s + Real.log (jointProduct p) / 4 = g) ↔
      g ∈ Set.Icc (lower m s u) s := by
  have hp := leastProduct_pos m hu
  have aux := cost_range m hu (g - (s - Real.log (27/16) / 4))
  rw [Set.mem_Icc, leastGap, Real.log_mul (by norm_num : (27:ℝ)/16 ≠ 0) hp.ne'] at aux
  rw [Set.mem_Icc, lower]
  constructor
  · rintro ⟨p,h,hg⟩
    rw [translate hu h] at hg
    obtain ⟨ha,hb⟩ := aux.mp ⟨p,h,by linarith⟩
    constructor <;> linarith
  rintro ⟨ha,hb⟩
  obtain ⟨p,h,hg⟩ := aux.mpr (by constructor <;> linarith)
  exact ⟨p,h,by rw [translate hu h]; linarith⟩

theorem left_continuity (m : Margins) :
    ContinuousOn (leastProduct m) (Set.Icc (1:ℝ) 3) := by
  have hn : ∀ x ∈ Set.Icc (1:ℝ) 3, x ≠ 0 := fun x hx => ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1)
  cases m with
  | free =>
    have hc : ContinuousOn (fun x : ℝ => (4 - x - 2 / x) / x) (Set.Icc 1 3) :=
      ((continuousOn_const.sub continuousOn_id).sub
        (continuousOn_const.div continuousOn_id hn)).div continuousOn_id hn
    exact hc.congr fun _ hx => ite_eq_left hx.2
  | fixed =>
    exact (((continuousOn_const.sub (continuousOn_const.div continuousOn_id hn)).div
      continuousOn_id hn).pow 2)

theorem right_continuity (m : Margins) :
    ContinuousOn (leastProduct m) (Set.Icc (3:ℝ) 8) := by
  have hn : ∀ x ∈ Set.Icc (3:ℝ) 8, x ≠ 0 := fun x hx => ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 3) hx.1)
  cases m with
  | free =>
    have hc : ContinuousOn (fun x : ℝ => (4 - 3 / x) / x ^ 3) (Set.Icc 3 8) :=
      (continuousOn_const.sub (continuousOn_const.div continuousOn_id hn)).div
        (continuousOn_id.pow 3) (fun x hx => pow_ne_zero 3 (hn x hx))
    apply hc.congr
    intro x hx
    rcases hx.1.eq_or_lt with h|h
    · subst x; norm_num [leastProduct]
    exact ite_eq_right (not_le.mpr h)
  | fixed =>
    exact (((continuousOn_const.sub (continuousOn_const.div continuousOn_id hn)).div
      continuousOn_id hn).pow 2)

theorem first_zero_exists (m : Margins) {s : ℝ} (hs : s ∈ Set.Icc 0 (Real.log 2)) :
    ∃ u ∈ Set.Icc (1:ℝ) 8, lower m s u = 0 := by
  have h1 : 0 ≤ lower m s 1 := by
    have h : leastProduct m 1 = 1 := by cases m <;> norm_num [leastProduct]
    simpa [lower,h] using hs.1
  have h8 : lower m s 8 < 0 := by
    have hl : leastProduct m 8 < (2 ^ 4 : ℝ)⁻¹ := by cases m <;> norm_num [leastProduct]
    have hk := Real.log_lt_log (leastProduct_pos m (by norm_num : (1:ℝ) ≤ 8)) hl
    rw [Real.log_inv,Real.log_pow] at hk
    norm_num at hk
    unfold lower
    linarith [hs.2]
  rcases le_total (lower m s 3) 0 with h|h
  · have hc : ContinuousOn (lower m s) (Set.Icc (1:ℝ) 3) :=
      continuousOn_const.add (((left_continuity m).log
        (fun _ hx => (leastProduct_pos m hx.1).ne')).div_const 4)
    obtain ⟨u,hu,e⟩ := intermediate_value_Icc' (by norm_num : (1:ℝ) ≤ 3) hc ⟨h,h1⟩
    exact ⟨u,⟨hu.1,hu.2.trans (by norm_num)⟩,e⟩
  have hc : ContinuousOn (lower m s) (Set.Icc (3:ℝ) 8) :=
    continuousOn_const.add (((right_continuity m).log
      (fun _ hx => (leastProduct_pos m (le_trans (by norm_num : (1:ℝ) ≤ 3) hx.1)).ne')).div_const 4)
  obtain ⟨u,hu,e⟩ := intermediate_value_Icc' (by norm_num : (3:ℝ) ≤ 8) hc ⟨h8.le,h⟩
  exact ⟨u,⟨le_trans (by norm_num) hu.1,hu.2⟩,e⟩

end
end RangeCore
