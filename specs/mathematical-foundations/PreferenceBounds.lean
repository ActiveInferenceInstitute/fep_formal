import FepSketches.finite_information

/-!
# Sharp products on a normalized four-entry preference box

The entries are likelihood ratios against the uniform preference, in row-major
order. Their sum is four. The fixed case additionally preserves both marginals.
The proof uses elementary symmetric sums, without a vertex enumeration oracle.
-/

namespace PreferenceBounds
noncomputable section

inductive Margins where
  | free
  | fixed
  deriving DecidableEq

/-- Ratio box, normalization, and (optionally) uniform row and column marginals. -/
structure Admissible (m : Margins) (u a b c d : ℝ) : Prop where
  total : a + b + c + d = 4
  first : a ∈ Set.Icc (1 / u) u
  second : b ∈ Set.Icc (1 / u) u
  third : c ∈ Set.Icc (1 / u) u
  fourth : d ∈ Set.Icc (1 / u) u
  marginals : m = .fixed → a + b = 2 ∧ c + d = 2 ∧ a + c = 2 ∧ b + d = 2

/-- Least feasible product. The free extremizer changes at three. -/
def leastProduct (m : Margins) (u : ℝ) : ℝ :=
  match m with
  | .free => if u ≤ 3 then (4 - u - 2 / u) / u else (4 - 3 / u) / u ^ 3
  | .fixed => ((2 - 1 / u) / u) ^ 2

/-- Four times the cost gap is the log of a constant times the ratio product. -/
def gap (a b c d : ℝ) : ℝ := Real.log (27 / 16 * (a * b * c * d)) / 4

def leastGap (m : Margins) (u : ℝ) : ℝ := Real.log (27 / 16 * leastProduct m u) / 4

variable {u a b c d : ℝ} {m : Margins}

theorem box_one (hu : 1 ≤ u) : (1 : ℝ) ∈ Set.Icc (1 / u) u :=
  ⟨(div_le_iff₀ (by linarith : 0 < u)).mpr (by linarith), hu⟩

theorem uniform (m : Margins) (hu : 1 ≤ u) : Admissible m u 1 1 1 1 :=
  ⟨by norm_num, box_one hu, box_one hu, box_one hu, box_one hu, by norm_num⟩

theorem Admissible.positive (h : Admissible m u a b c d) (hu : 1 ≤ u) :
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d := by
  have hl : 0 < 1 / u := one_div_pos.mpr (by linarith)
  exact ⟨hl.trans_le h.first.1, hl.trans_le h.second.1, hl.trans_le h.third.1,
    hl.trans_le h.fourth.1⟩

theorem Admissible.product_pos (h : Admissible m u a b c d) (hu : 1 ≤ u) :
    0 < a * b * c * d := by
  obtain ⟨ha, hb, hc, hd⟩ := h.positive hu
  positivity

theorem product_upper (hu : 1 ≤ u) (h : Admissible m u a b c d) :
    a * b * c * d ≤ 1 := by
  obtain ⟨ha, hb, hc, hd⟩ := h.positive hu
  have h₁ : a * b ≤ ((a + b) / 2) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have h₂ : c * d ≤ ((c + d) / 2) ^ 2 := by nlinarith [sq_nonneg (c - d)]
  have h₃ : (a + b) / 2 * ((c + d) / 2) ≤ 1 := by
    rw [show c + d = 4 - (a + b) by linarith [h.total]]
    nlinarith [sq_nonneg (a + b - 2)]
  rw [mul_assoc (a*b) c d]
  refine (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans ?_
  rw [← mul_pow]
  simpa using pow_le_pow_left₀ (by positivity) h₃ 2

/- Subtract the common floor from each entry. For nonnegative remainders
bounded by M, the pair sum dominates M times the excess of the sum over M. -/
private theorem pairs {x y z w M : ℝ}
    (hx : x ∈ Set.Icc 0 M) (hy : y ∈ Set.Icc 0 M)
    (hz : z ∈ Set.Icc 0 M) (hw : w ∈ Set.Icc 0 M) :
    M * (x + y + z + w - M) ≤ x*y + (x+y)*z + (x+y+z)*w := by
  have hxy : 0 ≤ x*y := mul_nonneg hx.1 hy.1
  have hz' : 0 ≤ (x+y)*z := mul_nonneg (add_nonneg hx.1 hy.1) hz.1
  rcases le_total (x+y+z) M with h | h
  · linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hw.2)]
  have h₃ : M * (x+y+z-M) ≤ x*y+(x+y)*z := by
    rcases le_total (x+y) M with h₂ | h₂
    · linarith [mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr hz.2)]
    · linarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2),
        mul_nonneg (sub_nonneg.mpr h₂) hz.1]
  linarith [mul_nonneg (sub_nonneg.mpr h) hw.1]

private theorem expand_lower {x y z w l : ℝ}
    (hl : 0 ≤ l) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    l^3*(l+x+y+z+w) + l^2*(x*y+(x+y)*z+(x+y+z)*w) ≤
      (l+x)*(l+y)*(l+z)*(l+w) := by
  have h : 0 ≤ l*(x*y*z + x*y*w + x*z*w + y*z*w) + x*y*z*w := by positivity
  linarith only [h]

/-- Both free lower bounds follow from the same expansion. -/
theorem free_inequalities (hu : 1 ≤ u) (h : Admissible m u a b c d) :
    (4 - u - 2/u)/u ≤ a*b*c*d ∧ (4 - 3/u)/u^3 ≤ a*b*c*d := by
  have pu : 0 < u := by linarith
  let l := 1 / u
  have hl : 0 ≤ l := by dsimp [l]; positivity
  have box {x : ℝ} (h' : x ∈ Set.Icc l u) : x-l ∈ Set.Icc 0 (u-l) :=
    ⟨sub_nonneg.mpr h'.1, sub_le_sub_right h'.2 l⟩
  have ha := box h.first
  have hb := box h.second
  have hc := box h.third
  have hd := box h.fourth
  have H := expand_lower hl ha.1 hb.1 hc.1 hd.1
  simp only [add_sub_cancel] at H
  have L := pairs ha hb hc hd
  rw [show a-l+(b-l)+(c-l)+(d-l) = 4-4*l by linarith [h.total]] at L
  rw [show a+(b-l)+(c-l)+(d-l) = 4-3*l by linarith [h.total]] at H
  constructor
  · have identity : (4-u-2/u)/u = l^3*(4-3*l)+l^2*((u-l)*(4-4*l-(u-l))) := by
      dsimp [l]
      field_simp
      ring
    rw [identity]
    exact (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left L (sq_nonneg l))).trans H
  · have identity : (4-3/u)/u^3 = l^3*(4-3*l) := by dsimp [l]; ring
    rw [identity]
    refine le_trans (le_add_of_nonneg_right ?_) H
    have := ha.1
    have := hb.1
    have := hc.1
    have := hd.1
    positivity

/-- With both margins fixed the whole table is determined by the first entry. -/
theorem fixed_table (h : Admissible .fixed u a b c d) :
    b = 2-a ∧ c = 2-a ∧ d = a := by
  obtain ⟨h₁,h₂,h₃,_⟩ := h.marginals rfl
  constructor
  · linarith
  constructor <;> linarith

theorem product_lower (hu : 1 ≤ u) (h : Admissible m u a b c d) :
    leastProduct m u ≤ a*b*c*d := by
  cases m with
  | free =>
    simp only [leastProduct]
    split
    · exact (free_inequalities hu h).1
    · exact (free_inequalities hu h).2
  | fixed =>
    obtain ⟨hb,hc,hd⟩ := fixed_table h
    subst b c d
    have h₁ : 0 ≤ (2-1/u)/u := div_nonneg (by linarith [(box_one hu).1]) (by linarith)
    have h₂ : (2-1/u)/u ≤ a*(2-a) := by
      rw [div_eq_mul_one_div (2-1/u)]
      linarith [mul_nonneg (sub_nonneg.mpr h.first.1) (sub_nonneg.mpr h.second.1)]
    calc
      _ ≤ (a*(2-a))^2 := pow_le_pow_left₀ h₁ h₂ 2
      _ = _ := by ring

/-- Inverse ratios lie below their reflected value, which is still below u. -/
private theorem reflected (hu : 1 ≤ u) : 2 - 1/u ∈ Set.Icc (1 / u) u := by
  constructor
  · linarith [(box_one hu).1]
  · have h : 2-u ≤ 1/u := (le_div_iff₀ (by linarith : 0 < u)).mpr (by
      nlinarith [sq_nonneg (u-1)])
    linarith

/-- The three witnesses include the singleton at u = 1 and the junction at u = 3. -/
theorem minimum_exists (m : Margins) (hu : 1 ≤ u) :
    ∃ a b c d, Admissible m u a b c d ∧ a*b*c*d = leastProduct m u := by
  have pu : 0 < u := by linarith
  have lu : 1/u ≤ u := (box_one hu).1.trans hu
  have l : 1/u ∈ Set.Icc (1 / u) u := ⟨le_rfl, lu⟩
  cases m with
  | free =>
    by_cases h : u ≤ 3
    · have h₁ : 3/u ≤ 4-u := (div_le_iff₀ pu).mpr (by
        nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h)])
      have h₂ : 4-u-2/u ∈ Set.Icc (1/u) u := by
        constructor <;> linarith [ (reflected hu).2, show 2/u = 2*(1/u) by ring,
          show 3/u = 3*(1/u) by ring ]
      refine ⟨u, 4-u-2/u, 1/u, 1/u, ⟨by ring, ⟨lu, le_rfl⟩, h₂, l, l, by simp⟩, ?_⟩
      simp only [leastProduct, ite_eq_left h]
      field_simp
    · have h₁ : 4-u ≤ 3/u := (le_div_iff₀ pu).mpr (by
        nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (le_of_not_ge h))])
      have h₂ : 4-3/u ∈ Set.Icc (1/u) u := by
        constructor <;> linarith [(box_one hu).1, show 3/u = 3*(1/u) by ring]
      refine ⟨4-3/u, 1/u, 1/u, 1/u, ⟨by ring, h₂, l, l, l, by simp⟩, ?_⟩
      simp only [leastProduct, ite_eq_right h]
      ring
  | fixed =>
    exact ⟨1/u, 2-1/u, 2-1/u, 1/u,
      ⟨by ring, l, reflected hu, reflected hu, l, by intro; exact ⟨by ring, by ring, by ring, by ring⟩⟩,
      by simp only [leastProduct]; ring⟩

theorem leastProduct_pos (m : Margins) (hu : 1 ≤ u) : 0 < leastProduct m u := by
  obtain ⟨a,b,c,d,h,r⟩ := minimum_exists m hu
  exact r ▸ h.product_pos hu

theorem sharp_bounds (hu : 1 ≤ u) (h : Admissible m u a b c d) :
    gap a b c d ∈ Set.Icc (leastGap m u) (Real.log (27 / 16) / 4) := by
  have hp := leastProduct_pos m hu
  have hq := h.product_pos hu
  constructor
  · exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left (product_lower hu h) (by norm_num))) (by norm_num)
  · exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
      (mul_le_of_le_one_right (by norm_num) (product_upper hu h))) (by norm_num)

private def mix (t x : ℝ) : ℝ := (1-t)*x + t

private theorem segment (hu : 1 ≤ u) (h : Admissible m u a b c d)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Admissible m u (mix t a) (mix t b) (mix t c) (mix t d) := by
  have box {x : ℝ} (hx : x ∈ Set.Icc (1 / u) u) : mix t x ∈ Set.Icc (1/u) u := by
    have hp := sub_nonneg.mpr ht.2
    unfold mix
    constructor
    · linarith only [mul_le_mul_of_nonneg_left hx.1 hp,
        mul_le_mul_of_nonneg_left (box_one hu).1 ht.1]
    · linarith only [mul_le_mul_of_nonneg_left hx.2 hp,
        mul_le_mul_of_nonneg_left hu ht.1]
  refine ⟨?_,box h.first,box h.second,box h.third,box h.fourth,?_⟩
  · unfold mix
    linarith only [congrArg (fun s : ℝ => (1-t)*s) h.total]
  · intro hm
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h.marginals hm
    have two {x y : ℝ} (hxy : x+y = 2) : mix t x + mix t y = 2 := by
      unfold mix
      linarith only [congrArg (fun s : ℝ => (1-t)*s) hxy]
    exact ⟨two h₁,two h₂,two h₃,two h₄⟩

/-- Every gap between the extremal costs occurs on a segment of feasible preferences. -/
theorem gap_range (m : Margins) (hu : 1 ≤ u) (g : ℝ) :
    (∃ a b c d, Admissible m u a b c d ∧ gap a b c d = g) ↔
      g ∈ Set.Icc (leastGap m u) (Real.log (27 / 16) / 4) := by
  constructor
  · rintro ⟨a,b,c,d,h,rfl⟩
    exact sharp_bounds hu h
  intro hg
  obtain ⟨a,b,c,d,h,hmin⟩ := minimum_exists m hu
  let f := fun t : ℝ => gap (mix t a) (mix t b) (mix t c) (mix t d)
  have hc : ContinuousOn f (Set.Icc 0 1) := by
    unfold f gap
    apply ContinuousOn.div_const
    apply ContinuousOn.log
    · unfold mix
      fun_prop
    · intro t ht
      have hp := (segment hu h ht).product_pos hu
      exact (mul_pos (by norm_num : (0 : ℝ) < 27 / 16) hp).ne'
  have h₀ : f 0 = leastGap m u := by simp [f, gap, mix, hmin, leastGap]
  have h₁ : f 1 = Real.log (27/16)/4 := by simp [f, gap, mix]
  rw [← h₀, ← h₁] at hg
  obtain ⟨t, ht, htg⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hc hg
  exact ⟨_,_,_,_,segment hu h ht,htg⟩

end
end PreferenceBounds

#print axioms PreferenceBounds.box_one
#print axioms PreferenceBounds.uniform
#print axioms PreferenceBounds.Admissible.positive
#print axioms PreferenceBounds.Admissible.product_pos
#print axioms PreferenceBounds.product_upper
#print axioms PreferenceBounds.free_inequalities
#print axioms PreferenceBounds.fixed_table
#print axioms PreferenceBounds.product_lower
#print axioms PreferenceBounds.minimum_exists
#print axioms PreferenceBounds.leastProduct_pos
#print axioms PreferenceBounds.sharp_bounds
#print axioms PreferenceBounds.gap_range
