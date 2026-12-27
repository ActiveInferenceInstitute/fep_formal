import Std

/-!
# Finite stochastic report sufficiency and stability

A finite scaled report channel assigns nonnegative integer weights to report
cells for each outcome, with a common positive denominator `scale` (the row
weights sum to `scale`). Scores are kept in scaled integer units so the whole
development is exact natural-number arithmetic.

The exact preservation criterion is a conditional-expectation equation: for a
fixed report preference `v`, the reported score equals the original scaled
score for every nonnegative integer policy weight precisely when every outcome's
channel-weighted report preference equals `scale * s y`.
-/

namespace FEP.StochasticReport

universe uY uX

structure FiniteChannel (Y : Type uY) (X : Type uX) where
  outcomes : List Y
  reports : List X
  outcomes_nodup : outcomes.Nodup
  reports_nodup : reports.Nodup
  channel : Y → X → Nat
  scale : Nat
  scale_pos : 0 < scale
  row_sum : ∀ y ∈ outcomes, (reports.map (fun x => channel y x)).sum = scale

/-- Channel-weighted preference at one outcome (scaled by the channel denominator). -/
def conditionalScore {Y : Type uY} {X : Type uX}
    (r : FiniteChannel Y X) (v : X → Nat) (y : Y) : Nat :=
  (r.reports.map (fun x => r.channel y x * v x)).sum

def originalScore {Y : Type uY} {X : Type uX}
    (r : FiniteChannel Y X) (w : Y → Nat) (s : Y → Nat) : Nat :=
  (r.outcomes.map (fun y => w y * (r.scale * s y))).sum

def reportedScore {Y : Type uY} {X : Type uX}
    (r : FiniteChannel Y X) (w : Y → Nat) (v : X → Nat) : Nat :=
  (r.outcomes.map (fun y => w y * conditionalScore r v y)).sum

def totalWeight {Y : Type uY} {X : Type uX}
    (r : FiniteChannel Y X) (w : Y → Nat) : Nat :=
  (r.outcomes.map w).sum

def natAbsDiff (a b : Nat) : Nat :=
  (a - b) + (b - a)

private theorem natAbsDiff_le_iff (a b δ : Nat) :
    natAbsDiff a b ≤ δ ↔ a ≤ b + δ ∧ b ≤ a + δ := by
  unfold natAbsDiff
  rcases Nat.le_total a b with hab | hba
  · rw [Nat.sub_eq_zero_of_le hab, Nat.zero_add]
    constructor
    · intro h
      exact ⟨Nat.le_trans hab (Nat.le_add_right b δ),
        (Nat.sub_le_iff_le_add').mp h⟩
    · intro h
      exact (Nat.sub_le_iff_le_add').mpr h.2
  · rw [Nat.sub_eq_zero_of_le hba, Nat.add_zero]
    constructor
    · intro h
      exact ⟨(Nat.sub_le_iff_le_add').mp h,
        Nat.le_trans hba (Nat.le_add_right a δ)⟩
    · intro h
      exact (Nat.sub_le_iff_le_add').mpr h.1

private theorem natAbsDiff_le_left {a b δ : Nat} (h : natAbsDiff a b ≤ δ) :
    a ≤ b + δ :=
  ((natAbsDiff_le_iff a b δ).mp h).1

private theorem natAbsDiff_le_right {a b δ : Nat} (h : natAbsDiff a b ≤ δ) :
    b ≤ a + δ :=
  ((natAbsDiff_le_iff a b δ).mp h).2

private theorem sum_map_zero {Y : Type uY} (f : Y → Nat) (ys : List Y)
    (h : ∀ y ∈ ys, f y = 0) : (ys.map f).sum = 0 := by
  induction ys with
  | nil => simp
  | cons y rest ih =>
      simp [h y (by simp), ih (fun z hz => h z (by simp [hz]))]

private theorem sum_map_unique {Y : Type uY} [DecidableEq Y] (ys : List Y) (y : Y)
    (hnd : ys.Nodup) (hy : y ∈ ys) (f : Y → Nat)
    (hzero : ∀ z ∈ ys, z ≠ y → f z = 0) :
    (ys.map f).sum = f y := by
  induction ys with
  | nil => cases hy
  | cons head rest ih =>
      rcases List.nodup_cons.mp hnd with ⟨hheadNotMem, hrestNodup⟩
      rcases List.mem_cons.mp hy with hheadEq | hrestMem
      · subst hheadEq
        have hvals : (rest.map f).sum = 0 := by
          apply sum_map_zero
          intro z hz
          exact hzero z (by simp [hz]) (fun hzy => hheadNotMem (hzy ▸ hz))
        simp [List.map_cons, List.sum_cons, hvals]
      · have hheadZero : f head = 0 := hzero head (by simp) (by
          intro h; subst h; exact hheadNotMem hrestMem)
        have hrec := ih hrestNodup hrestMem (fun z hz hzy => hzero z (by simp [hz]) hzy)
        simp [List.map_cons, List.sum_cons, hheadZero, hrec]

private theorem sum_map_le_sum_map {Y : Type uY} (f g : Y → Nat) (ys : List Y)
    (h : ∀ y ∈ ys, f y ≤ g y) :
    (ys.map f).sum ≤ (ys.map g).sum := by
  induction ys with
  | nil => simp
  | cons head rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h head (by simp))
        (ih (fun z hz => h z (by simp [hz])))

private theorem sum_map_mul_right {Y : Type uY} (f : Y → Nat) (c : Nat)
    (ys : List Y) :
    (ys.map (fun y => f y * c)).sum = (ys.map f).sum * c := by
  induction ys with
  | nil => simp
  | cons head rest ih =>
      simp [Nat.add_mul, ih]

private theorem sum_map_mul_add {Y : Type uY} (f g : Y → Nat) (δ : Nat)
    (ys : List Y) :
    (ys.map (fun y => f y * (g y + δ))).sum =
      (ys.map (fun y => f y * g y)).sum + δ * (ys.map f).sum := by
  induction ys with
  | nil => simp
  | cons head rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      rw [Nat.mul_add (f head) (g head) δ, Nat.mul_comm (f head) δ]
      rw [Nat.mul_add δ (f head) ((rest.map f).sum)]
      ac_rfl

private theorem weighted_le_add {Y : Type uY}
    (w a b : Y → Nat) (δ : Nat) (ys : List Y)
    (h : ∀ y ∈ ys, a y ≤ b y + δ) :
    (ys.map (fun y => w y * a y)).sum ≤
      (ys.map (fun y => w y * b y)).sum + δ * (ys.map w).sum := by
  have hle : (ys.map (fun y => w y * a y)).sum ≤
      (ys.map (fun y => w y * (b y + δ))).sum :=
    sum_map_le_sum_map (fun y => w y * a y)
      (fun y => w y * (b y + δ)) ys
      (fun y hy => Nat.mul_le_mul_left (w y) (h y hy))
  rw [sum_map_mul_add w b δ ys] at hle
  exact hle

private def pointWeight {Y : Type uY} [DecidableEq Y] (y : Y) : Y → Nat :=
  fun z => if z = y then 1 else 0

private theorem pointWeight_self {Y : Type uY} [DecidableEq Y] (y : Y) :
    pointWeight y y = 1 := by simp [pointWeight]

private theorem pointWeight_of_ne {Y : Type uY} [DecidableEq Y] {y z : Y} (h : z ≠ y) :
    pointWeight y z = 0 := by simp [pointWeight, h]

private theorem originalScore_pointWeight {Y : Type uY} {X : Type uX} [DecidableEq Y]
    (r : FiniteChannel Y X) (y : Y) (s : Y → Nat) (hy : y ∈ r.outcomes) :
    originalScore r (pointWeight y) s = r.scale * s y := by
  unfold originalScore
  have hfun : r.outcomes.map (fun z => pointWeight y z * (r.scale * s z)) =
      r.outcomes.map (fun z => if z = y then r.scale * s y else 0) := by
    apply List.map_congr_left
    intro z _
    by_cases hzy : z = y
    · subst hzy; simp [pointWeight]
    · simp [pointWeight, hzy]
  rw [hfun]
  rw [sum_map_unique r.outcomes y r.outcomes_nodup hy
    (fun z => if z = y then r.scale * s y else 0) (by
      intro z _ hzy; simp [hzy])]
  simp

private theorem reportedScore_pointWeight {Y : Type uY} {X : Type uX} [DecidableEq Y]
    (r : FiniteChannel Y X) (y : Y) (v : X → Nat) (hy : y ∈ r.outcomes) :
    reportedScore r (pointWeight y) v = conditionalScore r v y := by
  unfold reportedScore
  have hfun : r.outcomes.map (fun z => pointWeight y z * conditionalScore r v z) =
      r.outcomes.map (fun z => if z = y then conditionalScore r v y else 0) := by
    apply List.map_congr_left
    intro z _
    by_cases hzy : z = y
    · subst hzy; simp [pointWeight]
    · simp [pointWeight, hzy]
  rw [hfun]
  rw [sum_map_unique r.outcomes y r.outcomes_nodup hy
    (fun z => if z = y then conditionalScore r v y else 0) (by
      intro z _ hzy; simp [hzy])]
  simp

theorem stochastic_report_sufficiency {Y : Type uY} {X : Type uX}
    (r : FiniteChannel Y X) (w : Y → Nat) (s : Y → Nat) (v : X → Nat)
    (h : ∀ y ∈ r.outcomes, conditionalScore r v y = r.scale * s y) :
    reportedScore r w v = originalScore r w s := by
  unfold reportedScore originalScore
  congr 1
  apply List.map_congr_left
  intro y hy
  rw [h y hy]

/-- Every normalized finite channel preserves every constant preference. -/
theorem stochastic_constant_preference_preserved {Y : Type uY} {X : Type uX}
    (r : FiniteChannel Y X) (w : Y → Nat) (c : Nat) :
    reportedScore r w (fun _ => c) = originalScore r w (fun _ => c) := by
  apply stochastic_report_sufficiency
  intro y hy
  unfold conditionalScore
  have hsum : (r.reports.map (fun x => r.channel y x * c)).sum =
      (r.reports.map (fun x => r.channel y x)).sum * c :=
    sum_map_mul_right (fun x => r.channel y x) c r.reports
  rw [hsum, r.row_sum y hy]

/-- The scaled original score is `scale` times the ordinary weighted score. -/
theorem stochastic_originalScore_eq_scale_mul {Y : Type uY} {X : Type uX}
    (r : FiniteChannel Y X) (w : Y → Nat) (s : Y → Nat) :
    originalScore r w s =
      r.scale * (r.outcomes.map (fun y => w y * s y)).sum := by
  unfold originalScore
  induction r.outcomes with
  | nil => simp
  | cons head rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      rw [Nat.mul_add]
      congr 1
      rw [← Nat.mul_assoc, Nat.mul_comm (w head) r.scale, Nat.mul_assoc]

theorem stochastic_report_sufficiency_converse {Y : Type uY} {X : Type uX} [DecidableEq Y]
    (r : FiniteChannel Y X) (s : Y → Nat) (v : X → Nat)
    (h : ∀ w : Y → Nat, reportedScore r w v = originalScore r w s)
    {y : Y} (hy : y ∈ r.outcomes) :
    conditionalScore r v y = r.scale * s y := by
  have hpt := h (pointWeight y)
  rw [reportedScore_pointWeight r y v hy, originalScore_pointWeight r y s hy] at hpt
  exact hpt

theorem stochastic_report_score_preservation_iff_conditional
    {Y : Type uY} {X : Type uX} [DecidableEq Y]
    (r : FiniteChannel Y X) (s : Y → Nat) (v : X → Nat) :
    (∀ w : Y → Nat, reportedScore r w v = originalScore r w s) ↔
      ∀ y ∈ r.outcomes, conditionalScore r v y = r.scale * s y := by
  constructor
  · intro h y hy
    exact stochastic_report_sufficiency_converse r s v h hy
  · intro h w
    exact stochastic_report_sufficiency r w s v h

/-- A finite policy family with one exact integer weight vector per policy. -/
structure ChannelPolicyFamily (Policy : Type) (Y : Type uY) (X : Type uX) where
  channel : FiniteChannel Y X
  weights : Policy → Y → Nat
  policies : List Policy

def policyScore {Policy : Type} {Y : Type uY} {X : Type uX}
    (family : ChannelPolicyFamily Policy Y X) (s : Y → Nat) (p : Policy) : Nat :=
  originalScore family.channel (family.weights p) s

def reportedPolicyScore {Policy : Type} {Y : Type uY} {X : Type uX}
    (family : ChannelPolicyFamily Policy Y X) (v : X → Nat) (p : Policy) : Nat :=
  reportedScore family.channel (family.weights p) v

/-- A channel whose conditional report expectation matches the scaled
preference preserves every policy's exact score. -/
theorem stochastic_channel_report_preserves_score
    {Policy : Type} {Y : Type uY} {X : Type uX}
    (family : ChannelPolicyFamily Policy Y X) (s : Y → Nat) (v : X → Nat)
    (h : ∀ y ∈ family.channel.outcomes,
      conditionalScore family.channel v y = family.channel.scale * s y)
    (p : Policy) :
    reportedPolicyScore family v p = policyScore family s p :=
  stochastic_report_sufficiency family.channel (family.weights p) s v h

/-- The same premise preserves every pairwise policy order. -/
theorem stochastic_channel_report_preserves_order
    {Policy : Type} {Y : Type uY} {X : Type uX}
    (family : ChannelPolicyFamily Policy Y X) (s : Y → Nat) (v : X → Nat)
    (h : ∀ y ∈ family.channel.outcomes,
      conditionalScore family.channel v y = family.channel.scale * s y)
    (p q : Policy) :
    reportedPolicyScore family v p ≤ reportedPolicyScore family v q ↔
      policyScore family s p ≤ policyScore family s q := by
  rw [stochastic_channel_report_preserves_score family s v h p,
    stochastic_channel_report_preserves_score family s v h q]

/-- The same premise preserves any finite argmin and its global bound. -/
theorem stochastic_channel_report_preserves_argmin
    {Policy : Type} {Y : Type uY} {X : Type uX}
    (family : ChannelPolicyFamily Policy Y X) (s : Y → Nat) (v : X → Nat)
    (h : ∀ y ∈ family.channel.outcomes,
      conditionalScore family.channel v y = family.channel.scale * s y)
    (selected : Policy) (mem : selected ∈ family.policies)
    (minimal : ∀ p ∈ family.policies,
      policyScore family s selected ≤ policyScore family s p) :
    selected ∈ family.policies ∧
      ∀ p ∈ family.policies,
        reportedPolicyScore family v selected ≤ reportedPolicyScore family v p := by
  refine ⟨mem, ?_⟩
  intro p hp
  rw [stochastic_channel_report_preserves_score family s v h selected,
    stochastic_channel_report_preserves_score family s v h p]
  exact minimal p hp

/-- Quantitative stochastic report stability: a pointwise scaled discrepancy
bound `δ` bounds the total score displacement by `δ * totalWeight`. -/
theorem stochastic_report_stability_bound
    {Y : Type uY} {X : Type uX}
    (r : FiniteChannel Y X) (w : Y → Nat) (s : Y → Nat) (v : X → Nat)
    (δ : Nat)
    (h : ∀ y ∈ r.outcomes,
      natAbsDiff (conditionalScore r v y) (r.scale * s y) ≤ δ) :
    reportedScore r w v ≤ originalScore r w s + δ * totalWeight r w ∧
      originalScore r w s ≤ reportedScore r w v + δ * totalWeight r w := by
  constructor
  · have hb := weighted_le_add w (fun y => conditionalScore r v y)
      (fun y => r.scale * s y) δ r.outcomes
      (fun y hy => natAbsDiff_le_left (h y hy))
    simpa [reportedScore, originalScore, totalWeight] using hb
  · have hb := weighted_le_add w (fun y => r.scale * s y)
      (fun y => conditionalScore r v y) δ r.outcomes
      (fun y hy => natAbsDiff_le_right (h y hy))
    simpa [reportedScore, originalScore, totalWeight] using hb

/-- A strict original argmin margin larger than `2 * (δ * W)` survives a
stochastic report under the uniform total-weight bound `W`. -/
theorem stochastic_report_stable_argmin
    {Policy : Type} {Y : Type uY} {X : Type uX}
    (family : ChannelPolicyFamily Policy Y X)
    (s : Y → Nat) (v : X → Nat) (δ W : Nat)
    (h : ∀ y ∈ family.channel.outcomes,
      natAbsDiff (conditionalScore family.channel v y)
        (family.channel.scale * s y) ≤ δ)
    (hW : ∀ p ∈ family.policies,
      totalWeight family.channel (family.weights p) ≤ W)
    (selected : Policy) (hmem : selected ∈ family.policies)
    (hmin : ∀ p ∈ family.policies, p ≠ selected →
      originalScore family.channel (family.weights selected) s + 2 * (δ * W) <
        originalScore family.channel (family.weights p) s) :
    ∀ p ∈ family.policies, p ≠ selected →
      reportedScore family.channel (family.weights selected) v <
        reportedScore family.channel (family.weights p) v := by
  have htw_selected : totalWeight family.channel (family.weights selected) ≤ W :=
    hW selected hmem
  have hsel_bound :=
    (stochastic_report_stability_bound family.channel (family.weights selected) s v δ h).1
  have hsel_le : reportedScore family.channel (family.weights selected) v ≤
      originalScore family.channel (family.weights selected) s + δ * W := by
    exact Nat.le_trans hsel_bound
      (Nat.add_le_add_left
        (Nat.mul_le_mul_left δ htw_selected)
        (originalScore family.channel (family.weights selected) s))
  have hstart : reportedScore family.channel (family.weights selected) v + δ * W ≤
      originalScore family.channel (family.weights selected) s + 2 * (δ * W) := by
    have hstep := Nat.add_le_add_right hsel_le (δ * W)
    have heq : originalScore family.channel (family.weights selected) s +
          δ * W + δ * W =
        originalScore family.channel (family.weights selected) s + 2 * (δ * W) := by
      rw [Nat.two_mul, Nat.add_assoc]
    rw [heq] at hstep
    exact hstep
  intro p hp hpne
  have hp_bound :=
    (stochastic_report_stability_bound family.channel (family.weights p) s v δ h).2
  have htw_p : totalWeight family.channel (family.weights p) ≤ W := hW p hp
  have hp_le : originalScore family.channel (family.weights p) s ≤
      reportedScore family.channel (family.weights p) v + δ * W := by
    exact Nat.le_trans hp_bound
      (Nat.add_le_add_left
        (Nat.mul_le_mul_left δ htw_p)
        (reportedScore family.channel (family.weights p) v))
  have hlt1 : reportedScore family.channel (family.weights selected) v + δ * W <
      originalScore family.channel (family.weights p) s :=
    Nat.lt_of_le_of_lt hstart (hmin p hp hpne)
  have hlt2 : reportedScore family.channel (family.weights selected) v + δ * W <
      reportedScore family.channel (family.weights p) v + δ * W :=
    Nat.lt_of_lt_of_le hlt1 hp_le
  exact Nat.lt_of_add_lt_add_right hlt2

/-- A genuinely stochastic two-report channel over two outcomes. -/
def stochasticBoolChannel : Bool → Bool → Nat
  | false, false => 1
  | false, true => 1
  | true, false => 0
  | true, true => 2

def stochasticBoolFiniteChannel : FiniteChannel Bool Bool where
  outcomes := [false, true]
  reports := [false, true]
  outcomes_nodup := by decide
  reports_nodup := by decide
  channel := stochasticBoolChannel
  scale := 2
  scale_pos := by decide
  row_sum := by
    intro y hy
    cases y <;> simp [stochasticBoolChannel]

theorem stochastic_channel_preserves_nonconstant_preference
    (w : Bool → Nat) :
    reportedScore stochasticBoolFiniteChannel w (fun x => if x then 2 else 0) =
      originalScore stochasticBoolFiniteChannel w
        (fun y => if y then 2 else 1) := by
  apply stochastic_report_sufficiency
  intro y hy
  cases y <;> simp [stochasticBoolFiniteChannel, stochasticBoolChannel,
    conditionalScore]

/-- A concrete stochastic channel preserves a nonconstant preference. -/
theorem stochastic_channel_has_nondeterministic_row :
    stochasticBoolChannel false false = 1 ∧
      stochasticBoolChannel false true = 1 := by
  decide

/-- The uniform channel sends both outcomes to the same distribution over two
reports: rows are identical and nontrivial. -/
def uniformBoolFiniteChannel : FiniteChannel Bool Bool where
  outcomes := [false, true]
  reports := [false, true]
  outcomes_nodup := by decide
  reports_nodup := by decide
  channel := fun _ _ => 1
  scale := 2
  scale_pos := by decide
  row_sum := by
    intro y hy
    simp

theorem uniform_channel_preserves_constant_preference (w : Bool → Nat) :
    reportedScore uniformBoolFiniteChannel w (fun _ => 3) =
      originalScore uniformBoolFiniteChannel w (fun _ => 3) :=
  stochastic_constant_preference_preserved uniformBoolFiniteChannel w 3

/-- The stochastic stability bound is sharp: the reverse inequality can be an
equality at a positive discrepancy. -/
theorem stochastic_stability_bound_sharp_reverse :
    originalScore uniformBoolFiniteChannel
        (fun b => if b then 1 else 0) (fun b => if b then 1 else 0) =
      reportedScore uniformBoolFiniteChannel
          (fun b => if b then 1 else 0) (fun _ => 0) +
        2 * totalWeight uniformBoolFiniteChannel
          (fun b => if b then 1 else 0) := by
  simp [originalScore, reportedScore, totalWeight, uniformBoolFiniteChannel,
    conditionalScore]

theorem uniform_lossy_channel_boundary
    (v : Bool → Nat) :
    ¬ ∀ w : Bool → Nat,
      reportedScore uniformBoolFiniteChannel w v =
        originalScore uniformBoolFiniteChannel w
          (fun b => if b then 3 else 1) := by
  intro h
  have hfalse := (stochastic_report_score_preservation_iff_conditional
    uniformBoolFiniteChannel (fun b => if b then 3 else 1) v).mp h
    false (by decide)
  have htrue := (stochastic_report_score_preservation_iff_conditional
    uniformBoolFiniteChannel (fun b => if b then 3 else 1) v).mp h
    true (by decide)
  simp [uniformBoolFiniteChannel, conditionalScore] at hfalse htrue
  omega

end FEP.StochasticReport
