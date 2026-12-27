import FepSketches.decision_risk

/-!
# Finite report sufficiency for exact policy-selection scores

A deterministic finite report partitions a finite outcome carrier into report
fibres. It preserves exact policy scores for a given preference function when
the preference is measurable on every fibre. The converse holds under
universal nonnegative integer policy weights: exact score preservation for all
weights forces preference measurability on every nonempty fibre. A one-cell
report witnesses that measurability is strictly weaker than losslessness.
-/

namespace FEP.ReportSufficiency

universe uY uX

/-- A finite report: a duplicate-free list of report cells together with
duplicate-free, pairwise-disjoint fibres that are empty off the report list. -/
structure FiniteReport (Y : Type uY) (X : Type uX) where
  reports : List X
  fiber : X → List Y
  reports_nodup : reports.Nodup
  fiber_nodup : ∀ x, (fiber x).Nodup
  fiber_disjoint : ∀ x x' y, y ∈ fiber x → y ∈ fiber x' → x = x'
  fiber_empty_of_notMem : ∀ x, x ∉ reports → fiber x = []

def weightSum {Y : Type uY} (w : Y → Nat) (ys : List Y) : Nat :=
  (ys.map w).sum

def weightedScore {Y : Type uY} (w : Y → Nat) (s : Y → Nat) (ys : List Y) : Nat :=
  (ys.map (fun y => w y * s y)).sum

def originalScore {Y : Type uY} {X : Type uX} (r : FiniteReport Y X)
    (w : Y → Nat) (s : Y → Nat) : Nat :=
  weightedScore w s (r.reports.flatMap r.fiber)

def reportedScore {Y : Type uY} {X : Type uX} (r : FiniteReport Y X)
    (w : Y → Nat) (v : X → Nat) : Nat :=
  (r.reports.map (fun x => weightSum w (r.fiber x) * v x)).sum

private theorem weightedScore_append {Y : Type uY} (w s : Y → Nat)
    (xs ys : List Y) :
    weightedScore w s (xs ++ ys) =
      weightedScore w s xs + weightedScore w s ys := by
  unfold weightedScore
  simp [List.map_append, List.sum_append]

private theorem weightedScore_flatMap {Y : Type uY} {X : Type uX} (w s : Y → Nat)
    (f : X → List Y) (xs : List X) :
    weightedScore w s (xs.flatMap f) =
      (xs.map (fun x => weightedScore w s (f x))).sum := by
  induction xs with
  | nil => simp [weightedScore]
  | cons x rest ih =>
      rw [List.flatMap_cons, weightedScore_append, ih]
      simp [weightedScore]

private theorem sum_map_mul_right {Y : Type uY} (f : Y → Nat) (c : Nat) (ys : List Y) :
    (ys.map (fun y => f y * c)).sum = (ys.map f).sum * c := by
  induction ys with
  | nil => simp
  | cons y rest ih =>
      simp [Nat.add_mul, ih]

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

def pointWeight {Y : Type uY} [DecidableEq Y] (y : Y) : Y → Nat :=
  fun z => if z = y then 1 else 0

private theorem pointWeight_self {Y : Type uY} [DecidableEq Y] (y : Y) :
    pointWeight y y = 1 := by simp [pointWeight]

private theorem pointWeight_of_ne {Y : Type uY} [DecidableEq Y] {y z : Y} (h : z ≠ y) :
    pointWeight y z = 0 := by simp [pointWeight, h]

private theorem weightSum_pointWeight_mem {Y : Type uY} [DecidableEq Y]
    (y : Y) (ys : List Y) (hnd : ys.Nodup) (hy : y ∈ ys) :
    weightSum (pointWeight y) ys = 1 := by
  unfold weightSum
  rw [sum_map_unique ys y hnd hy (pointWeight y) (fun z _ hzy => pointWeight_of_ne hzy)]
  exact pointWeight_self y

private theorem weightSum_pointWeight_notMem {Y : Type uY} [DecidableEq Y]
    (y : Y) (ys : List Y) (hy : y ∉ ys) :
    weightSum (pointWeight y) ys = 0 := by
  unfold weightSum
  apply sum_map_zero
  intro z hz
  have hzy : z ≠ y := by intro h; subst h; exact hy hz
  exact pointWeight_of_ne hzy

private theorem weightedScore_pointWeight_mem {Y : Type uY} [DecidableEq Y]
    (y : Y) (s : Y → Nat) (ys : List Y) (hnd : ys.Nodup) (hy : y ∈ ys) :
    weightedScore (pointWeight y) s ys = s y := by
  unfold weightedScore
  have hfun : List.map (fun z => pointWeight y z * s z) ys =
      List.map (fun z => if z = y then s z else 0) ys := by
    apply List.map_congr_left
    intro z _
    by_cases hzy : z = y
    · subst hzy; simp [pointWeight]
    · simp [pointWeight, hzy]
  rw [hfun]
  rw [sum_map_unique ys y hnd hy (fun z => if z = y then s z else 0) (by
    intro z _ hzy; simp [hzy])]
  simp

private theorem weightedScore_pointWeight_notMem {Y : Type uY} [DecidableEq Y]
    (y : Y) (s : Y → Nat) (ys : List Y) (hy : y ∉ ys) :
    weightedScore (pointWeight y) s ys = 0 := by
  unfold weightedScore
  apply sum_map_zero
  intro z hz
  have hzy : z ≠ y := by intro h; subst h; exact hy hz
  simp [pointWeight, hzy]

private theorem fiber_notMem_of_ne {Y : Type uY} {X : Type uX} (r : FiniteReport Y X)
    {x x' : X} {y : Y} (hy : y ∈ r.fiber x) (hne : x' ≠ x) :
    y ∉ r.fiber x' := by
  intro hy'
  exact hne (r.fiber_disjoint x' x y hy' hy)

private theorem originalScore_pointWeight {Y : Type uY} {X : Type uX} [DecidableEq Y] [DecidableEq X]
    (r : FiniteReport Y X) (y : Y) (x : X) (hx : x ∈ r.reports)
    (s : Y → Nat) (hy : y ∈ r.fiber x) :
    originalScore r (pointWeight y) s = s y := by
  rw [originalScore, weightedScore_flatMap]
  have hfun : List.map (fun x' => weightedScore (pointWeight y) s (r.fiber x')) r.reports =
      List.map (fun x' => if x' = x then s y else 0) r.reports := by
    apply List.map_congr_left
    intro x' _
    by_cases hxx : x' = x
    · subst hxx
      rw [weightedScore_pointWeight_mem y s (r.fiber x') (r.fiber_nodup x') hy]
      simp
    · have hy' : y ∉ r.fiber x' := fiber_notMem_of_ne r hy hxx
      rw [weightedScore_pointWeight_notMem y s (r.fiber x') hy']
      simp [hxx]
  rw [hfun]
  rw [sum_map_unique r.reports x r.reports_nodup hx (fun x' => if x' = x then s y else 0) (by
    intro z _ hzx; simp [hzx])]
  simp

private theorem reportedScore_pointWeight {Y : Type uY} {X : Type uX} [DecidableEq Y] [DecidableEq X]
    (r : FiniteReport Y X) (y : Y) (x : X) (hx : x ∈ r.reports)
    (v : X → Nat) (hy : y ∈ r.fiber x) :
    reportedScore r (pointWeight y) v = v x := by
  unfold reportedScore
  have hfun : List.map (fun x' => weightSum (pointWeight y) (r.fiber x') * v x') r.reports =
      List.map (fun x' => if x' = x then v x else 0) r.reports := by
    apply List.map_congr_left
    intro x' _
    by_cases hxx : x' = x
    · subst hxx
      rw [weightSum_pointWeight_mem y (r.fiber x') (r.fiber_nodup x') hy]
      simp
    · have hy' : y ∉ r.fiber x' := fiber_notMem_of_ne r hy hxx
      rw [weightSum_pointWeight_notMem y (r.fiber x') hy']
      simp [hxx]
  rw [hfun]
  rw [sum_map_unique r.reports x r.reports_nodup hx (fun x' => if x' = x then v x else 0) (by
    intro z _ hzx; simp [hzx])]
  simp

/-- Measurable preferences preserve every exact score. -/
theorem report_sufficiency {Y : Type uY} {X : Type uX}
    (r : FiniteReport Y X) (w : Y → Nat) (s : Y → Nat) (v : X → Nat)
    (h : ∀ x y, y ∈ r.fiber x → s y = v x) :
    reportedScore r w v = originalScore r w s := by
  rw [originalScore, weightedScore_flatMap]
  unfold reportedScore
  congr 1
  apply List.map_congr_left
  intro x _
  have hval : weightedScore w s (r.fiber x) = weightSum w (r.fiber x) * v x := by
    have hconst : ∀ y ∈ r.fiber x, s y = v x := fun y hy => h x y hy
    have hcongr : weightedScore w s (r.fiber x) =
        weightedScore w (fun _ => v x) (r.fiber x) := by
      unfold weightedScore
      congr 1
      exact List.map_congr_left (fun y hy => by rw [hconst y hy])
    rw [hcongr]
    unfold weightedScore weightSum
    exact sum_map_mul_right w (v x) (r.fiber x)
  rw [← hval]

/-- If exact score equality holds for every nonnegative integer weight function
for a fixed report preference, then the preference is measurable on every
fibre of the report. -/
theorem report_sufficiency_converse {Y : Type uY} {X : Type uX} [DecidableEq Y] [DecidableEq X]
    (r : FiniteReport Y X) (s : Y → Nat) (v : X → Nat)
    (h : ∀ w : Y → Nat, reportedScore r w v = originalScore r w s)
    {x : X} (hx : x ∈ r.reports) {y : Y} (hy : y ∈ r.fiber x) :
    s y = v x := by
  have hpt := h (pointWeight y)
  rw [originalScore_pointWeight r y x hx s hy,
    reportedScore_pointWeight r y x hx v hy] at hpt
  exact hpt.symm

/-- A finite policy family with one exact integer weight vector per policy. -/
structure ReportPolicyFamily (Policy : Type) (Y : Type uY) (X : Type uX) where
  report : FiniteReport Y X
  weights : Policy → Y → Nat
  policies : List Policy

def policyScore {Policy : Type} {Y : Type uY} {X : Type uX}
    (family : ReportPolicyFamily Policy Y X) (s : Y → Nat) (p : Policy) : Nat :=
  originalScore family.report (family.weights p) s

def reportedPolicyScore {Policy : Type} {Y : Type uY} {X : Type uX}
    (family : ReportPolicyFamily Policy Y X) (v : X → Nat) (p : Policy) : Nat :=
  reportedScore family.report (family.weights p) v

/-- Measurable preferences preserve every policy's exact score. -/
theorem report_measurable_score
    {Policy : Type} {Y : Type uY} {X : Type uX}
    (family : ReportPolicyFamily Policy Y X) (s : Y → Nat) (v : X → Nat)
    (h : ∀ x y, y ∈ family.report.fiber x → s y = v x) (p : Policy) :
    reportedPolicyScore family v p = policyScore family s p :=
  report_sufficiency family.report (family.weights p) s v h

/-- Measurable preferences preserve every pairwise policy order. -/
theorem report_measurable_preserves_order
    {Policy : Type} {Y : Type uY} {X : Type uX}
    (family : ReportPolicyFamily Policy Y X) (s : Y → Nat) (v : X → Nat)
    (h : ∀ x y, y ∈ family.report.fiber x → s y = v x) (p q : Policy) :
    reportedPolicyScore family v p ≤ reportedPolicyScore family v q ↔
      policyScore family s p ≤ policyScore family s q := by
  rw [report_measurable_score family s v h p, report_measurable_score family s v h q]

/-- Measurable preferences preserve any finite argmin and its global bound. -/
theorem report_measurable_preserves_argmin
    {Policy : Type} {Y : Type uY} {X : Type uX}
    (family : ReportPolicyFamily Policy Y X) (s : Y → Nat) (v : X → Nat)
    (h : ∀ x y, y ∈ family.report.fiber x → s y = v x)
    (selected : Policy) (mem : selected ∈ family.policies)
    (minimal : ∀ p ∈ family.policies,
      policyScore family s selected ≤ policyScore family s p) :
    selected ∈ family.policies ∧
      ∀ p ∈ family.policies,
        reportedPolicyScore family v selected ≤ reportedPolicyScore family v p := by
  refine ⟨mem, ?_⟩
  intro p hp
  rw [report_measurable_score family s v h selected,
    report_measurable_score family s v h p]
  exact minimal p hp

/-- Exact characterization of universal score preservation for a finite report. -/
theorem report_score_preservation_iff_measurable
    {Y : Type uY} {X : Type uX} [DecidableEq Y] [DecidableEq X]
    (r : FiniteReport Y X) (s : Y → Nat) (v : X → Nat) :
    (∀ w : Y → Nat, reportedScore r w v = originalScore r w s) ↔
      ∀ x y, y ∈ r.fiber x → s y = v x := by
  constructor
  · intro h x y hy
    by_cases hx : x ∈ r.reports
    · exact report_sufficiency_converse r s v h hx hy
    · have hempty := r.fiber_empty_of_notMem x hx
      rw [hempty] at hy
      cases hy
  · intro h w
    exact report_sufficiency r w s v h

/-- The one-cell report collapses both Boolean outcomes into one report cell. -/
def constantBoolReport : FiniteReport Bool Unit where
  reports := [()]
  fiber := fun _ => [false, true]
  reports_nodup := by decide
  fiber_nodup := by intro x; decide
  fiber_disjoint := by intro x x' y _ _; cases x; cases x'; rfl
  fiber_empty_of_notMem := by
    intro x hx
    cases x
    simp at hx

/-- A constant preference is measurably reported even through a lossy report. -/
theorem constant_preference_preserved_by_lossy_report (w : Bool → Nat) :
    reportedScore constantBoolReport w (fun _ => 3) =
      originalScore constantBoolReport w (fun _ => 3) :=
  report_sufficiency constantBoolReport w (fun _ => 3) (fun _ => 3)
    (by intro _ _ _; rfl)

/-- A nonconstant preference cannot be preserved through the one-cell report
for every policy weight function, whatever scalar preference is assigned to the
single report cell. -/
theorem constant_report_cannot_preserve_nonconstant_preference (v : Unit → Nat) :
    ¬ ∀ w : Bool → Nat,
      reportedScore constantBoolReport w v =
        originalScore constantBoolReport w (fun b => if b then 5 else 1) := by
  intro h
  have hs := (report_score_preservation_iff_measurable constantBoolReport
    (fun b => if b then 5 else 1) v).mp h () false (by decide)
  have ht := (report_score_preservation_iff_measurable constantBoolReport
    (fun b => if b then 5 else 1) v).mp h () true (by decide)
  simp at hs ht
  omega

/-- Explicit point-mass counterexample when a fibre violates measurability. -/
theorem nonmeasurable_point_mass_counterexample
    {Y : Type uY} {X : Type uX} [DecidableEq Y] [DecidableEq X]
    (r : FiniteReport Y X) (s : Y → Nat) (v : X → Nat)
    {x : X} (hx : x ∈ r.reports) {y : Y} (hy : y ∈ r.fiber x)
    (hne : s y ≠ v x) :
    reportedScore r (pointWeight y) v = v x ∧
      originalScore r (pointWeight y) s = s y ∧
      reportedScore r (pointWeight y) v ≠ originalScore r (pointWeight y) s := by
  have hrep := reportedScore_pointWeight r y x hx v hy
  have horig := originalScore_pointWeight r y x hx s hy
  exact ⟨hrep, horig, by rw [hrep, horig]; exact hne.symm⟩

end FEP.ReportSufficiency
