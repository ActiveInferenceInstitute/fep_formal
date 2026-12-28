import StochasticReport

/-!
# Finite stochastic report-channel composition, data processing, and stability

This module extends the finite integer-scaled stochastic report channel
development with composition. It proves that composition of sufficient
channels is sufficient, that a sufficient post-processing channel cannot make
an insufficient upstream channel sufficient (the finite tower property), that
deterministic post-processing cannot rescue an insufficient channel, and that
channel discrepancy budgets add under composition.
-/

namespace FEP.StochasticComposition

open FEP.StochasticReport

universe uY uX uZ uA uB

private theorem sum_map_add {A : Type uA} (f g : A → Nat) (as_ : List A) :
    (as_.map (fun a => f a + g a)).sum =
      (as_.map f).sum + (as_.map g).sum := by
  induction as_ with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      ac_rfl

private theorem sum_map_mul_right {A : Type uA} (f : A → Nat) (c : Nat)
    (as_ : List A) :
    (as_.map (fun a => f a * c)).sum = (as_.map f).sum * c := by
  induction as_ with
  | nil => simp
  | cons a rest ih =>
      simp [Nat.add_mul, ih]

private theorem sum_map_mul_left {A : Type uA} (c : Nat) (f : A → Nat)
    (as_ : List A) :
    (as_.map (fun a => c * f a)).sum = c * (as_.map f).sum := by
  induction as_ with
  | nil => simp
  | cons a rest ih =>
      simp [Nat.mul_add, ih]

private theorem sum_map_zero {A : Type uA} (f : A → Nat) (as_ : List A)
    (h : ∀ a ∈ as_, f a = 0) : (as_.map f).sum = 0 := by
  induction as_ with
  | nil => simp
  | cons a rest ih =>
      simp [h a (by simp), ih (fun z hz => h z (by simp [hz]))]

private theorem sum_map_unique {A : Type uA} [DecidableEq A]
    (as_ : List A) (a : A) (hnd : as_.Nodup) (ha : a ∈ as_) (f : A → Nat)
    (hzero : ∀ z ∈ as_, z ≠ a → f z = 0) :
    (as_.map f).sum = f a := by
  induction as_ with
  | nil => cases ha
  | cons head rest ih =>
      rcases List.nodup_cons.mp hnd with ⟨hheadNotMem, hrestNodup⟩
      rcases List.mem_cons.mp ha with hheadEq | hrestMem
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

private theorem sum_map_swap {A : Type uA} {B : Type uB}
    (f : A → B → Nat) (as_ : List A) (bs : List B) :
    (bs.map (fun b => (as_.map (fun a => f a b)).sum)).sum =
      (as_.map (fun a => (bs.map (fun b => f a b)).sum)).sum := by
  induction as_ with
  | nil =>
      have hzero : (bs.map (fun _ : B => (0 : Nat))).sum = 0 := by
        induction bs with
        | nil => simp
        | cons b rest ih => simp [ih]
      simpa using hzero
  | cons a rest ih =>
      have hsplit :
          bs.map (fun b => ((a :: rest).map (fun x => f x b)).sum) =
            bs.map (fun b => f a b + (rest.map (fun x => f x b)).sum) := by
        apply List.map_congr_left
        intro b _
        simp
      rw [hsplit, sum_map_add, ih]
      simp [List.map_cons, List.sum_cons]

private theorem sum_map_le_sum_map {A : Type uA} (f g : A → Nat) (as_ : List A)
    (h : ∀ a ∈ as_, f a ≤ g a) :
    (as_.map f).sum ≤ (as_.map g).sum := by
  induction as_ with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h a (by simp)) (ih (fun z hz => h z (by simp [hz])))

private theorem sum_map_mul_add {A : Type uA} (f g : A → Nat) (δ : Nat)
    (as_ : List A) :
    (as_.map (fun a => f a * (g a + δ))).sum =
      (as_.map (fun a => f a * g a)).sum + δ * (as_.map f).sum := by
  induction as_ with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      rw [Nat.mul_add (f a) (g a) δ, Nat.mul_comm (f a) δ]
      rw [Nat.mul_add δ (f a) ((rest.map f).sum)]
      ac_rfl

private theorem weighted_le_add {A : Type uA}
    (w a b : A → Nat) (δ : Nat) (as_ : List A)
    (h : ∀ x ∈ as_, a x ≤ b x + δ) :
    (as_.map (fun x => w x * a x)).sum ≤
      (as_.map (fun x => w x * b x)).sum + δ * (as_.map w).sum := by
  have hle : (as_.map (fun x => w x * a x)).sum ≤
      (as_.map (fun x => w x * (b x + δ))).sum :=
    sum_map_le_sum_map (fun x => w x * a x)
      (fun x => w x * (b x + δ)) as_
      (fun x hx => Nat.mul_le_mul_left (w x) (h x hx))
  rw [sum_map_mul_add w b δ as_] at hle
  exact hle

theorem natAbsDiff_le_iff (a b δ : Nat) :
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

theorem natAbsDiff_le_left {a b δ : Nat} (h : natAbsDiff a b ≤ δ) :
    a ≤ b + δ :=
  ((natAbsDiff_le_iff a b δ).mp h).1

theorem natAbsDiff_le_right {a b δ : Nat} (h : natAbsDiff a b ≤ δ) :
    b ≤ a + δ :=
  ((natAbsDiff_le_iff a b δ).mp h).2

theorem natAbsDiff_triangle (a b c : Nat) :
    natAbsDiff a c ≤ natAbsDiff a b + natAbsDiff b c := by
  unfold natAbsDiff
  omega

theorem natAbsDiff_mul_left_le (k a b δ : Nat)
    (h : natAbsDiff a b ≤ δ) :
    natAbsDiff (k * a) (k * b) ≤ k * δ := by
  rw [natAbsDiff_le_iff] at h ⊢
  constructor
  · exact Nat.le_trans (Nat.mul_le_mul_left k h.1)
      (Nat.le_of_eq (Nat.mul_add k b δ))
  · exact Nat.le_trans (Nat.mul_le_mul_left k h.2)
      (Nat.le_of_eq (Nat.mul_add k a δ))

private theorem weighted_natAbsDiff_le {A : Type uA}
    (w a b : A → Nat) (δ : Nat) (as_ : List A)
    (h : ∀ x ∈ as_, natAbsDiff (a x) (b x) ≤ δ) :
    natAbsDiff ((as_.map (fun x => w x * a x)).sum)
      ((as_.map (fun x => w x * b x)).sum) ≤ δ * (as_.map w).sum := by
  rw [natAbsDiff_le_iff]
  constructor
  · exact weighted_le_add w a b δ as_ (fun x hx => natAbsDiff_le_left (h x hx))
  · exact weighted_le_add w b a δ as_ (fun x hx => natAbsDiff_le_right (h x hx))

/-- Compose two finite channels whose middle report/outcome lists agree. -/
def compose {Y : Type uY} {X : Type uX} {Z : Type uZ}
    (r : FiniteChannel Y X) (g : FiniteChannel X Z)
    (hmid : r.reports = g.outcomes) : FiniteChannel Y Z where
  outcomes := r.outcomes
  reports := g.reports
  outcomes_nodup := r.outcomes_nodup
  reports_nodup := g.reports_nodup
  channel := fun y z =>
    (g.outcomes.map (fun x => r.channel y x * g.channel x z)).sum
  scale := r.scale * g.scale
  scale_pos := Nat.mul_pos r.scale_pos g.scale_pos
  row_sum := by
    intro y hy
    rw [sum_map_swap (fun x z => r.channel y x * g.channel x z)
      g.outcomes g.reports]
    have hfun :
        g.outcomes.map
            (fun x => (g.reports.map (fun z => r.channel y x * g.channel x z)).sum) =
          g.outcomes.map (fun x => r.channel y x * g.scale) := by
      apply List.map_congr_left
      intro x hx
      rw [sum_map_mul_left (r.channel y x) (fun z => g.channel x z) g.reports]
      rw [g.row_sum x hx]
    rw [hfun, sum_map_mul_right (fun x => r.channel y x) g.scale g.outcomes]
    have hsum : (g.outcomes.map (fun x => r.channel y x)).sum = r.scale := by
      rw [← hmid]
      exact r.row_sum y hy
    rw [hsum]

/-- The composite conditional score is the upstream channel applied to the
downstream conditional score. -/
theorem conditionalScore_compose
    {Y : Type uY} {X : Type uX} {Z : Type uZ}
    (r : FiniteChannel Y X) (g : FiniteChannel X Z)
    (hmid : r.reports = g.outcomes) (u : Z → Nat) (y : Y) :
    conditionalScore (compose r g hmid) u y =
      (g.outcomes.map (fun x => r.channel y x * conditionalScore g u x)).sum := by
  unfold conditionalScore compose
  have hdist : ∀ z ∈ g.reports,
      (g.outcomes.map (fun x => r.channel y x * g.channel x z)).sum * u z =
        (g.outcomes.map (fun x => (r.channel y x * g.channel x z) * u z)).sum := by
    intro z _
    exact (sum_map_mul_right (fun x => r.channel y x * g.channel x z) (u z)
      g.outcomes).symm
  have hmap1 :
      g.reports.map
          (fun z => (g.outcomes.map (fun x => r.channel y x * g.channel x z)).sum * u z) =
        g.reports.map
          (fun z => (g.outcomes.map
            (fun x => (r.channel y x * g.channel x z) * u z)).sum) := by
    apply List.map_congr_left
    exact hdist
  rw [hmap1, sum_map_swap
    (fun x z => (r.channel y x * g.channel x z) * u z) g.outcomes g.reports]
  have hrewrite : ∀ x ∈ g.outcomes,
      (g.reports.map (fun z => (r.channel y x * g.channel x z) * u z)).sum =
        r.channel y x * conditionalScore g u x := by
    intro x _
    have hfun :
        g.reports.map (fun z => (r.channel y x * g.channel x z) * u z) =
          g.reports.map (fun z => r.channel y x * (g.channel x z * u z)) := by
      apply List.map_congr_left
      intro z _
      rw [Nat.mul_assoc]
    rw [hfun, sum_map_mul_left (r.channel y x)
      (fun z => g.channel x z * u z) g.reports]
    rfl
  have hmap2 :
      g.outcomes.map
          (fun x => (g.reports.map
            (fun z => (r.channel y x * g.channel x z) * u z)).sum) =
        g.outcomes.map (fun x => r.channel y x * conditionalScore g u x) := by
    apply List.map_congr_left
    exact hrewrite
  rw [hmap2]
  rfl

private theorem conditionalScore_compose_scaled
    {Y : Type uY} {X : Type uX} {Z : Type uZ}
    (r : FiniteChannel Y X) (g : FiniteChannel X Z)
    (hmid : r.reports = g.outcomes) (v : X → Nat) (u : Z → Nat)
    (hg : ∀ x ∈ g.outcomes, conditionalScore g u x = g.scale * v x)
    (y : Y) :
    conditionalScore (compose r g hmid) u y =
      g.scale * conditionalScore r v y := by
  rw [conditionalScore_compose]
  have hmap :
      g.outcomes.map (fun x => r.channel y x * conditionalScore g u x) =
        g.outcomes.map (fun x => r.channel y x * (g.scale * v x)) := by
    apply List.map_congr_left
    intro x hx
    rw [hg x hx]
  rw [hmap]
  have hfun :
      g.outcomes.map (fun x => r.channel y x * (g.scale * v x)) =
        g.outcomes.map (fun x => g.scale * (r.channel y x * v x)) := by
    apply List.map_congr_left
    intro x _
    rw [Nat.mul_left_comm]
  rw [hfun, sum_map_mul_left g.scale
    (fun x => r.channel y x * v x) g.outcomes]
  rw [conditionalScore, hmid]

/-- Exact conditional-expectation preservation composes: if the upstream
channel preserves `s` through `v`, and the downstream channel preserves `v`
through `u`, the composite preserves `s` through `u`. -/
theorem compose_preserves_score
    {Y : Type uY} {X : Type uX} {Z : Type uZ}
    (r : FiniteChannel Y X) (g : FiniteChannel X Z)
    (hmid : r.reports = g.outcomes)
    (w : Y → Nat) (s : Y → Nat) (v : X → Nat) (u : Z → Nat)
    (hr : ∀ y ∈ r.outcomes, conditionalScore r v y = r.scale * s y)
    (hg : ∀ x ∈ g.outcomes, conditionalScore g u x = g.scale * v x) :
    reportedScore (compose r g hmid) w u =
      originalScore (compose r g hmid) w s := by
  unfold reportedScore originalScore
  apply congrArg List.sum
  apply List.map_congr_left
  intro y hy
  rw [conditionalScore_compose_scaled r g hmid v u hg y, hr y hy]
  congr 1
  change g.scale * (r.scale * s y) = (r.scale * g.scale) * s y
  ac_rfl

/-- The finite tower property: when the downstream channel preserves `v`
through `u`, composite preservation of `s` forces upstream preservation of `s`
through `v`.  In particular, sufficient stochastic post-processing cannot
create sufficiency upstream. -/
theorem compose_sufficiency_left_of_right
    {Y : Type uY} {X : Type uX} {Z : Type uZ}
    (r : FiniteChannel Y X) (g : FiniteChannel X Z)
    (hmid : r.reports = g.outcomes)
    (s : Y → Nat) (v : X → Nat) (u : Z → Nat)
    (hg : ∀ x ∈ g.outcomes, conditionalScore g u x = g.scale * v x)
    (hcomp : ∀ y ∈ r.outcomes,
      conditionalScore (compose r g hmid) u y =
        (r.scale * g.scale) * s y) :
    ∀ y ∈ r.outcomes, conditionalScore r v y = r.scale * s y := by
  intro y hy
  have h1 := conditionalScore_compose_scaled r g hmid v u hg y
  have h2 := hcomp y hy
  rw [h1] at h2
  have h3 : g.scale * conditionalScore r v y =
      g.scale * (r.scale * s y) := by
    rw [h2]
    ac_rfl
  exact Nat.mul_left_cancel g.scale_pos h3

/-- Exact characterization of composite sufficiency when the downstream
channel is already sufficient for `v` through `u`. -/
theorem compose_sufficiency_iff
    {Y : Type uY} {X : Type uX} {Z : Type uZ}
    (r : FiniteChannel Y X) (g : FiniteChannel X Z)
    (hmid : r.reports = g.outcomes)
    (s : Y → Nat) (v : X → Nat) (u : Z → Nat)
    (hg : ∀ x ∈ g.outcomes, conditionalScore g u x = g.scale * v x) :
    (∀ y ∈ r.outcomes,
        conditionalScore (compose r g hmid) u y =
          (r.scale * g.scale) * s y) ↔
      ∀ y ∈ r.outcomes, conditionalScore r v y = r.scale * s y := by
  constructor
  · intro hcomp
    exact compose_sufficiency_left_of_right r g hmid s v u hg hcomp
  · intro hr y hy
    rw [conditionalScore_compose_scaled r g hmid v u hg y, hr y hy]
    ac_rfl

/-- The identity finite channel on an explicit duplicate-free carrier. -/
def identityChannel {Y : Type uY} [DecidableEq Y] (ys : List Y)
    (hnd : ys.Nodup) : FiniteChannel Y Y where
  outcomes := ys
  reports := ys
  outcomes_nodup := hnd
  reports_nodup := hnd
  channel := fun y x => if x = y then 1 else 0
  scale := 1
  scale_pos := by decide
  row_sum := by
    intro y hy
    have hfun : ys.map (fun x => if x = y then 1 else 0) =
        ys.map (fun x => if x = y then 1 else 0) := rfl
    rw [hfun]
    rw [sum_map_unique ys y hnd hy (fun x => if x = y then 1 else 0) (by
      intro z _ hzy
      simp [hzy])]
    simp

theorem identity_channel_preserves
    {Y : Type uY} [DecidableEq Y] (ys : List Y) (hnd : ys.Nodup)
    (v : Y → Nat) {y : Y} (hy : y ∈ ys) :
    conditionalScore (identityChannel ys hnd) v y = 1 * v y := by
  unfold conditionalScore identityChannel
  have hmap : ys.map (fun x => (if x = y then 1 else 0) * v x) =
      ys.map (fun x => if x = y then v x else 0) := by
    apply List.map_congr_left
    intro x _
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]
  rw [hmap]
  rw [sum_map_unique ys y hnd hy (fun x => if x = y then v x else 0) (by
    intro z _ hzy
    simp [hzy])]
  simp

theorem identity_channel_sufficient
    {Y : Type uY} [DecidableEq Y] (ys : List Y) (hnd : ys.Nodup)
    (s : Y → Nat) :
    ∀ y ∈ ys, conditionalScore (identityChannel ys hnd) s y = 1 * s y := by
  intro y hy
  exact identity_channel_preserves ys hnd s hy

/-- A deterministic post-processing channel induced by `q : X → Z`. -/
def deterministicChannel {X : Type uX} {Z : Type uZ} [DecidableEq Z]
    (q : X → Z) (xs : List X) (zs : List Z)
    (hxs : xs.Nodup) (hzs : zs.Nodup)
    (himg : ∀ x ∈ xs, q x ∈ zs) : FiniteChannel X Z where
  outcomes := xs
  reports := zs
  outcomes_nodup := hxs
  reports_nodup := hzs
  channel := fun x z => if z = q x then 1 else 0
  scale := 1
  scale_pos := by decide
  row_sum := by
    intro x hx
    rw [sum_map_unique zs (q x) hzs (himg x hx)
      (fun z => if z = q x then 1 else 0) (by
        intro z _ hzqx
        simp [hzqx])]
    simp

theorem deterministic_channel_preserves
    {X : Type uX} {Z : Type uZ} [DecidableEq Z]
    (q : X → Z) (xs : List X) (zs : List Z)
    (hxs : xs.Nodup) (hzs : zs.Nodup)
    (himg : ∀ x ∈ xs, q x ∈ zs) (v : Z → Nat) {x : X} (hx : x ∈ xs) :
    conditionalScore (deterministicChannel q xs zs hxs hzs himg) v x =
      v (q x) := by
  unfold conditionalScore deterministicChannel
  have hmap : zs.map (fun z => (if z = q x then 1 else 0) * v z) =
      zs.map (fun z => if z = q x then v z else 0) := by
    apply List.map_congr_left
    intro z _
    by_cases hzq : z = q x
    · subst hzq; simp
    · simp [hzq]
  rw [hmap]
  rw [sum_map_unique zs (q x) hzs (himg x hx)
    (fun z => if z = q x then v z else 0) (by
      intro z _ hzqx
      simp [hzqx])]
  simp

/-- Deterministic post-processing cannot make an insufficient upstream channel
sufficient: any composite preservation witness would already supply an
upstream preservation witness for the pulled-back preference `x ↦ u (q x)`. -/
theorem deterministic_postprocessing_cannot_rescue
    {Y : Type uY} {X : Type uX} {Z : Type uZ} [DecidableEq Z]
    (r : FiniteChannel Y X) (q : X → Z) (zs : List Z)
    (hzs : zs.Nodup) (himg : ∀ x ∈ r.reports, q x ∈ zs)
    (s : Y → Nat) (u : Z → Nat)
    (hno : ∀ v : X → Nat,
      ¬ ∀ y ∈ r.outcomes, conditionalScore r v y = r.scale * s y) :
    ¬ ∀ y ∈ r.outcomes,
      conditionalScore
        (compose r
          (deterministicChannel q r.reports zs r.reports_nodup hzs himg) rfl)
          u y = (r.scale * 1) * s y := by
  intro hcomp
  let g : FiniteChannel X Z :=
    deterministicChannel q r.reports zs r.reports_nodup hzs himg
  have hg : ∀ x ∈ g.outcomes, conditionalScore g u x = 1 * (fun x => u (q x)) x := by
    intro x hx
    have hx' : x ∈ r.reports := hx
    rw [deterministic_channel_preserves q r.reports zs r.reports_nodup hzs himg u hx']
    simp
  have hleft := compose_sufficiency_left_of_right r g rfl s (fun x => u (q x)) u hg hcomp
  exact hno (fun x => u (q x)) hleft

/-- Additive discrepancy propagation under channel composition. -/
theorem compose_stability_bound
    {Y : Type uY} {X : Type uX} {Z : Type uZ}
    (r : FiniteChannel Y X) (g : FiniteChannel X Z)
    (hmid : r.reports = g.outcomes)
    (s : Y → Nat) (v : X → Nat) (u : Z → Nat) (δr δg : Nat)
    (hr : ∀ y ∈ r.outcomes,
      natAbsDiff (conditionalScore r v y) (r.scale * s y) ≤ δr)
    (hg : ∀ x ∈ g.outcomes,
      natAbsDiff (conditionalScore g u x) (g.scale * v x) ≤ δg) :
    ∀ y ∈ r.outcomes,
      natAbsDiff (conditionalScore (compose r g hmid) u y)
        ((r.scale * g.scale) * s y) ≤ δg * r.scale + δr * g.scale := by
  intro y hy
  let A : X → Nat := fun x => r.channel y x
  let G : X → Nat := fun x => conditionalScore g u x
  let P : X → Nat := fun x => g.scale * v x
  have hsumA : (g.outcomes.map (fun x => A x * G x)).sum =
      conditionalScore (compose r g hmid) u y := by
    rw [conditionalScore_compose]
  have hsumP : (g.outcomes.map (fun x => A x * P x)).sum =
      g.scale * conditionalScore r v y := by
    have hfun : g.outcomes.map (fun x => A x * P x) =
        g.outcomes.map (fun x => g.scale * (r.channel y x * v x)) := by
      apply List.map_congr_left
      intro x _
      change r.channel y x * (g.scale * v x) =
        g.scale * (r.channel y x * v x)
      rw [Nat.mul_left_comm]
    rw [hfun, sum_map_mul_left g.scale
      (fun x => r.channel y x * v x) g.outcomes]
    rw [conditionalScore, hmid]
  have hfirst : natAbsDiff
      ((g.outcomes.map (fun x => A x * G x)).sum)
      ((g.outcomes.map (fun x => A x * P x)).sum) ≤
        δg * r.scale := by
    have h := weighted_natAbsDiff_le A G P δg g.outcomes hg
    have hrow : (g.outcomes.map A).sum = r.scale := by
      change (g.outcomes.map (fun x => r.channel y x)).sum = r.scale
      rw [← hmid]
      exact r.row_sum y hy
    rw [hrow] at h
    exact h
  have hsecond : natAbsDiff
      ((g.outcomes.map (fun x => A x * P x)).sum)
      ((r.scale * g.scale) * s y) ≤ δr * g.scale := by
    have hscale := natAbsDiff_mul_left_le g.scale
      (conditionalScore r v y) (r.scale * s y) δr (hr y hy)
    have htarget : g.scale * (r.scale * s y) = (r.scale * g.scale) * s y := by
      ac_rfl
    rw [← hsumP, htarget] at hscale
    rw [Nat.mul_comm g.scale δr] at hscale
    exact hscale
  have htri := natAbsDiff_triangle
    ((g.outcomes.map (fun x => A x * G x)).sum)
    ((g.outcomes.map (fun x => A x * P x)).sum)
    ((r.scale * g.scale) * s y)
  have hbound := Nat.le_trans htri (Nat.add_le_add hfirst hsecond)
  rwa [hsumA] at hbound

/-- Score-level consequence of compositional stability, in the same form as
the single-channel report stability bound. -/
theorem compose_score_stability_bound
    {Y : Type uY} {X : Type uX} {Z : Type uZ}
    (r : FiniteChannel Y X) (g : FiniteChannel X Z)
    (hmid : r.reports = g.outcomes)
    (w : Y → Nat) (s : Y → Nat) (v : X → Nat) (u : Z → Nat) (δr δg : Nat)
    (hr : ∀ y ∈ r.outcomes,
      natAbsDiff (conditionalScore r v y) (r.scale * s y) ≤ δr)
    (hg : ∀ x ∈ g.outcomes,
      natAbsDiff (conditionalScore g u x) (g.scale * v x) ≤ δg) :
    reportedScore (compose r g hmid) w u ≤
        originalScore (compose r g hmid) w s +
          (δg * r.scale + δr * g.scale) * totalWeight (compose r g hmid) w ∧
      originalScore (compose r g hmid) w s ≤
        reportedScore (compose r g hmid) w u +
          (δg * r.scale + δr * g.scale) * totalWeight (compose r g hmid) w := by
  have hc := compose_stability_bound r g hmid s v u δr δg hr hg
  constructor
  · have h := weighted_le_add w
      (fun y => conditionalScore (compose r g hmid) u y)
      (fun y => (r.scale * g.scale) * s y)
      (δg * r.scale + δr * g.scale) r.outcomes
      (fun y hy => natAbsDiff_le_left (hc y hy))
    simpa [reportedScore, originalScore, totalWeight, compose] using h
  · have h := weighted_le_add w
      (fun y => (r.scale * g.scale) * s y)
      (fun y => conditionalScore (compose r g hmid) u y)
      (δg * r.scale + δr * g.scale) r.outcomes
      (fun y hy => natAbsDiff_le_right (hc y hy))
    simpa [reportedScore, originalScore, totalWeight, compose] using h

end FEP.StochasticComposition
