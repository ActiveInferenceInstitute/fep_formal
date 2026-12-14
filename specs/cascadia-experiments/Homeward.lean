import Std

/- Four exact finite models. The generated numerators use denominators 64 for
   cue columns, 4 for movement columns and the start law, and 8 for habits.
   A is indexed by state, then cue. A movement column holds its positive
   (target, numerator) pairs, indexed first by source and then by action. -/
namespace Homeward

abbrev Cues := List (List Nat)
abbrev Motion := List (List (List (Nat × Nat)))

-- BEGIN EXACT INPUTS
def referenceA : Cues := [
  [6, 36, 6, 2, 12, 2, 0, 0, 0, 0, 0, 0],
  [1, 6, 1, 6, 36, 6, 1, 6, 1, 0, 0, 0],
  [1, 6, 1, 6, 36, 6, 1, 6, 1, 0, 0, 0],
  [1, 6, 1, 6, 36, 6, 1, 6, 1, 0, 0, 0],
  [0, 0, 0, 1, 6, 1, 6, 36, 6, 1, 6, 1],
  [0, 0, 0, 1, 6, 1, 6, 36, 6, 1, 6, 1],
  [0, 0, 0, 1, 6, 1, 6, 36, 6, 1, 6, 1],
  [0, 0, 0, 1, 6, 1, 6, 36, 6, 1, 6, 1],
  [0, 0, 0, 1, 6, 1, 6, 36, 6, 1, 6, 1],
  [0, 0, 0, 0, 1, 7, 0, 6, 42, 0, 1, 7],
  [0, 0, 0, 0, 1, 7, 0, 6, 42, 0, 1, 7],
  [0, 0, 0, 7, 1, 0, 42, 6, 0, 7, 1, 0],
  [0, 0, 0, 7, 1, 0, 42, 6, 0, 7, 1, 0],
  [0, 0, 0, 7, 1, 0, 42, 6, 0, 7, 1, 0],
  [0, 0, 0, 7, 1, 0, 42, 6, 0, 7, 1, 0],
  [0, 0, 0, 7, 1, 0, 42, 6, 0, 7, 1, 0],
  [0, 0, 0, 7, 1, 0, 42, 6, 0, 7, 1, 0],
  [7, 1, 0, 42, 6, 0, 7, 1, 0, 0, 0, 0],
  [7, 1, 0, 42, 6, 0, 7, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 14, 2, 0, 42, 6, 0],
  [0, 0, 0, 0, 0, 0, 14, 2, 0, 42, 6, 0],
  [0, 0, 0, 0, 0, 0, 14, 2, 0, 42, 6, 0],
  [0, 0, 0, 0, 0, 0, 0, 2, 14, 0, 6, 42],
  [0, 0, 0, 0, 0, 0, 0, 2, 14, 0, 6, 42],
  [0, 0, 0, 0, 0, 0, 0, 2, 14, 0, 6, 42],
  [0, 0, 0, 0, 0, 0, 0, 2, 14, 0, 6, 42]]

def weakA : Cues := [
  [24, 12, 12, 8, 4, 4, 0, 0, 0, 0, 0, 0],
  [4, 2, 2, 24, 12, 12, 4, 2, 2, 0, 0, 0],
  [4, 2, 2, 24, 12, 12, 4, 2, 2, 0, 0, 0],
  [4, 2, 2, 24, 12, 12, 4, 2, 2, 0, 0, 0],
  [0, 0, 0, 4, 2, 2, 24, 12, 12, 4, 2, 2],
  [0, 0, 0, 4, 2, 2, 24, 12, 12, 4, 2, 2],
  [0, 0, 0, 4, 2, 2, 24, 12, 12, 4, 2, 2],
  [0, 0, 0, 4, 2, 2, 24, 12, 12, 4, 2, 2],
  [0, 0, 0, 4, 2, 2, 24, 12, 12, 4, 2, 2],
  [0, 0, 0, 4, 2, 2, 24, 12, 12, 4, 2, 2],
  [0, 0, 0, 4, 2, 2, 24, 12, 12, 4, 2, 2],
  [0, 0, 0, 4, 2, 2, 24, 12, 12, 4, 2, 2],
  [0, 0, 0, 4, 2, 2, 24, 12, 12, 4, 2, 2],
  [0, 0, 0, 4, 2, 2, 24, 12, 12, 4, 2, 2],
  [0, 0, 0, 4, 2, 2, 24, 12, 12, 4, 2, 2],
  [0, 0, 0, 4, 2, 2, 24, 12, 12, 4, 2, 2],
  [0, 0, 0, 4, 2, 2, 24, 12, 12, 4, 2, 2],
  [4, 2, 2, 24, 12, 12, 4, 2, 2, 0, 0, 0],
  [4, 2, 2, 24, 12, 12, 4, 2, 2, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 8, 4, 4, 24, 12, 12],
  [0, 0, 0, 0, 0, 0, 8, 4, 4, 24, 12, 12],
  [0, 0, 0, 0, 0, 0, 8, 4, 4, 24, 12, 12],
  [0, 0, 0, 0, 0, 0, 8, 4, 4, 24, 12, 12],
  [0, 0, 0, 0, 0, 0, 8, 4, 4, 24, 12, 12],
  [0, 0, 0, 0, 0, 0, 8, 4, 4, 24, 12, 12],
  [0, 0, 0, 0, 0, 0, 8, 4, 4, 24, 12, 12]]

def referenceB : Motion := [
  [[(0, 4)], [(0, 4)], [(0, 2), (1, 2)], [(0, 4)]],
  [[(0, 1), (1, 3)], [(0, 3), (1, 1)], [(1, 2), (2, 2)], [(1, 4)]],
  [[(1, 1), (2, 3)], [(1, 3), (2, 1)], [(2, 2), (3, 2)], [(2, 2), (17, 2)]],
  [[(2, 1), (3, 3)], [(2, 3), (3, 1)], [(3, 2), (4, 2)], [(3, 2), (18, 2)]],
  [[(3, 1), (4, 3)], [(3, 3), (4, 1)], [(4, 2), (5, 2)], [(4, 4)]],
  [[(4, 1), (5, 3)], [(4, 3), (5, 1)], [(5, 2), (6, 2)], [(5, 4)]],
  [[(5, 1), (6, 3)], [(5, 3), (6, 1)], [(6, 2), (7, 2)], [(6, 4)]],
  [[(6, 1), (7, 3)], [(6, 3), (7, 1)], [(7, 2), (8, 2)], [(7, 4)]],
  [[(7, 1), (8, 3)], [(7, 3), (8, 1)], [(8, 2), (9, 2)], [(8, 2), (19, 2)]],
  [[(8, 1), (9, 3)], [(8, 3), (9, 1)], [(9, 2), (10, 2)], [(9, 4)]],
  [[(9, 1), (10, 3)], [(9, 3), (10, 1)], [(10, 2), (11, 2)], [(10, 2), (22, 2)]],
  [[(10, 1), (11, 3)], [(10, 3), (11, 1)], [(11, 2), (12, 2)], [(11, 4)]],
  [[(11, 1), (12, 3)], [(11, 3), (12, 1)], [(12, 2), (13, 2)], [(12, 4)]],
  [[(12, 1), (13, 3)], [(12, 3), (13, 1)], [(13, 2), (14, 2)], [(13, 4)]],
  [[(13, 1), (14, 3)], [(13, 3), (14, 1)], [(14, 2), (15, 2)], [(14, 4)]],
  [[(14, 1), (15, 3)], [(14, 3), (15, 1)], [(15, 2), (16, 2)], [(15, 4)]],
  [[(15, 1), (16, 3)], [(15, 3), (16, 1)], [(16, 4)], [(16, 4)]],
  [[(2, 1), (17, 3)], [(2, 3), (17, 1)], [(17, 4)], [(17, 4)]],
  [[(3, 1), (18, 3)], [(3, 3), (18, 1)], [(18, 4)], [(18, 4)]],
  [[(8, 1), (19, 3)], [(8, 3), (19, 1)], [(19, 2), (20, 2)], [(19, 4)]],
  [[(19, 1), (20, 3)], [(19, 3), (20, 1)], [(20, 2), (21, 2)], [(20, 4)]],
  [[(20, 1), (21, 3)], [(20, 3), (21, 1)], [(21, 4)], [(21, 4)]],
  [[(10, 1), (22, 3)], [(10, 3), (22, 1)], [(22, 2), (23, 2)], [(22, 4)]],
  [[(22, 1), (23, 3)], [(22, 3), (23, 1)], [(23, 2), (24, 2)], [(23, 4)]],
  [[(23, 1), (24, 3)], [(23, 3), (24, 1)], [(24, 2), (25, 2)], [(24, 4)]],
  [[(24, 1), (25, 3)], [(24, 3), (25, 1)], [(25, 4)], [(25, 4)]]]

def blockedB : Motion := [
  [[(0, 4)], [(0, 4)], [(0, 4)], [(0, 4)]],
  [[(0, 1), (1, 3)], [(0, 3), (1, 1)], [(1, 4)], [(1, 4)]],
  [[(1, 1), (2, 3)], [(1, 3), (2, 1)], [(2, 4)], [(2, 4)]],
  [[(2, 1), (3, 3)], [(2, 3), (3, 1)], [(3, 4)], [(3, 4)]],
  [[(3, 1), (4, 3)], [(3, 3), (4, 1)], [(4, 4)], [(4, 4)]],
  [[(4, 1), (5, 3)], [(4, 3), (5, 1)], [(5, 4)], [(5, 4)]],
  [[(5, 1), (6, 3)], [(5, 3), (6, 1)], [(6, 4)], [(6, 4)]],
  [[(6, 1), (7, 3)], [(6, 3), (7, 1)], [(7, 4)], [(7, 4)]],
  [[(7, 1), (8, 3)], [(7, 3), (8, 1)], [(8, 4)], [(8, 4)]],
  [[(8, 1), (9, 3)], [(8, 3), (9, 1)], [(9, 4)], [(9, 4)]],
  [[(9, 1), (10, 3)], [(9, 3), (10, 1)], [(10, 4)], [(10, 4)]],
  [[(10, 1), (11, 3)], [(10, 3), (11, 1)], [(11, 4)], [(11, 4)]],
  [[(11, 1), (12, 3)], [(11, 3), (12, 1)], [(12, 4)], [(12, 4)]],
  [[(12, 1), (13, 3)], [(12, 3), (13, 1)], [(13, 4)], [(13, 4)]],
  [[(13, 1), (14, 3)], [(13, 3), (14, 1)], [(14, 4)], [(14, 4)]],
  [[(14, 1), (15, 3)], [(14, 3), (15, 1)], [(15, 4)], [(15, 4)]],
  [[(15, 1), (16, 3)], [(15, 3), (16, 1)], [(16, 4)], [(16, 4)]],
  [[(2, 1), (17, 3)], [(2, 3), (17, 1)], [(17, 4)], [(17, 4)]],
  [[(3, 1), (18, 3)], [(3, 3), (18, 1)], [(18, 4)], [(18, 4)]],
  [[(8, 1), (19, 3)], [(8, 3), (19, 1)], [(19, 4)], [(19, 4)]],
  [[(19, 1), (20, 3)], [(19, 3), (20, 1)], [(20, 4)], [(20, 4)]],
  [[(20, 1), (21, 3)], [(20, 3), (21, 1)], [(21, 4)], [(21, 4)]],
  [[(10, 1), (22, 3)], [(10, 3), (22, 1)], [(22, 4)], [(22, 4)]],
  [[(22, 1), (23, 3)], [(22, 3), (23, 1)], [(23, 4)], [(23, 4)]],
  [[(23, 1), (24, 3)], [(23, 3), (24, 1)], [(24, 4)], [(24, 4)]],
  [[(24, 1), (25, 3)], [(24, 3), (25, 1)], [(25, 4)], [(25, 4)]]]

def preferences : List Int := [-2, 1, 2, -2, 1, 2, -2, 1, 2, -2, 1, 4]

def initial : List Nat := [3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def referenceE : List Nat := [1, 1, 4, 2]

def uniformE : List Nat := [2, 2, 2, 2]
-- END EXACT INPUTS

structure Model where
  cues : Cues
  motion : Motion
  habits : List Nat

def reference : Model := ⟨referenceA, referenceB, referenceE⟩
def uninformativeOdor : Model := ⟨weakA, referenceB, referenceE⟩
def uniformHabit : Model := ⟨referenceA, referenceB, uniformE⟩
def noUpstream : Model := ⟨referenceA, blockedB, referenceE⟩

def validMotion (b : Motion) : Bool :=
  b.length == 26 && b.all fun actions =>
    actions.length == 4 && actions.all fun col =>
      (col.map Prod.snd).sum == 4 &&
      (col.map Prod.fst).eraseDups.length == col.length &&
      col.all fun e => decide (e.1 < 26 ∧ e.2 > 0)

def valid (m : Model) : Bool :=
  m.cues.length == 26 && m.cues.all (fun col => col.length == 12 && col.sum == 64) &&
  validMotion m.motion && m.habits.length == 4 && m.habits.sum == 8 &&
  m.habits.all (fun v => v > 0) && initial.length == 26 && initial.sum == 4 &&
  preferences == [-2,1,2,-2,1,2,-2,1,2,-2,1,4]

theorem reference_valid : valid reference = true := by decide +kernel
theorem odor_valid : valid uninformativeOdor = true := by decide +kernel
theorem habit_valid : valid uniformHabit = true := by decide +kernel
theorem blocked_valid : valid noUpstream = true := by decide +kernel

-- Within each habitat, odor weights are proportional to (2,1,1) at every state.
def independent (col : List Nat) : Bool :=
  [0,3,6,9].all fun i =>
    col.getD i 0 == 2 * col.getD (i+1) 0 && col.getD (i+1) 0 == col.getD (i+2) 0

theorem odor_independent : uninformativeOdor.cues.all independent = true := by decide +kernel

def habitatMarginals (col : List Nat) : List Nat :=
  [0,3,6,9].map fun i => col.getD i 0 + col.getD (i+1) 0 + col.getD (i+2) 0

theorem odor_preserves_habitat :
    uninformativeOdor.cues.map habitatMarginals = reference.cues.map habitatMarginals := by
  decide +kernel

theorem habit_uniform : uniformHabit.habits = [2,2,2,2] := by decide +kernel

-- The prior weights use a common denominator, as do the likelihood entries.
def cueJoint (prior : List Nat) (m : Model) (cue : Nat) : List Nat :=
  (prior.zip m.cues).map fun p => p.1 * p.2.getD cue 0

-- For marine/faint under the initial law the evidence denominator is 4 * 64.
def joint (m : Model) : List Nat := cueJoint initial m 1

/-- Equality of all normalized coordinates, expressed by cross multiplication.
    Both normalizers must be positive, even when the vectors agree. -/
def SamePosterior (x y : List Nat) : Prop :=
  0 < x.sum ∧ 0 < y.sum ∧ x.map (· * y.sum) = y.map (· * x.sum)

theorem sum_scale (x : List Nat) (a : Nat) : (x.map (· * a)).sum = x.sum * a := by
  induction x with
  | nil => simp
  | cons _ _ ih => simp [ih, Nat.add_mul]

/-- For finite integer weights with positive totals, equality after conditioning
    is equivalent to a single positive rational rescaling on every coordinate. -/
theorem same_posterior_iff_proportional (x y : List Nat) (hx : 0 < x.sum) (hy : 0 < y.sum) :
    SamePosterior x y ↔ ∃ a b : Nat, 0 < a ∧ 0 < b ∧ x.map (· * a) = y.map (· * b) := by
  constructor
  · exact fun h => ⟨y.sum, x.sum, hy, hx, h.2.2⟩
  · rintro ⟨a, b, ha, _, scaled⟩
    have total : x.sum * a = y.sum * b := by
      rw [← sum_scale, ← sum_scale, scaled]
    refine ⟨hx, hy, ?_⟩
    apply (List.map_inj_right (fun _ _ h => Nat.eq_of_mul_eq_mul_right ha h)).mp
    calc
      _ = (x.map (· * a)).map (· * y.sum) := by
        simp only [List.map_map, Function.comp_def, Nat.mul_right_comm _ y.sum a]
      _ = (y.map (· * b)).map (· * y.sum) := by rw [scaled]
      _ = _ := by
        simp only [List.map_map, Function.comp_def, Nat.mul_assoc, total, Nat.mul_comm b y.sum]

-- Compare all cue indices, including those outside the initial support.
def odorScale (cue : Nat) : Nat × Nat :=
  [(4,1), (1,3), (2,1)].getD (cue % 3) (0,0)

theorem initial_cue_partition (i : Fin 12) :
    let x := cueJoint initial reference i.val
    let y := cueJoint initial uninformativeOdor i.val
    let k := odorScale i.val
    0 < k.1 ∧ 0 < k.2 ∧ x.map (· * k.1) = y.map (· * k.2) ∧
    ((0 < x.sum ∧ 0 < y.sum ∧ x.sum ≠ y.sum) ↔ i.val < 9) ∧
    ((x.sum = 0 ∧ y.sum = 0) ↔ 9 ≤ i.val) := by
  revert i
  decide +kernel

theorem initial_posteriors (i : Fin 12) :
    SamePosterior (cueJoint initial reference i.val)
      (cueJoint initial uninformativeOdor i.val) ↔ i.val < 9 := by
  obtain ⟨ha, hb, eq, pos, zero⟩ := initial_cue_partition i
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    intro hn
    exact (Nat.ne_of_gt h.1) (zero.mpr hn).1
  · intro hi
    have hp := pos.mpr hi
    exact (same_posterior_iff_proportional _ _ hp.1 hp.2.1).mpr ⟨_, _, ha, hb, eq⟩

-- Change the prior to weights 1 and 24 at indices 0 and 17 (total 25).
def alternativePrior : List Nat :=
  (List.range 26).map fun s => if s = 0 then 1 else if s = 17 then 24 else 0

/-- With cue 1 the normalizers agree at 60/(25 * 64), while the two
    supported states exchange their order of posterior probability. -/
theorem equal_evidence_reversal :
    let x := cueJoint alternativePrior reference 1
    let y := cueJoint alternativePrior uninformativeOdor 1
    alternativePrior.sum = 25 ∧ x.sum = 60 ∧ y.sum = 60 ∧
    x.getD 0 0 = 36 ∧ x.getD 17 0 = 24 ∧ y.getD 0 0 = 12 ∧ y.getD 17 0 = 48 ∧
    x.getD 17 0 < x.getD 0 0 ∧ y.getD 0 0 < y.getD 17 0 ∧ ¬ SamePosterior x y := by
  unfold SamePosterior
  decide +kernel

def firstUpdate (m : Model) (evidence : Nat) : Prop :=
  (joint m).sum = evidence ∧ evidence > 0 ∧
  19 * (joint m).getD 0 0 = 18 * evidence ∧ 19 * (joint m).getD 1 0 = evidence

instance (m : Model) (e : Nat) : Decidable (firstUpdate m e) := by
  unfold firstUpdate
  infer_instance

theorem reference_bayes : firstUpdate reference 114 := by decide +kernel
theorem odor_bayes : firstUpdate uninformativeOdor 38 := by decide +kernel
theorem habit_bayes : firstUpdate uniformHabit 114 := by decide +kernel
theorem blocked_bayes : firstUpdate noUpstream 114 := by decide +kernel

def targets (b : Motion) (s : Nat) : List Nat :=
  ((b.getD s []).flatten).map Prod.fst

/-- A path following positive entries under any action sequence. -/
inductive Walk (b : Motion) : Nat → Nat → Nat → Prop
  | start (s : Nat) : Walk b s 0 s
  | step {s n u v} : Walk b s n u → v ∈ targets b u → Walk b s (n+1) v

-- Under action 2 (upstream) at sea, the agent predicts 2/4 probability
-- of staying and the blocked process assigns 4/4.
theorem upstream_at_sea :
    (reference.motion.getD 0 []).getD 2 [] = [(0,2),(1,2)] ∧
    (noUpstream.motion.getD 0 []).getD 2 [] = [(0,4)] := by decide +kernel

theorem blocked_closed : targets noUpstream.motion 0 = [0,0,0,0] := by decide +kernel

theorem blocked_stays_at_sea {n t : Nat} (h : Walk noUpstream.motion 0 n t) : t = 0 := by
  induction h with
  | start => rfl
  | step _ edge ih =>
    rw [ih, blocked_closed] at edge
    simpa using edge

theorem blocked_never_home (n : Nat) : ¬ Walk noUpstream.motion 0 n 25 := by
  intro path
  have impossible := blocked_stays_at_sea path
  contradiction

def depth (s : Nat) : Nat :=
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,3,4,9,10,11,11,12,13,14].getD s 0

theorem reference_edges :
    (List.range 26).all (fun s => (targets reference.motion s).all fun t =>
      decide (t < 26 ∧ depth t ≤ depth s + 1)) = true := by decide +kernel

theorem distance_bound {s n t : Nat} (path : Walk reference.motion s n t)
    (hs : s < 26) : t < 26 ∧ depth t ≤ depth s + n := by
  induction path with
  | start => exact ⟨hs, Nat.le_refl _⟩
  | step _ edge ih =>
    have row := List.all_eq_true.mp reference_edges _ (List.mem_range.mpr ih.1)
    have limit := of_decide_eq_true (List.all_eq_true.mp row _ edge)
    exact ⟨limit.1, Nat.le_trans limit.2 (Nat.add_le_add_right ih.2 1)⟩

theorem home_from_sea {n : Nat} (path : Walk reference.motion 0 n 25) : 14 ≤ n := by
  simpa [depth] using (distance_bound path (by decide)).2

def priorSupport := (List.range 26).filter fun s => initial.getD s 0 > 0

theorem prior_support : priorSupport = [0,1] := by decide +kernel

theorem home_from_prior {n s : Nat} (path : Walk reference.motion s n 25)
    (hs : s ∈ priorSupport) : 13 ≤ n := by
  simp [prior_support] at hs
  rcases hs with rfl | rfl
  · exact Nat.le_trans (by decide : 13 ≤ 14) (home_from_sea path)
  · have h := (distance_bound path (by decide)).2
    simp [depth] at h
    omega

theorem from_outlet {s n : Nat} (h1 : Walk reference.motion s n 1) :
    Walk reference.motion s (n+13) 25 := by
  have h2 := Walk.step (v := 2) h1 (by decide +kernel)
  have h3 := Walk.step (v := 3) h2 (by decide +kernel)
  have h4 := Walk.step (v := 4) h3 (by decide +kernel)
  have h5 := Walk.step (v := 5) h4 (by decide +kernel)
  have h6 := Walk.step (v := 6) h5 (by decide +kernel)
  have h7 := Walk.step (v := 7) h6 (by decide +kernel)
  have h8 := Walk.step (v := 8) h7 (by decide +kernel)
  have h9 := Walk.step (v := 9) h8 (by decide +kernel)
  have h10 := Walk.step (v := 10) h9 (by decide +kernel)
  have h11 := Walk.step (v := 22) h10 (by decide +kernel)
  have h12 := Walk.step (v := 23) h11 (by decide +kernel)
  have h13 := Walk.step (v := 24) h12 (by decide +kernel)
  exact Walk.step h13 (by decide +kernel)

theorem outlet_path : Walk reference.motion 1 13 25 :=
  from_outlet (n := 0) (.start 1)

theorem reference_path : Walk reference.motion 0 14 25 :=
  from_outlet (n := 1) (.step (.start 0) (by decide +kernel))

theorem odor_path : Walk uninformativeOdor.motion 0 14 25 := reference_path
theorem habit_path : Walk uniformHabit.motion 0 14 25 := reference_path

end Homeward
