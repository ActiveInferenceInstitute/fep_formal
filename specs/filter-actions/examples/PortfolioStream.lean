import FepSketches.composed

/-!
# Carried portfolios on accepted report streams

One frame records the next accepted tick, the controller state and the
physical book. The action at tick n uses the state before the report.
An external move indexed by n is booked after execution. This move is
supplied separately and need not agree with the model forecast.

The signed report contract concerns only the accepted payloads. Neither
timeliness of delivery nor authenticity of external moves is assumed.
-/

namespace FilterActions.PortfolioStream

open FEPComposed.PortfolioControl FEPComposed.PortfolioImpact
open FEPComposed.AuthenticatedReports FEPComposed.ReportCodec
open FEPComposed.SignedMarket (reports nextTick)
open FEPComposed.DiscountedControl (feedback Policy)
open FEPComposed.AverageControl (average expect Solution optimal_average all_histories)
open Filter
open scoped Topology

noncomputable section

structure Frame (I : Type) where
  tick : ℕ
  state : State I
  book : Book I

variable {I : Type}

def aligned (z : Frame I) : Prop := z.book.units = pos z.state.2

variable [Fintype I] (t : Terms I) (p : Impact I)
  (k : State I → Action I) (move : ℕ → I → ℝ)

def trade (z : Frame I) : Event I := (pos (k z.state).2, move z.tick)

def advance (z : Frame I) (y : Bool) : Frame I where
  tick := z.tick + 1
  state := (joint t p).update z.state (k z.state) y
  book := after p.strength p.loading t.fee t.slip z.book (trade k move z).1 (trade k move z).2

theorem advance_state (z : Frame I) (y : Bool) :
    (advance t p k move z y).state =
      (FEPComposed.BeliefPOMDP.posterior FEPComposed.SignedMarket.sensor
        z.state.1 (k z.state).1 y, (k z.state).2) := rfl

theorem advance_aligned (z : Frame I) (y : Bool) :
    aligned (advance t p k move z y) :=
  after_units p.strength p.loading t.fee t.slip z.book (pos (k z.state).2) (move z.tick)

def rollout (z : Frame I) (ys : List Bool) : Frame I :=
  ys.foldl (advance t p k move) z

/-- The pre-decision frames suffice to recover every action and fill. -/
def history : Frame I → List Bool → List (Frame I)
  | _, [] => []
  | z, y :: ys => z :: history (advance t p k move z y) ys

theorem rollout_cons (z : Frame I) (y : Bool) (ys : List Bool) :
    rollout t p k move z (y :: ys) = rollout t p k move (advance t p k move z y) ys := rfl

theorem rollout_append (z : Frame I) (xs ys : List Bool) :
    rollout t p k move z (xs ++ ys) = rollout t p k move (rollout t p k move z xs) ys :=
  List.foldl_append

theorem history_append (z : Frame I) (xs ys : List Bool) :
    history t p k move z (xs ++ ys) =
      history t p k move z xs ++ history t p k move (rollout t p k move z xs) ys := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, history, history, rollout_cons, ih, List.cons_append]

theorem tick_count (z : Frame I) (ys : List Bool) :
    (rollout t p k move z ys).tick = z.tick + ys.length := by
  induction ys generalizing z with
  | nil => rfl
  | cons y ys ih =>
    rw [rollout_cons, ih, List.length_cons]
    change z.tick + 1 + _ = _
    omega

theorem ticks (z : Frame I) (ys : List Bool) :
    (history t p k move z ys).map Frame.tick = List.range' z.tick ys.length := by
  induction ys generalizing z with
  | nil => rfl
  | cons y ys ih =>
    rw [history, List.map_cons, ih, List.length_cons, List.range'_succ]
    rfl

theorem rollout_aligned (z : Frame I) (hz : aligned z) (ys : List Bool) :
    aligned (rollout t p k move z ys) := by
  induction ys generalizing z with
  | nil => exact hz
  | cons y ys ih => exact ih _ (advance_aligned t p k move z y)

theorem physical (z : Frame I) (ys : List Bool) :
    (rollout t p k move z ys).book =
      run p.strength p.loading t.fee t.slip z.book
        ((history t p k move z ys).map (trade k move)) := by
  induction ys generalizing z with
  | nil => rfl
  | cons y ys ih =>
    rw [rollout_cons, ih, history, List.map_cons]
    rfl

theorem path_wealth (z : Frame I) (hz : aligned z) (ys : List Bool) :
    let final := rollout t p k move z ys
    let xs := (history t p k move z ys).map (trade k move)
    wealth final.book - wealth z.book =
      gross xs - costs t.fee t.slip (pos z.state.2) xs +
        (potential p.strength p.loading (pos final.state.2) -
          potential p.strength p.loading (pos z.state.2)) := by
  dsimp only
  have he := rollout_aligned t p k move z hz ys
  unfold aligned at hz he
  rw [← he, ← hz, physical, pathwise]

def error (z : Frame I) : ℝ :=
  ∑ i, pos (k z.state).2 i * (move z.tick i - forecast t (mass z.state) i)

def charge (z : Frame I) : ℝ :=
  FEPComposed.NonlinearAverage.plant.stage z.state.1 (k z.state).1 +
    t.weight * penalty t (pos (k z.state).2)

def modeled (z : Frame I) : ℝ := (joint t p).stage z.state (k z.state)

theorem reconcile_step (z : Frame I) (hz : aligned z) (y : Bool) :
    modeled t p k z = charge t k z - t.weight *
      (wealth (advance t p k move z y).book - wealth z.book - error t k move z) := by
  rw [modeled, settlement t p z.state (k z.state) z.book hz, one_step, charge, error]
  change _ = _ - _ * (wealth (after p.strength p.loading t.fee t.slip z.book
    (pos (k z.state).2) (move z.tick)) - _ - _)
  rw [one_step]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-- For arbitrary realized moves the exact discrepancy between the model
bill and charges less weighted wealth gain is the weighted sum of signed
forecast errors on the positions chosen before each report. -/
theorem reconcile (z : Frame I) (hz : aligned z) (ys : List Bool) :
    let frames := history t p k move z ys
    (frames.map (modeled t p k)).sum = (frames.map (charge t k)).sum - t.weight *
      (wealth (rollout t p k move z ys).book - wealth z.book -
        (frames.map (error t k move)).sum) := by
  induction ys generalizing z with
  | nil => simp [history, rollout]
  | cons y ys ih =>
    dsimp only
    rw [history, rollout_cons, List.map_cons, List.map_cons, List.map_cons,
      List.sum_cons, List.sum_cons, List.sum_cons, reconcile_step t p k move z hz y,
      ih _ (advance_aligned t p k move z y)]
    ring

variable {Key : Type*} (check : Key → Bytes → Bytes → Bool) (key : Key)
  (d : ℕ) (z : Frame I) (packets : List Bytes)

/-- Final frame and the ordered pre-decision frames. The latter retain
an audit trail and can be discarded between batches. -/
def receive : Frame I × List (Frame I) :=
  let ys := reports check key d z.tick packets
  (rollout t p k move z ys, history t p k move z ys)

theorem received_tick :
    (receive t p k move check key d z packets).1.tick = nextTick check key d z.tick packets := by
  simp only [receive, tick_count, reports, nextTick, cursor_eq]

theorem received_aligned (hz : aligned z) :
    aligned (receive t p k move check key d z packets).1 :=
  rollout_aligned t p k move z hz _

theorem received_ticks :
    (receive t p k move check key d z packets).2.map Frame.tick =
      List.range' z.tick (nextTick check key d z.tick packets - z.tick) := by
  rw [FEPComposed.SignedMarket.exact_ticks]
  exact ticks t p k move z _

theorem malformed (raw : Bytes) (h : packet raw = none) :
    receive t p k move check key d z (raw :: packets) =
      receive t p k move check key d z packets := by
  simp only [receive, reports, List.filterMap_cons, h]

theorem rejected_packet (raw : Bytes) (a : Packet Bool Bytes) (h : packet raw = some a)
    (he : eligible (verifier check) key d z.tick a = false) :
    receive t p k move check key d z (raw :: packets) =
      receive t p k move check key d z packets := by
  simp only [receive, reports, List.filterMap_cons, h,
    (rejected (verifier check) key d z.tick a (packets.filterMap packet) he).1]

theorem accepted_packet (raw : Bytes) (a : Packet Bool Bytes) (h : packet raw = some a)
    (he : eligible (verifier check) key d z.tick a = true) :
    let tail := receive t p k move check key d (advance t p k move z a.message.payload) packets
    receive t p k move check key d z (raw :: packets) = (tail.1, z :: tail.2) := by
  simp only [receive, reports, List.filterMap_cons, h, accepted_cons _ _ _ _ _ _ he,
    rollout_cons, history]
  rfl

theorem serial (more : List Bytes) :
    let first := receive t p k move check key d z packets
    let second := receive t p k move check key d first.1 more
    receive t p k move check key d z (packets ++ more) = (second.1, first.2 ++ second.2) := by
  have he := received_tick t p k move check key d z packets
  simp only [receive, reports, nextTick] at he
  simp only [receive, reports, List.filterMap_append, accepted_append, rollout_append,
    history_append, he]

variable (v : State I → ℝ)

/-- The innovation in next-state bias has zero conditional mean under
the modeled report probabilities for the selected action. -/
def innovation (z : Frame I) (y : Bool) : ℝ :=
  v (advance t p k move z y).state - expect (joint t p) v z.state (k z.state)

theorem centered :
    ∑ y, (joint t p).observation z.state (k z.state) y * innovation t p k move v z y = 0 := by
  simp only [innovation, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, FEP.FiniteLaw.sum_one,
    one_mul]
  exact sub_self _

def innovations : Frame I → List Bool → ℝ
  | _, [] => 0
  | b, y :: ys =>
    innovation t p k move v b y + innovations (advance t p k move b y) ys

theorem telescope (g : ℝ) (S : Solution (joint t p) g v k) (ys : List Bool) :
    ((history t p k move z ys).map (modeled t p k)).sum =
      ys.length * g + v z.state - v (rollout t p k move z ys).state +
        innovations t p k move v z ys := by
  induction ys generalizing z with
  | nil => simp [history, rollout, innovations]
  | cons y ys ih =>
    have he := S.achieves z.state
    rw [FEPComposed.AverageControl.step] at he
    rw [history, List.map_cons, List.sum_cons, ih, List.length_cons, Nat.cast_succ,
      rollout_cons, innovations, innovation, modeled]
    linarith only [he]

/-- Charges less weighted change of marked wealth, computed solely from
the starting frame and the receipt. -/
def realized (out : Frame I × List (Frame I)) : ℝ :=
  (out.2.map (charge t k)).sum - t.weight * (wealth out.1.book - wealth z.book)

def deviation (ys : List Bool) : ℝ :=
  innovations t p k move v z ys -
    t.weight * ((history t p k move z ys).map (error t k move)).sum

theorem path_gain (hz : aligned z) (g : ℝ) (S : Solution (joint t p) g v k) (ys : List Bool) :
    realized t k z (rollout t p k move z ys, history t p k move z ys) -
      ys.length * g - deviation t p k move z v ys =
        v z.state - v (rollout t p k move z ys).state := by
  have he := telescope t p k move z v g S ys
  rw [reconcile t p k move z hz] at he
  simp only [realized, deviation]
  linarith only [he]

variable (issued : Message Bool → Prop)
    (hc : ∀ bs sig, check key bs sig = true → ∃ m, valid m ∧ issued m ∧ bs = body m)
    (stream : ℕ → List Bool)
    (hr : ∀ m, issued m → (stream m.domain)[m.seq]? = some m.payload)

def sourceSlice :=
  ((stream d).drop z.tick).take (nextTick check key d z.tick packets - z.tick)

include hc hr

theorem faithful :
    let ys := sourceSlice check key d z packets stream
    receive t p k move check key d z packets =
      (rollout t p k move z ys, history t p k move z ys) := by
  unfold receive
  rw [FEPComposed.SignedMarket.prefix_exact check key d z.tick packets issued hc stream hr]
  rfl

theorem tracking (hz : aligned z) (g C : ℝ) (hC : ∀ b, |v b| ≤ C)
    (S : Solution (joint t p) g v k) :
    let ys := sourceSlice check key d z packets stream
    |realized t k z (receive t p k move check key d z packets) -
      ys.length * g - deviation t p k move z v ys| ≤ 2*C := by
  dsimp only
  rw [faithful t p k move check key d z packets issued hc stream hr,
    path_gain t p k move z v hz g S, two_mul]
  exact (abs_sub _ _).trans (add_le_add (hC _) (hC _))

/-- The same feedback works at every impact strength. The limit concerns
expected costs under the model. The second guarantee is deterministic
and finite, conditional on the verifier contract and the issued stream.
It neither requires nor implies convergence along arbitrary deliveries. -/
theorem implementation :
    ∃ f : State I → Action I, ∀ j : Impact I, ∃ (h : State I → ℝ) (C : ℝ),
      (∀ b : State I,
        Tendsto (average (joint t j) (feedback f) b) atTop (𝓝 (value t)) ∧
        ∀ r < value t, ∀ᶠ n : ℕ in atTop, ∀ π : Policy (State I) (Action I) Bool,
          r < average (joint t j) π b n) ∧
      ∀ (R : ℕ → I → ℝ) (b : Frame I), aligned b → ∀ (domain : ℕ) (ps : List Bytes),
        let ys := sourceSlice check key domain b ps stream
        let out := receive t j f R check key domain b ps
        out = (rollout t j f R b ys, history t j f R b ys) ∧
          |realized t f b out - ys.length * value t - deviation t j f R b h ys| ≤ 2*C := by
  obtain ⟨f,hf⟩ := common_feedback t
  refine ⟨f, fun j ↦ ?_⟩
  obtain ⟨h,S⟩ := hf j
  obtain ⟨C,hC⟩ := S.bounded
  refine ⟨h, C, fun b ↦ ⟨optimal_average S b, all_histories S b⟩, ?_⟩
  intro R b hb domain ps
  exact ⟨faithful t j f R check key domain b ps issued hc stream hr,
    tracking t j f R check key domain b ps h issued hc stream hr hb (value t) C hC S⟩

end

end FilterActions.PortfolioStream
