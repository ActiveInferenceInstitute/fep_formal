module
public import FepSketches.compositions.report_codec
public import FepSketches.compositions.market_sensor

@[expose] public section

/-!
# Verified report streams for the nonlinear market controller

The receiver parses packets, checks an external signature verdict on the
canonical bytes, and processes consecutive reports for a specified stream.
A control is selected on the belief before each report. The guarantees
are indexed by accepted reports. Packet arrival rates and delays are
outside the observation model.
-/

namespace FEPComposed.SignedMarket

open FEPComposed.AuthenticatedReports FEPComposed.ReportCodec
open FEPComposed.MarketSensor FEPComposed.ContinuousGate FEPComposed.AverageControl
open FEPComposed.DiscountedControl (feedback Policy)
open Filter
open scoped Topology

noncomputable section

def sensor := NonlinearSensor.system 0 le_rfl zero_lt_one

def decisions (f : ℝ) (k : State → Intensity) :
    State → List Bool → List (Intensity × ℝ)
  | _, [] => []
  | b, y :: ys =>
    paired f k b :: decisions f k (BeliefPOMDP.posterior sensor b (k b) y) ys

theorem ticks (f : ℝ) (k : State → Intensity) (b : State) (ys : List Bool) :
    (decisions f k b ys).length = ys.length := by
  induction ys generalizing b with
  | nil => rfl
  | cons y ys ih => rw [decisions, List.length_cons, ih, List.length_cons]

theorem batches (f : ℝ) (k : State → Intensity) (b : State) (xs ys : List Bool) :
    decisions f k b (xs ++ ys) =
      decisions f k b xs ++ decisions f k (observe sensor k b xs) ys := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, decisions, decisions, List.cons_append, observe_cons, ih]

variable {Key : Type*} (check : Key → Bytes → Bytes → Bool) (key : Key)
  (d s : ℕ) (packets : List Bytes)

def reports := accepted (verifier check) key d s (packets.filterMap packet)

def nextTick := cursor (verifier check) key d s (packets.filterMap packet)

def receive (k : State → Intensity) (b : State) :=
  consume (verifier check) key sensor k b d s (packets.filterMap packet)

theorem exact_ticks : nextTick check key d s packets - s =
    (reports check key d s packets).length := by
  rw [nextTick, cursor_eq]
  exact Nat.add_sub_cancel_left _ _

theorem bounded_ticks (hs : s ≤ 2^64) : nextTick check key d s packets ≤ 2^64 :=
  cursor_bound check key d s hs _

theorem received (k : State → Intensity) (b : State) :
    receive check key d s packets k b =
      (nextTick check key d s packets, observe sensor k b (reports check key d s packets)) :=
  consume_eq _ _ _ _ _ _ _ _

theorem malformed (raw : Bytes) (h : packet raw = none) (k : State → Intensity) (b : State) :
    receive check key d s (raw :: packets) k b = receive check key d s packets k b := by
  simp only [receive, List.filterMap_cons, h]

theorem rejected_packet (raw : Bytes) (p : Packet Bool Bytes) (h : packet raw = some p)
    (he : eligible (verifier check) key d s p = false) (k : State → Intensity) (b : State) :
    receive check key d s (raw :: packets) k b = receive check key d s packets k b := by
  simp only [receive,List.filterMap_cons,h,List.foldl_cons,consume,
    advance_rejected _ _ _ _ _ _ _ _ he]

theorem serial (more : List Bytes) (k : State → Intensity) (b : State) :
    let state := receive check key d s packets k b
    receive check key d s (packets ++ more) k b = receive check key d state.1 more k state.2 := by
  simp only [receive,List.filterMap_append,consume,List.foldl_append]

variable (issued : Message Bool → Prop)
    (hc : ∀ bs sig, check key bs sig = true → ∃ m, valid m ∧ issued m ∧ bs = body m)
    (stream : ℕ → List Bool)
    (hr : ∀ m, issued m → (stream m.domain)[m.seq]? = some m.payload)

include hc hr

theorem prefix_exact : reports check key d s packets =
    ((stream d).drop s).take (nextTick check key d s packets - s) :=
  origin_slice (verifier check) key issued (only_issued check key issued hc) stream hr d s _

theorem faithful (f : ℝ) (k : State → Intensity) (b : State) :
    let ys := ((stream d).drop s).take (nextTick check key d s packets - s)
    decisions f k b (reports check key d s packets) = decisions f k b ys ∧
    (receive check key d s packets k b).2 = observe sensor k b ys := by
  rw [received, prefix_exact check key d s packets issued hc stream hr]
  exact ⟨rfl,rfl⟩

/-- One stationary policy achieves the optimal expected average and, for
every delivered byte stream, realizes the controls for its accepted prefix.
An infinite sequence of accepted ticks is not asserted by this statement. -/
theorem implementation (f w : ℝ) (hf : 0 ≤ f) (hw : 0 ≤ w) :
    ∃ k : State → Intensity, ∀ b : State,
      Tendsto (average (joint f w) (feedback (paired f k)) b) atTop (𝓝 (value f w)) ∧
      (∀ r < value f w, ∀ᶠ n : ℕ in atTop, ∀ π : Policy State (Intensity × ℝ) Bool,
        r < average (joint f w) π b n) ∧
      ∀ (domain start : ℕ) (ps : List Bytes),
        let ys := ((stream domain).drop start).take (nextTick check key domain start ps - start)
        decisions f k b (reports check key domain start ps) = decisions f k b ys ∧
        (receive check key domain start ps k b).2 = observe sensor k b ys := by
  obtain ⟨k,H⟩ := average_optimum f w hf hw
  exact ⟨k, fun b ↦ ⟨(H b).1,(H b).2,fun domain start ps ↦
    faithful check key domain start ps issued hc stream hr f k b⟩⟩

end

end FEPComposed.SignedMarket
