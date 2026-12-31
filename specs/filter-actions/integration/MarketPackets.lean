import MemorySensor

/-!
# A signed two-decision tape with a duplicate and an early packet

The duplicate repeats the first payload. A caller supplies a byte verifier.
Only the first and last packets need successful verdicts. The matching
fixture in signed_reports.py signs all four packets with a fresh key.
-/

namespace FilterActions.MarketPackets

open FEPComposed FEPComposed.MarketSensor FEPComposed.SignedMarket
open FEPComposed.AuthenticatedReports FEPComposed.ReportCodec
open FEPComposed.NonlinearSensor FEPComposed.BeliefPOMDP
open FilterActions.ForecastChoice (push)

noncomputable section

def msg (n : ℕ) (y : Bool) : Message Bool := ⟨7,n,y⟩

theorem golden : body (msg 1 true) =
    [102,101,112,95,102,111,114,109,97,108,47,114,101,112,111,114,116,47,98,111,111,108,47,
     118,49,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,1,1] := by rfl

def tape (a b c d : Bytes) : List Bytes :=
  [body (msg 1 true) ++ a, body (msg 1 true) ++ b,
   body (msg 3 true) ++ c, body (msg 2 false) ++ d]

def prior := MemorySensor.binary (3/5) (by norm_num)

def after (b : State) (y : Bool) := posterior SignedMarket.sensor b (push b) y

theorem move (b : State) (x : ℝ) (hx : mass b = x) (h : 1/2 < x) (y : Bool) :
    mass (after b y) = readout y ((1+2*x+1)/5) := by
  unfold mass at hx ⊢
  rw [after,SignedMarket.sensor,bayes]
  simp only [signal,push,hx,not_le.mpr h,↓reduceIte,one_pow]

theorem first : mass (after prior true) = 16/19 := by
  rw [move prior (3/5) rfl (by norm_num)]
  norm_num [readout]

theorem second : mass (after (after prior true) false) = 14/29 := by
  rw [move _ (16/19) first (by norm_num)]
  norm_num [readout]

theorem sizes :
    (decisions (1/8) push prior [true,false]).map Prod.snd = [3/80,85/304] := by
  have hp : mass prior = 3/5 := rfl
  change [MarketHedge.position (1/8) (mass prior),
    MarketHedge.position (1/8) (mass (after prior true))] = _
  rw [hp,first,MarketHedge.long _ _ (by norm_num) (by norm_num),
    MarketHedge.long _ _ (by norm_num) (by norm_num)]
  norm_num

variable {Key : Type*} (check : Key → Bytes → Bytes → Bool) (key : Key)
    (a b c d : Bytes) (ha : a.length = 64) (hb : b.length = 64)
    (hc : c.length = 64) (hd : d.length = 64)
    (h₁ : check key (body (msg 1 true)) a = true)
    (h₂ : check key (body (msg 2 false)) d = true)

include ha hb hc hd h₁ h₂

theorem accepted_tape : reports check key 7 1 (tape a b c d) = [true,false] := by
  let ok := verifier check
  have p1 := (packet_iff _ (msg 1 true) a).mpr ⟨by decide,ha,rfl⟩
  have p2 := (packet_iff _ (msg 1 true) b).mpr ⟨by decide,hb,rfl⟩
  have p3 := (packet_iff _ (msg 3 true) c).mpr ⟨by decide,hc,rfl⟩
  have p4 := (packet_iff _ (msg 2 false) d).mpr ⟨by decide,hd,rfl⟩
  have e1 : eligible ok key 7 1 ⟨msg 1 true,a⟩ = true :=
    (eligible_iff _ _ _ _ _).mpr ⟨rfl,rfl,(ReportCodec.verified _ _ _ _).mpr ⟨show valid (msg 1 true) by decide,h₁⟩⟩
  have e2 : eligible ok key 7 2 ⟨msg 2 false,d⟩ = true :=
    (eligible_iff _ _ _ _ _).mpr ⟨rfl,rfl,(ReportCodec.verified _ _ _ _).mpr ⟨show valid (msg 2 false) by decide,h₂⟩⟩
  have stale : eligible ok key 7 2 ⟨msg 1 true,b⟩ = false := rfl
  have early : eligible ok key 7 2 ⟨msg 3 true,c⟩ = false := rfl
  simp only [reports,tape,List.filterMap_cons,p1,p2,p3,p4,List.filterMap_nil]
  rw [accepted_cons _ _ _ _ _ _ e1,(rejected _ _ _ _ _ _ stale).1,
    (rejected _ _ _ _ _ _ early).1,accepted_cons _ _ _ _ _ _ e2]
  rfl

theorem replay :
    let ps := tape a b c d
    let state := receive check key 7 1 ps push prior
    state.1 = 3 ∧ mass state.2 = 14/29 ∧
      (decisions (1/8) push prior (reports check key 7 1 ps)).map Prod.snd = [3/80,85/304] := by
  have ht := accepted_tape check key a b c d ha hb hc hd h₁ h₂
  have hn : nextTick check key 7 1 (tape a b c d) = 3 := by
    rw [nextTick,cursor_eq]
    change 1 + (reports check key 7 1 (tape a b c d)).length = 3
    rw [ht]
    rfl
  dsimp only
  rw [received,ht,hn]
  exact ⟨rfl,second,sizes⟩

end

end FilterActions.MarketPackets
