import Curve

/-!
# Independent integer checks of the four-report experiment

Given a fixed schedule of three fair coins the denominator is 40^4.
After including the coins it is 8 * 40^4. An allowed copy has weight
40, and a refresh has the listed symbol weight. Store also the likelihood
ratio times 5^4 so all comparisons can use natural numbers.
-/
namespace FEP.FourReports

inductive Letter where
  | blank | zero | one
deriving DecidableEq, BEq

open Letter
abbrev Word := Letter × Letter × Letter × Letter
abbrev Row := Nat × Nat × Nat

def alphabet : List Letter := [blank, zero, one]
def words : List Word :=
  alphabet.flatMap fun a => alphabet.flatMap fun b =>
    alphabet.flatMap fun c => alphabet.map fun d => (a,b,c,d)

def draw : Letter → Row
  | blank => (30,30,5)
  | zero => (8,5,8)
  | one => (2,5,2)

def next (x y : Letter) : List Row :=
  if x == y then [draw y,(40,40,5)] else [draw y]

def times (x y : Row) : Row :=
  (x.1*y.1, x.2.1*y.2.1, x.2.2*y.2.2)

def entries (w : Word) : List Row :=
  let (a,b,c,d) := w
  (next a b).flatMap fun u => (next b c).flatMap fun v =>
    (next c d).map fun z => times (times (draw a) u) (times v z)

def levels (w : Word) : List Nat :=
  ((entries w).map fun r => r.2.2).eraseDups

def valid (r : Row) : Bool :=
  0 < r.1 && 0 < r.2.1 && 625*r.1 == r.2.1*r.2.2

def support : List Row := words.flatMap entries

def repeated (w : Word) : Bool :=
  let (a,b,c,d) := w
  (a != blank && a == b) || (b != blank && b == c) || (c != blank && c == d)

def counts : List Nat :=
  [1,2,3,4].map fun i => (words.filter fun w => (levels w).length == i).length

set_option maxRecDepth 8192 in
theorem joint :
    words.length = 81 ∧ support.length = 192 ∧ support.all valid = true ∧
    (support.map Prod.fst).sum = 8 * 40^4 ∧
    (support.map fun x => x.2.1).sum = 8 * 40^4 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem census :
    counts = [41,28,8,4] ∧
    (words.filter repeated).length = 40 ∧
    (words.all fun w => repeated w == (1 < (levels w).length)) = true ∧
    (words.map fun w => (levels w).length).sum = 137 ∧
    (support.map fun r => r.2.2).eraseDups.length = 15 := by
  decide +kernel


/-- A score of 1000 is the cutoff 8/5, multiplied by 625. -/
def above (w : Word) := (entries w).any fun r => 1000 < r.2.2
def below (w : Word) := (entries w).any fun r => r.2.2 < 1000
def conflicts (w : Word) := above w && below w
def mandatory := (words.filter conflicts).toFinset

/-- Grant *every* flag on selected words. On every other word, one strict
accept forces acceptance on the whole word. These are unnormalized weights. -/
def forcedSize (s : Finset Word) : Nat :=
  (words.map fun w =>
    ((entries w).map fun r =>
      if w ∈ s then (if 1000 < r.2.2 then r.2.1 else 0)
      else if above w then r.2.1 else 0).sum).sum

set_option maxRecDepth 8192 in
theorem four :
    mandatory.card = 4 ∧ forcedSize mandatory = 2378125 ∧
    (words.all fun w => !conflicts w || (entries w).all fun r =>
      (1000 < r.2.2) == (r.2.1 == 625)) = true := by
  decide +kernel

/-- Every set meeting the two necessary conditions uses at least five
words. There is no restriction on the number of bits sent on selected words. -/
theorem minimum (s : Finset Word) (sep : mandatory ⊆ s)
    (budget : 10 * forcedSize s ≤ 8 * 40^4) : 5 ≤ s.card := by
  by_contra! h
  have hle : s.card ≤ mandatory.card := by rw [four.1]; omega
  have he := Finset.eq_of_subset_of_card_le sep hle
  rw [← he, four.2.1] at budget
  norm_num at budget

def left : Word := (blank,blank,zero,zero)
def right : Word := (zero,zero,blank,blank)
def chosen (extra : Word) := insert extra mandatory

/-- Send the strict-above bit on a chosen word and no message elsewhere. -/
def tag (extra w : Word) (r : Row) : Bool :=
  decide (w ∈ chosen extra) && decide (1000 < r.2.2)

/-- A randomized public decision, in units of 1/20160. -/
def rate (extra w : Word) (bit : Bool) : Nat :=
  if bit then 20160 else
  if w ∉ chosen extra && above w then 20160 else
  if below w then 0 else 719

def calibrated (extra : Word) : Bool :=
  words.all fun w => (entries w).all fun r =>
    let v := rate extra w (tag extra w r)
    v ≤ 20160 && (r.2.2 ≤ 1000 || v == 20160) && (1000 ≤ r.2.2 || v == 0)

def value (extra : Word) (weight : Row → Nat) :=
  (words.map fun w => ((entries w).map fun r =>
    rate extra w (tag extra w r) * weight r).sum).sum

def witness (extra : Word) : Prop :=
  (chosen extra).card = 5 ∧ mandatory ⊆ chosen extra ∧
  forcedSize (chosen extra) = 1958125 ∧ calibrated extra = true ∧
  10 * value extra (fun r => r.2.1) = 20160 * (8 * 40^4) ∧
  2560000 * value extra Prod.fst = 482359 * 20160 * (8 * 40^4)

set_option maxRecDepth 8192 in
theorem construction : witness left ∧ witness right := by
  unfold witness
  decide +kernel

end FEP.FourReports
