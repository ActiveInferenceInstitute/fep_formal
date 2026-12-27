import FepSketches.adaptive_value

/-!
# From an irregular derivative approximation to control regret

Each packet can observe a different smooth coordinate on a different
segment. The bound charges a packet only when it arrives. A joint sensor
score can account for dependence within one packet. Products across packets
require a valid likelihood factorization on the chosen hypotheses.
-/
namespace FEP.JetEvidence
open FEP.PacketFusion FEP.JetTransport FEP.AdaptiveValue FEP.AdaptiveValue.Dynamic
  FEP.PolicyTrees Finset Set

noncomputable section
variable {X : Type*}

/-- f can be any derivative coordinate. The derivative bound is local
to the interval from the expansion origin to the acquisition time. -/
structure Reading (X : Type*) where
  f : X → ℝ → ℝ
  n : ℕ
  origin : ℝ
  sampled : ℝ
  arrived : ℝ
  causal : sampled ≤ arrived
  segment : origin ≠ sampled
  C : ℝ
  smooth : ∀ x, ContDiff ℝ (n+1) (f x)
  bound : ∀ x u, u ∈ uIoo origin sampled → |iteratedDeriv (n+1) (f x) u| ≤ C
  L : ℝ → ℝ
  rangeL : ∀ v, L v ∈ Icc (0:ℝ) 1
  K : ℝ
  nonneg : 0 ≤ K
  modulus : ∀ v w, |L v - L w| ≤ K * |v-w|

def approx (r : Reading X) (x : X) :=
  series (fun j => iteratedDeriv j (r.f x) r.origin) r.n (r.sampled-r.origin)

def make (r : Reading X) (v : X → ℝ) : Packet X where
  sampled := r.sampled
  arrived := r.arrived
  causal := r.causal
  score x := r.L (v x)
  nonneg _ := (r.rangeL _).1
  bounded _ := (r.rangeL _).2

def actual (r : Reading X) := make r (fun x => r.f x r.sampled)
def forecast (r : Reading X) := make r (approx r)

def charge (t : ℝ) (r : Reading X) :=
  if r.arrived ≤ t then r.K * (r.C * |r.sampled-r.origin|^(r.n+1) /
    ((r.n+1).factorial : ℝ)) else 0

def budget (t : ℝ) (rs : List (Reading X)) := (rs.map (charge t)).sum

theorem single (t : ℝ) (r : Reading X) (x : X) :
    |factor t (actual r) x - factor t (forecast r) x| ≤ charge t r := by
  by_cases h : r.arrived ≤ t
  · simp only [factor, actual, forecast, make, h, charge, ↓reduceIte]
    exact (r.modulus _ _).trans (mul_le_mul_of_nonneg_left
      (truncation_bound (r.f x) _ _ _ _ r.segment (r.smooth x) (r.bound x)) r.nonneg)
  · simp [factor, actual, forecast, make, charge, h]

theorem small (t : ℝ) (e : Packet X) (x : X) : |factor t e x| ≤ 1 := by
  unfold factor
  split
  · rw [abs_of_nonneg (e.nonneg x)]; exact e.bounded x
  · simp

theorem bounded_product (t : ℝ) (es : List (Packet X)) (x : X) : |weight t es x| ≤ 1 := by
  induction es with
  | nil => simp [weight]
  | cons e es ih =>
    change |factor t e x * weight t es x| ≤ 1
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (small t e x)).trans ih

theorem product_error (t : ℝ) (rs : List (Reading X)) (x : X) :
    |weight t (rs.map actual) x - weight t (rs.map forecast) x| ≤ budget t rs := by
  induction rs with
  | nil => simp [budget]
  | cons r rs ih =>
    let a := factor t (actual r) x
    let b := factor t (forecast r) x
    let v := weight t (rs.map actual) x
    let w := weight t (rs.map forecast) x
    change |a*v - b*w| ≤ charge t r + budget t rs
    rw [show a*v - b*w = (a-b)*v + b*(v-w) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (bounded_product t _ x)).trans (single t r x)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (small t _ x)).trans ih

variable [Fintype X]

theorem raw (p : FiniteLaw X) (t : ℝ) (rs : List (Reading X)) :
    PacketFusion.discrepancy p t (rs.map actual) (rs.map forecast) ≤ budget t rs := by
  calc
    _ ≤ ∑ x, p x * budget t rs := sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (product_error t rs x) (p.nonneg x)
    _ = _ := by rw [← sum_mul, p.sum_one, one_mul]

/-- The forecast normalizer is positive whenever its error budget is
strictly below the exact evidence. -/
theorem safe (p : FiniteLaw X) (t : ℝ) (rs : List (Reading X))
    (h : budget t rs < evidence p t (rs.map actual)) :
    0 < evidence p t (rs.map forecast) := by
  have he := (evidence_error p t (rs.map actual) (rs.map forecast)).trans (raw p t rs)
  linarith [(abs_le.mp he).2]

theorem posterior (p : FiniteLaw X) (t : ℝ) (rs : List (Reading X))
    (h : budget t rs < evidence p t (rs.map actual)) (δ ε : ℝ) (hd : 0 < δ)
    (hz : δ ≤ evidence p t (rs.map actual)) (he : budget t rs ≤ ε) :
    (∑ x, |fuse p t (rs.map actual) (hd.trans_le hz) x -
      fuse p t (rs.map forecast) (safe p t rs h) x|) ≤ 2 * ε / δ := by
  refine (fusion_error p t _ _ _ _).trans ?_
  have hn := (abs_nonneg _).trans ((evidence_error p t _ _).trans ((raw p t rs).trans he))
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((raw p t rs).trans he)
    (show (0:ℝ) ≤ 2 by norm_num)) (hd.le.trans hz)).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) hd hz

variable {B U O Z : Type*} [Fintype B] [Fintype U] [Fintype O] [Fintype Z]

/-- The common continuation cost may depend on the node, command and
latent trajectory. The two laws integrate that same continuation.
The surrogate may use a different observation alphabet. -/
theorem control (m : PolicyTreeModel B U O) (s : PolicyTreeModel B U Z)
    (r : Rule B U) (γ : ℝ) (hg : 0 < γ) (δ ε C : ℝ) (hd : 0 < δ) (he : ε < δ) (hc : 0 ≤ C)
    (localModel : ∀ i b a, ∃ (p : FiniteLaw X) (t : ℝ) (rs : List (Reading X))
      (c : X → U → ℝ) (hz : δ ≤ evidence p t (rs.map actual)) (hb : budget t rs ≤ ε),
      (∀ x u, |c x u| ≤ C) ∧
      backup m i (value s r γ i) b a = cost (fuse p t (rs.map actual) (hd.trans_le hz)) c a ∧
      backup s i (value s r γ i) b a = cost (fuse p t (rs.map forecast)
        (safe p t rs ((hb.trans_lt he).trans_le hz))) c a)
    (n : ℕ) (b : B) :
    evaluate m (optimal s r γ) r γ n b - value m r γ n b ≤ 4 * n * C * ε / δ := by
  let R := 2 * ε / δ * C
  have bounds (i : ℕ) (x : B) (a : U) :
      -R ≤ Dynamic.discrepancy m r γ s i x a ∧ Dynamic.discrepancy m r γ s i x a ≤ R := by
    obtain ⟨p, t, rs, c, hz, hb, H, h₁, h₂⟩ := localModel i x a
    apply abs_le.mp
    rw [Dynamic.discrepancy, h₁, h₂]
    exact (cost_error _ _ _ C H a).trans
      (mul_le_mul_of_nonneg_right (posterior p t rs ((hb.trans_lt he).trans_le hz)
        δ ε hd hz hb) hc)
  refine (transfer_bound m r γ s hg (-R) R bounds n b).trans ?_
  unfold R
  exact le_of_eq (by ring)

end
end FEP.JetEvidence
