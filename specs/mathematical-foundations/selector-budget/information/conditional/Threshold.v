(* Conditional cutoff theorem. The probabilistic reductions are hypotheses:
   an upper estimate for arbitrary channels and a small-action lower estimate
   for the exponential tilt. This file proves the remaining quantifiers. *)
From Coq Require Import Reals Psatz.
Open Scope R_scope.

Definition shift_ok (x L v:R) := x-L <= v <= x+L.
Definition wins (score:R -> R -> R -> R) (x L:R) :=
  exists v a b, shift_ok x L v /\ 0 <= a <= 1 /\ 0 <= b <= 1 /\ 0 < score v a b.

Lemma tilt_probabilities (s z:R) (hs:0<=s<=1) (hz:0<z<1/2) :
   0 <= z*(1-s) <= 1 /\ 0 <= z*(1+s) <= 1 /\
   (z*(1-s)+z*(1+s))/2 = z.
Proof. repeat split; nra. Qed.

Theorem strict_cutoff
  (score:R -> R -> R -> R) (x j k C s:R)
  (hs:0<=s<=1) (hk:0<k<1) (hC:1<=C) (hx:j+2*k<x)
  (upper:forall v a b, j<=v -> 0<=a<=1 -> 0<=b<=1 ->
    score v a b <= ((a+b)/2)*((j+2*k-v)/2))
  (lower:forall v z, j<=v -> 0<z<1/2 ->
    z*((j+2*k-v)/2)-C*z^2 <= score v (z*(1-s)) (z*(1+s))) :
  forall L, 0<=L -> (wins score x L <-> x-(j+2*k)<L).
Proof.
  intros L HL. split.
  - intros [v [a [b [[hl hu] [ha [hb pos]]]]]].
    destruct (Rlt_dec (x-(j+2*k)) L); [assumption | ].
    specialize (upper v a b ltac:(lra) ha hb).
    assert (nonpositive:((a+b)/2)*((j+2*k-v)/2)<=0).
    { replace (((a+b)/2)*((j+2*k-v)/2)) with (- (((a+b)/2)*(-((j+2*k-v)/2)))) by ring.
      apply Ropp_le_cancel. rewrite Ropp_involutive, Ropp_0.
      apply Rmult_le_pos; lra. } lra.
  - intro room.
    set (eps := Rmin k (L-(x-(j+2*k)))).
    assert (bounds:0<eps /\ eps<=k /\ eps<=L-(x-(j+2*k))).
    { unfold eps, Rmin. destruct Rle_dec; repeat split; lra. }
    set (v:=j+2*k-eps).
    assert (hv:j<=v) by (unfold v; lra).
    set (z:=eps/(4*C)).
    assert (hz0:0<z) by (unfold z; apply Rdiv_lt_0_compat; lra).
    assert (eq:4*C*z=eps) by (unfold z; field; lra).
    assert (hz:0<z<1/2) by (split; nra).
    destruct (tilt_probabilities s z hs hz) as [ha [hb _]].
    exists v, (z*(1-s)), (z*(1+s)). split.
    + unfold shift_ok, v. split; lra.
    + split; [exact ha|]. split; [exact hb|].
      specialize (lower v z hv hz).
      apply Rlt_le_trans with (r2:=z*((j+2*k-v)/2)-C*z^2); [|exact lower].
      unfold v. assert (r:0<z*eps) by (apply Rmult_lt_0_compat; lra).
      assert (w:4*C*z*z=eps*z) by now rewrite eq.
      nra.
Qed.

Check strict_cutoff.
Print Assumptions strict_cutoff.
