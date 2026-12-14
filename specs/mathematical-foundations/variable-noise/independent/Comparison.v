From Coq Require Import Reals Psatz.
Open Scope R_scope.

(* Two radius coordinates with a common target. The inequalities imply
   strict order away from the unit ties. *)
Definition Pair (x y : R) : Prop :=
  0 <= x /\ x <= y /\ y < 1 /\ (0 < y -> x < y) /\
  (3*x <= 2 -> 1-2*x^2 = (1-y^2)^2) /\
  (2 <= 3*x -> (1-x)^3*(1+3*x) = (1-y^2)^2).
Definition gain (x y : R) : R := (1-x)/(1-y).
Definition span (x y : R) : R := 1/(1-y) - 1/(1-x).

Lemma rat_order (a b c d : R) : 0 < b -> 0 < d -> a*d < c*b ->
   a/b < c/d.
Proof.
  intros hb hd h.
  apply (Rmult_lt_reg_r (b*d)).
  - apply Rmult_lt_0_compat; lra.
  - replace (a/b*(b*d)) with (a*d) by (field; repeat split; lra).
    replace (c/d*(b*d)) with (c*b) by (field; repeat split; lra).
    exact h.
Qed.

Lemma slope (x y u v : R) : 0 <= x -> 0 <= u -> 0 <= y -> y < v ->
  1-2*x^2 = (1-y^2)^2 -> 1-2*u^2 = (1-v^2)^2 -> u*y <= x*v.
Proof.
  intros hx hu hy hv p q.
  assert (eq : 2*(x*v)^2 - 2*(u*y)^2 = (y*v)^2*(v^2-y^2)).
  { pose proof (f_equal (fun z => z * v^2) p) as p1.
    pose proof (f_equal (fun z => z * y^2) q) as q1.
    cbn beta in p1, q1. lra. }
  assert (h : 0 <= (y*v)^2*(v^2-y^2)).
  { apply Rmult_le_pos. apply pow2_ge_0. nra. }
  assert (hs : (u*y)^2 <= (x*v)^2) by lra.
  assert (ht : 0 <= x*v) by (apply Rmult_le_pos; lra).
  clear - hs ht. nra.
Qed.

Lemma early (x y u v : R) : Pair x y -> Pair u v -> y < v ->
   3*x <= 2 -> 3*u <= 2 -> gain x y < gain u v.
Proof.
  intros [hx [hxy [hy [h1 [p _]]]]] [hu [huv [hv [h2 [q _]]]]] h a b.
  assert (hy0 : 0 <= y) by lra.
  specialize (h2 (ltac:(lra))).
  pose proof (slope x y u v hx hu hy0 h (p a) (q b)) as hs.
  assert (hp : 0 < (v-u)*(v-y)) by (apply Rmult_lt_0_compat; lra).
  assert (hd : y-x < v-u).
  { apply (Rmult_lt_reg_r v); lra. }
  assert (hp2 : 0 < (v-u-(y-x))*(1-v)) by (apply Rmult_lt_0_compat; lra).
  unfold gain. apply rat_order; lra.
Qed.

Definition den (x : R) : R := (1-x)*(1+3*x).

Lemma den_pos (x y : R) : Pair x y -> 0 < den x.
Proof.
  intros [hx [hxy [hy _]]]. unfold den. apply Rmult_lt_0_compat; lra.
Qed.

Lemma den_dec (x u : R) : 2 <= 3*x -> x < u -> den u < den x.
Proof.
  intros h hu.
  assert (hp: 0 < (u-x)*(3*(x+u)-2)) by (apply Rmult_lt_0_compat; lra).
  unfold den. lra.
Qed.

Lemma tail_square (x y : R) : Pair x y -> 2 <= 3*x ->
  (gain x y)^2 = (1+y)^2 / den x.
Proof.
  intros p h. pose proof (den_pos x y p) as hd.
  destruct p as [_ [_ [hy [_ [_ eq]]]]]. specialize (eq h).
  unfold gain.
  apply (Rmult_eq_reg_r (den x * (1-y)^2)).
  - replace (((1-x)/(1-y))^2 * (den x * (1-y)^2)) with ((1-x)^2 * den x)
      by (field; repeat split; lra).
    replace ((1+y)^2 / den x * (den x * (1-y)^2)) with ((1+y)^2 * (1-y)^2)
      by (field; repeat split; lra).
    unfold den. lra.
  - apply Rgt_not_eq. apply Rmult_lt_0_compat. exact hd. nra.
Qed.

Lemma late (x y u v : R) : Pair x y -> Pair u v -> x < u -> y < v ->
   2 <= 3*x -> gain x y < gain u v.
Proof.
  intros p q hx hy h.
  pose proof (den_pos x y p) as dx.
  pose proof (den_pos u v q) as du.
  pose proof (den_dec x u h hx) as d.
  assert (hy0: 0 <= y) by (destruct p as [a [b _]]; lra).
  assert (plus: (1+y)^2 < (1+v)^2) by nra.
  assert (hp: 0 < (1+v)^2) by nra.
  assert (sq: (gain x y)^2 < (gain u v)^2).
  { rewrite (tail_square x y p h), (tail_square u v q (ltac:(lra))).
    apply rat_order; try lra.
    apply Rlt_trans with ((1+v)^2 * den u).
    - apply Rmult_lt_compat_r; assumption.
    - apply Rmult_lt_compat_l; assumption. }
  assert (pg: 0 < gain u v).
  { destruct q as [_ [a [b _]]]. unfold gain. apply Rdiv_lt_0_compat; lra. }
  clear - sq pg. nra.
Qed.

Lemma radius_switch (c : R) : 0 <= c -> 3*c^2 = 2 -> Pair (2/3) c.
Proof.
  intros hc eq. unfold Pair.
  assert (hl : 2/3 < c) by nra.
  assert (hh : c < 1) by nra.
  assert (hs : (1-c^2)^2=(1/3)^2).
  { replace (1-c^2) with (1/3) by lra. reflexivity. }
  repeat split; try intros; lra.
Qed.

Lemma before_switch (x y c : R) : Pair x y -> 3*x < 2 ->
    0 <= c -> 3*c^2 = 2 -> y < c.
Proof.
  intros [hx [hxy [hy [_ [p _]]]]] h hc eq.
  specialize (p (ltac:(lra))).
  assert (hl : (1/3)^2 < (1-y^2)^2) by nra.
  assert (hy0 : 0 <= 1-y^2) by nra.
  assert (hy1 : 1/3 < 1-y^2) by nra.
  nra.
Qed.

Lemma after_switch (x y c : R) : Pair x y -> 2 < 3*x ->
    0 <= c -> 3*c^2 = 2 -> c < y.
Proof.
  intros [hx [hxy [hy [_ [_ p]]]]] h hc eq.
  specialize (p (ltac:(lra))).
  assert (d: den x < den (2/3)) by (apply den_dec; lra).
  assert (hp: 0 < (1-x)^2) by nra.
  pose proof (Rmult_lt_compat_l _ _ _ hp d) as less.
  unfold den in less.
  assert (hl: (1-y^2)^2 < (1/3)^2) by nra.
  assert (hy1: 1-y^2 < 1/3) by nra.
  nra.
Qed.

Theorem gain_order (x y u v : R) : Pair x y -> Pair u v -> x < u -> y < v ->
    gain x y < gain u v.
Proof.
  intros p q hx hy.
  destruct (Rle_dec (3*u) 2) as [earlyU|lateU].
  { apply early; try assumption; lra. }
  destruct (Rle_dec 2 (3*x)) as [lateX|earlyX].
  { apply late; assumption. }
  set (c := sqrt (2/3)).
  assert (hc: 0 <= c) by apply sqrt_pos.
  assert (eq: 3*c^2 = 2).
  { unfold c. pose proof (sqrt_def (2/3) (ltac:(lra))). lra. }
  pose proof (radius_switch c hc eq) as j.
  apply Rlt_trans with (gain (2/3) c).
  - apply early; try assumption; try lra.
    apply (before_switch x y c); try assumption; lra.
  - apply late; try assumption; try lra.
    apply (after_switch u v c); try assumption; lra.
Qed.

Lemma span_id (x y : R) : Pair x y -> span x y = (gain x y - 1)/(1-x).
Proof.
  intros [_ [a [b _]]]. unfold span, gain. field; repeat split; lra.
Qed.

Theorem span_order (x y u v : R) : Pair x y -> Pair u v -> x < u -> y < v ->
    span x y < span u v.
Proof.
  intros p q hx hy.
  rewrite (span_id _ _ p), (span_id _ _ q).
  pose proof (gain_order _ _ _ _ p q hx hy) as g.
  destruct p as [_ [a [b _]]]. destruct q as [_ [d [e _]]].
  assert (h: 0 <= gain x y - 1).
  { unfold gain. replace ((1-x)/(1-y)-1) with ((y-x)/(1-y)) by (field; lra).
    unfold Rdiv. apply Rmult_le_pos. lra.
    apply Rlt_le. apply Rinv_0_lt_compat. lra. }
  assert (l : (gain x y-1)*(1-u) < (gain u v-1)*(1-u)).
  { apply Rmult_lt_compat_r; lra. }
  assert (r : (gain u v-1)*(1-u) < (gain u v-1)*(1-x)).
  { apply Rmult_lt_compat_l; lra. }
  apply rat_order; lra.
Qed.

(* An alternate argument at the branch change. The late branch has
   3*(1-y^2) >= r^3 where r^2 = 3*(1-x). The identity
   1 - 3*r^2 + 2*r^3 = (1-r)^2*(1+2*r) gives a slope bound of 3/2.
   This suffices since 2*sqrt(2/3) > 3/2. *)
Lemma late_bound (x y : R) : Pair x y -> 2 <= 3*x ->
  y^2 - 2/3 <= (3/2)*(x-2/3).
Proof.
  intros [hx [hxy [hy [_ [_ prod]]]]] h. specialize (prod h).
  set (r := sqrt (3*(1-x))).
  assert (hr : 0 <= r) by apply sqrt_pos.
  assert (he : r^2 = 3*(1-x)).
  { unfold r. pose proof (sqrt_def (3*(1-x)) (ltac:(lra))). lra. }
  assert (h1 : 0 <= 1-y^2) by nra.
  assert (h2 : 0 <= (1-x)^3 * (3*x - 2)).
  { apply Rmult_le_pos. apply pow_le. lra. lra. }
  assert (h3 : (r^3)^2 <= (3*(1-y^2))^2).
  { replace ((r^3)^2) with ((r^2)^3) by ring. rewrite he. lra. }
  assert (h4 : r^3 <= 3*(1-y^2)) by nra.
  assert (h5 : 0 <= (1-r)^2*(1+2*r)).
  { apply Rmult_le_pos. apply pow2_ge_0. lra. }
  lra.
Qed.

Lemma at_switch (x y c : R) : Pair x y -> 3*x = 2 -> 0 <= c -> 3*c^2 = 2 ->
    y = c /\ gain x y = 1+c /\ span x y = 3*c.
Proof.
  intros p h hc eq.
  rewrite (span_id x y p).
  destruct p as [hx [hxy [hy [_ [prod _]]]]]. specialize (prod (ltac:(lra))).
  assert (hx2 : x = 2/3) by lra. subst x.
  assert (h1 : 0 < 1-y^2) by nra.
  assert (h2 : 1-y^2 = 1/3) by nra.
  assert (hyc : y = c) by nra. subst y.
  assert (hg : gain (2/3) c = 1+c).
  { unfold gain. apply (Rmult_eq_reg_r (1-c)).
    - replace ((1-2/3)/(1-c)*(1-c)) with (1-2/3) by (field; lra). lra.
    - lra. }
  rewrite hg. repeat split; lra.
Qed.

Theorem sharp (x y c : R) : Pair x y -> 0 <= c -> 3*c^2 = 2 ->
   y-x <= c-2/3 /\ (y-x = c-2/3 <-> 3*x=2).
Proof.
  intros p hc eq.
  assert (hl: 3/4 < c) by nra.
  destruct (Rtotal_order (3*x) 2) as [le|[point|gt]].
  - pose proof (before_switch x y c p le hc eq) as lt.
    pose proof (radius_switch c hc eq) as j.
    destruct p as [hx [hxy [_ [_ [pf _]]]]].
    destruct j as [hu [_ [_ [_ [qf _]]]]].
    assert (hy: 0 <= y) by lra.
    pose proof (slope x y (2/3) c hx hu hy lt
      (pf (ltac:(lra))) (qf (ltac:(lra)))) as compare.
    assert (hp: 0 < (c-y)*(c-2/3)) by (apply Rmult_lt_0_compat; lra).
    assert (hs: y-x < c-2/3) by (apply (Rmult_lt_reg_r c); lra).
    split; [lra|split; lra].
  - pose proof (at_switch x y c p point hc eq) as [a _].
    split; [lra|split; lra].
  - pose proof (late_bound x y p (ltac:(lra))) as bound.
    assert (hp: 0 < (x-2/3)*(2*c-3/2)) by (apply Rmult_lt_0_compat; lra).
    assert (hsq: y^2 < (c + (x-2/3))^2) by nra.
    assert (hs: y-x < c-2/3) by nra.
    split; [lra|split; lra].
Qed.


Definition domain (e:R) := 0 <= e <= 1.
