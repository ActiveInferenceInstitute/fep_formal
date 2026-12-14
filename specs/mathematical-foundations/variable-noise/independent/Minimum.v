(* Independent minimization on the four-cell ratio box.
   l = 1-r is positive. u is its reciprocal. The two constraints
   are l <= a and a <= u, and similarly for the other cells. *)
Definition fits (l u a b c d:R) :=
  a+b+c+d=4 /\ l<=a<=u /\ l<=b<=u /\ l<=c<=u /\ l<=d<=u.
Definition margins (a b c d:R) :=
  a+b=2 /\ c+d=2 /\ a+c=2 /\ b+d=2.

(* If each remainder lies below m, its unordered pair sum can be
   bounded linearly by its excess above m. *)
Lemma add_one (s w m p:R) : 0 <= s -> 0 <= w <= m -> 0 <= p ->
  m*(s-m) <= p -> m*(s+w-m) <= p+s*w.
Proof.
  intros hs hw hp hl.
  destruct (Rle_dec m s).
  - pose proof (Rmult_le_compat_r w m s (ltac:(lra)) (ltac:(lra))). lra.
  - pose proof (Rmult_le_pos (m-s) (m-w) (ltac:(lra)) (ltac:(lra))). lra.
Qed.

Lemma pair_lower (x y z w m:R) :
  0<=x<=m -> 0<=y<=m -> 0<=z<=m -> 0<=w<=m ->
  m*(x+y+z+w-m) <= x*y+(x+y)*z+(x+y+z)*w.
Proof.
  intros hx hy hz hw.
  assert (xy:0<=x*y) by (apply Rmult_le_pos; lra).
  assert (xyz:0<=(x+y)*z) by (apply Rmult_le_pos; lra).
  apply add_one; try lra.
  apply add_one; try lra.
  pose proof (Rmult_le_pos (m-x) (m-y) (ltac:(lra)) (ltac:(lra))). lra.
Qed.

Lemma sum_nonneg (a b:R) : 0 <= a -> 0 <= b -> 0 <= a+b.
Proof. intros. lra. Qed.

Lemma drop_high_terms (l x y z w:R) :
  0<=l -> 0<=x -> 0<=y -> 0<=z -> 0<=w ->
  l^3*(l+x+y+z+w)+l^2*(x*y+(x+y)*z+(x+y+z)*w)
   <= (l+x)*(l+y)*(l+z)*(l+w).
Proof.
  intros hl hx hy hz hw.
  assert (h : 0 <= l*(x*y*z+x*y*w+x*z*w+y*z*w)+x*y*z*w).
  { repeat first [apply sum_nonneg|apply Rmult_le_pos|assumption]. }
  lra.
Qed.

Lemma two_lower (l u a b c d:R) : 0<l -> l*u=1 -> fits l u a b c d ->
  1-2*(1-l)^2 <= a*b*c*d /\ l^3*(4-3*l) <= a*b*c*d.
Proof.
  intros hl hu [ht [ha [hb [hc hd]]]].
  pose proof (drop_high_terms l (a-l) (b-l) (c-l) (d-l)
    (ltac:(lra)) (ltac:(lra)) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))) as bound.
  replace (l+(a-l)) with a in bound by lra.
  replace (l+(b-l)) with b in bound by lra.
  replace (l+(c-l)) with c in bound by lra.
  replace (l+(d-l)) with d in bound by lra.
  replace (a+(b-l)+(c-l)+(d-l)) with (4-3*l) in bound by lra.
  set (p := (a-l)*(b-l)+(a-l+(b-l))*(c-l)+(a-l+(b-l)+(c-l))*(d-l)) in *.
  split.
  - pose proof (pair_lower (a-l) (b-l) (c-l) (d-l) (u-l)
      (ltac:(split;lra)) (ltac:(split;lra)) (ltac:(split;lra)) (ltac:(split;lra))) as q.
    replace (a-l+(b-l)+(c-l)+(d-l)) with (4-4*l) in q by lra.
    assert (k : l^2*((u-l)*(4-4*l-(u-l))) <= l^2*p).
    { apply Rmult_le_compat_l. nra. exact q. }
    assert (j : l^3*(4-3*l)+l^2*((u-l)*(4-4*l-(u-l))) = 1-2*(1-l)^2).
    { replace (l^2*((u-l)*(4-4*l-(u-l)))) with
        ((l*u-l^2)*(4*l-3*l^2-l*u)) by ring. rewrite hu. ring. }
    lra.
  - assert (q : 0 <= l^2*p).
    { apply Rmult_le_pos. nra. unfold p.
      repeat first [lra|apply sum_nonneg|apply Rmult_le_pos]. }
    lra.
Qed.

Definition achieves (allowed:R -> R -> R -> R -> Prop) (p:R) :=
  (forall a b c d:R, allowed a b c d -> p <= a*b*c*d) /\
  exists a b c d:R, allowed a b c d /\ a*b*c*d = p.

Lemma box_geometry (l u:R) : 0<l -> l<=1 -> l*u=1 ->
    1<=u /\ 2<=l+u /\ (1<=3*l -> u+3*l<=4) /\ (3*l<=1 -> 4<=u+3*l).
Proof.
  intros hl l1 lu.
  assert (s : 2 <= l+u).
  { apply (Rmult_le_reg_l l). exact hl. nra. }
  split. lra. split. exact s. split.
  - intro h. apply (Rmult_le_reg_l l). exact hl.
    pose proof (Rmult_le_pos (3*l-1) (1-l) (ltac:(lra)) (ltac:(lra))). lra.
  - intro h. apply (Rmult_le_reg_l l). exact hl.
    pose proof (Rmult_le_pos (1-3*l) (1-l) (ltac:(lra)) (ltac:(lra))). lra.
Qed.

Theorem free_minimum (l u:R) : 0<l -> l<=1 -> l*u=1 ->
  (1<=3*l -> achieves (fits l u) (1-2*(1-l)^2)) /\
  (3*l<=1 -> achieves (fits l u) (l^3*(4-3*l))).
Proof.
  intros hl l1 lu.
  destruct (box_geometry l u hl l1 lu) as [hu [h2 [lo hi]]].
  split.
  - intro h. specialize (lo h). split.
    + intros a b c d f. exact (proj1 (two_lower _ _ _ _ _ _ hl lu f)).
    + exists u,(4-u-2*l),l,l. split.
      * unfold fits. repeat split; lra.
      * replace (u*(4-u-2*l)*l*l) with ((l*u)*(4*l-l*u-2*l^2)) by ring.
        rewrite lu. ring.
  - intro h. specialize (hi h). split.
    + intros a b c d f. exact (proj2 (two_lower _ _ _ _ _ _ hl lu f)).
    + exists (4-3*l),l,l,l. split.
      * unfold fits. repeat split; lra.
      * ring.
Qed.

Definition fixed_fits (l u a b c d:R) := fits l u a b c d /\ margins a b c d.
Lemma row_bound (l a b:R) : l<=a -> l<=b -> a+b=2 -> l*(2-l) <= a*b.
Proof.
  intros ha hb h.
  pose proof (Rmult_le_pos (a-l) (b-l) (ltac:(lra)) (ltac:(lra))).
  replace b with (2-a) in * by lra. lra.
Qed.

Theorem fixed_minimum (l u:R) : 0<l -> l<=1 -> l*u=1 ->
  achieves (fixed_fits l u) ((1-(1-l)^2)^2).
Proof.
  intros hl l1 lu. destruct (box_geometry l u hl l1 lu) as [hu [h2 _]]. split.
  - intros a b c d [[ht [ha [hb [hc hd]]]] [row1 [row2 _]]].
    pose proof (row_bound l a b (ltac:(lra)) (ltac:(lra)) row1) as ab.
    pose proof (row_bound l c d (ltac:(lra)) (ltac:(lra)) row2) as cd.
    replace ((1-(1-l)^2)^2) with ((l*(2-l))*(l*(2-l))) by ring.
    replace (a*b*c*d) with ((a*b)*(c*d)) by ring.
    assert (g:0<=l*(2-l)) by (apply Rmult_le_pos;lra).
    apply Rmult_le_compat; lra.
  - exists l,(2-l),(2-l),l. split.
    + unfold fixed_fits, fits, margins. repeat split; lra.
    + ring.
Qed.
