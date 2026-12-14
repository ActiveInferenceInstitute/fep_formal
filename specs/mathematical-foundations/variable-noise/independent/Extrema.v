(* All statements here refer to the radii constructed in Radii.v. *)
Lemma ranks_decrease (a b:R) : domain a -> domain b -> product a < product b ->
    gain (free_radius b) (fixed_radius b) < gain (free_radius a) (fixed_radius a) /\
    span (free_radius b) (fixed_radius b) < span (free_radius a) (fixed_radius a).
Proof.
  intros ha hb h.
  pose proof (radii_match a ha) as am. pose proof (radii_match b hb) as bm.
  destruct (target_strict _ _ _ _ _ _ bm am h) as [p q].
  pose proof (target_pair _ _ _ am) as ap.
  pose proof (target_pair _ _ _ bm) as bp.
  split; [apply gain_order|apply span_order]; assumption.
Qed.

Theorem deterministic_order (e:R) : domain e ->
 ((e=0 \/ e=1) /\
    gain (free_radius e) (fixed_radius e)=gain (free_radius 0) (fixed_radius 0) /\
    span (free_radius e) (fixed_radius e)=span (free_radius 0) (fixed_radius 0)) \/
 (0<e<1 /\
    gain (free_radius e) (fixed_radius e)<gain (free_radius 0) (fixed_radius 0) /\
    span (free_radius e) (fixed_radius e)<span (free_radius 0) (fixed_radius 0)).
Proof.
  intros he.
  assert (h0:domain 0) by (unfold domain; lra).
  destruct (Rle_dec e 0).
  { assert (e=0) by (unfold domain in he; lra). subst e. left. auto. }
  destruct (Rle_dec 1 e).
  { left. assert (e=1) by (unfold domain in he; lra). subst e.
    pose proof (radii_match 1 he) as m.
    assert (q: product 1 = product 0) by (pose proof (product_reflect 0) as q0; replace (1-0) with 1 in q0 by lra; exact q0).
    rewrite q in m. destruct (target_eq _ _ _ _ _ m (radii_match 0 h0)) as [s t].
    rewrite s,t. auto. }
  right. split. split; lra.
  apply ranks_decrease; try assumption.
  destruct (Rle_dec e (1/2)).
  - apply product_strict; lra.
  - rewrite <-(product_reflect e). apply product_strict; lra.
Qed.

Theorem fair_order (e:R) : domain e ->
 (e=1/2 /\
    gain (free_radius e) (fixed_radius e)=1 /\
    span (free_radius e) (fixed_radius e)=0) \/
 (e<>1/2 /\ 1<gain (free_radius e) (fixed_radius e) /\ 0<span (free_radius e) (fixed_radius e)).
Proof.
  intros he.
  assert (hh:domain (1/2)) by (unfold domain; lra).
  pose proof (radii_match _ hh) as m. rewrite product_half in m.
  assert (q:match_target 0 0 1) by (unfold match_target; repeat split; intros; lra).
  destruct (target_eq _ _ _ _ _ m q) as [hx hy].
  assert (g:gain (free_radius (1/2)) (fixed_radius (1/2))=1) by (rewrite hx,hy; unfold gain; field).
  assert (s:span (free_radius (1/2)) (fixed_radius (1/2))=0) by (rewrite hx,hy; unfold span; lra).
  destruct (Rtotal_order e (1/2)) as [lo|[eq|hi]].
  - right. split. lra. rewrite <-g,<-s. apply ranks_decrease; try assumption.
    apply product_strict; unfold domain in he; lra.
  - left. subst e. auto.
  - right. split. lra. rewrite <-g,<-s. apply ranks_decrease; try assumption.
    rewrite <-(product_reflect e). apply product_strict; unfold domain in he; lra.
Qed.

Lemma switch_test (e:R) : domain e -> (3*free_radius e=2 <-> product e = 1/9).
Proof.
  intro he. pose proof (radii_match _ he) as m.
  split.
  - intro h. destruct m as [_ [_ [_ [_ [_ [f _]]]]]].
    specialize (f (ltac:(lra))). replace (free_radius e) with (2/3) in f by lra. lra.
  - intro h. rewrite h in m. set (c:=sqrt(2/3)).
    assert (hc:0<=c) by apply sqrt_pos.
    assert (eq:3*c^2=2) by (unfold c; pose proof (sqrt_def (2/3) (ltac:(lra))); lra).
    assert (q:match_target (2/3) c (1/9)).
    { assert (n:c<1) by nra.
      assert (r:(1-c^2)^2=1/9) by (replace (1-c^2) with (1/3) by lra; lra).
      unfold match_target. repeat split; intros; lra. }
    pose proof (target_eq _ _ _ _ _ m q) as [a _]. lra.
Qed.

Lemma crossing_unique (a b:R) : 0 <= a <= 1/2 -> 0 <= b <= 1/2 ->
   product a=1/9 -> product b=1/9 -> a=b.
Proof.
  intros ha hb pa pb.
  destruct (Rtotal_order a b) as [p|[p|p]].
  - pose proof (product_strict a b (ltac:(lra)) p (ltac:(lra))). lra.
  - exact p.
  - pose proof (product_strict b a (ltac:(lra)) p (ltac:(lra))). lra.
Qed.

Theorem inverse_order : exists t:R, 1/64 < t < 1/2 /\
  forall e, domain e -> fixed_radius e-free_radius e <= sqrt(2/3)-2/3 /\
   (fixed_radius e-free_radius e = sqrt(2/3)-2/3 <-> e=t \/ e=1-t).
Proof.
  destruct interior_crossing as [t [ht eq]].
  exists t. split. assumption. intros e he.
  pose proof (target_pair _ _ _ (radii_match _ he)) as p.
  pose proof (sqrt_def (2/3) (ltac:(lra))) as sq.
  pose proof (sharp _ _ (sqrt (2/3)) p (sqrt_pos _) (ltac:(lra))) as [bound iff].
  split. exact bound. rewrite iff,(switch_test _ he).
  split.
  - intro u. unfold domain in he. destruct (Rle_dec e (1/2)).
    + left. exact (crossing_unique e t (ltac:(split; lra)) (ltac:(split; lra)) u eq).
    + right. assert (1-e=t).
      { apply (crossing_unique (1-e) t (ltac:(split; lra)) (ltac:(split; lra))).
        - rewrite product_reflect. exact u.
        - exact eq. }
      lra.
  - intros [a|a].
    + subst e. exact eq.
    + subst e. rewrite product_reflect. exact eq.
Qed.

Check deterministic_order.
Check fair_order.
Check inverse_order.
