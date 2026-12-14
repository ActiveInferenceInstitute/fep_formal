Definition match_target (x y w : R) : Prop :=
  0 <= x /\ x < 1 /\ 0 <= y /\ y < 1 /\ w=(1-y^2)^2 /\
  (3*x<=2 -> w=1-2*x^2) /\
  (2<=3*x -> w=(1-x)^3*(1+3*x)).

Lemma fixed_product_order (a b:R) : 0 <= a -> a < b -> b < 1 ->
   (1-b^2)^2 < (1-a^2)^2.
Proof.
  intros ha hab hb.
  assert (s: 0 < 1-b^2) by nra.
  assert (p: 1-b^2 < 1-a^2) by nra. clear - s p. nra.
Qed.

Lemma free_strict (x w:R) : 0 < x -> x < 1 ->
    (3*x<=2 -> w=1-2*x^2) ->
    (2<=3*x -> w=(1-x)^3*(1+3*x)) -> w < (1-x^2)^2.
Proof.
  intros hx h p q. destruct (Rle_dec (3*x) 2) as [a|b].
  - specialize (p a).
    assert (hp: 0 < (x^2)^2) by (apply pow_lt; apply pow_lt; lra). lra.
  - specialize (q (ltac:(lra))).
    assert (hp: 0 < x^2*(1-x)^2) by (apply Rmult_lt_0_compat; apply pow_lt; lra).
    lra.
Qed.

Theorem target_pair (x y w:R) : match_target x y w -> Pair x y.
Proof.
  intros [hx [hx1 [hy [hy1 [eq [p q]]]]]].
  assert (sep: 0 < x -> x < y).
  { intro h. pose proof (free_strict x w h hx1 p q) as hs.
    destruct (Rtotal_order y x) as [a|[a|a]].
    - pose proof (fixed_product_order y x hy a hx1). lra.
    - subst y. lra.
    - assumption. }
  unfold Pair. split. assumption. split.
  - destruct (Rle_dec x 0); [lra|apply Rlt_le; apply sep; lra].
  - split. assumption. split.
    + intro h. destruct (Rle_dec x 0); [lra|apply sep; lra].
    + split; intros; first [rewrite <-eq; symmetry; apply p; lra|rewrite <-eq; symmetry; apply q; lra].
Qed.

Theorem free_product_order (x y p u v q:R) :
   match_target x y p -> match_target u v q -> x < u -> q < p.
Proof.
  intros pm qm hx.
  pose proof (target_pair x y p pm) as p0.
  pose proof (target_pair u v q qm) as q0.
  destruct pm as [a [b [c [d [e [f g]]]]]].
  destruct qm as [h [i [j [k [l [r s]]]]]].
  destruct (Rle_dec (3*u) 2) as [hu|hu].
  - specialize (r hu). specialize (f (ltac:(lra))). nra.
  - destruct (Rle_dec 2 (3*x)) as [hl|hl].
    + specialize (g hl). specialize (s (ltac:(lra))).
      pose proof (den_dec x u hl hx) as ds.
      pose proof (den_pos _ _ p0) as dx.
      assert (sq : 0 < (1-u)^2) by nra.
      assert (sm : (1-u)^2 < (1-x)^2) by nra.
      pose proof (Rmult_lt_compat_l _ _ _ sq ds) as m1.
      pose proof (Rmult_lt_compat_r _ _ _ dx sm) as m2.
      unfold den in m1,m2. lra.
    + set (z := sqrt (2/3)).
      assert (hz: 0 <= z) by apply sqrt_pos.
      assert (ez: 3*z^2 = 2).
      { unfold z. pose proof (sqrt_def (2/3) (ltac:(lra))). lra. }
      pose proof (before_switch _ _ _ p0 (ltac:(lra)) hz ez) as f1.
      pose proof (after_switch _ _ _ q0 (ltac:(lra)) hz ez) as f2.
      pose proof (fixed_product_order y v c (ltac:(lra)) k). lra.
Qed.

Lemma target_eq (x y u v w:R) :
  match_target x y w -> match_target u v w -> x=u /\ y=v.
Proof.
  intros p q.
  split.
  - destruct (Rtotal_order x u) as [a|[a|a]].
    + pose proof (free_product_order _ _ _ _ _ _ p q a). lra.
    + exact a.
    + pose proof (free_product_order _ _ _ _ _ _ q p a). lra.
  - destruct p as [_ [_ [hy [hy1 [e _]]]]].
    destruct q as [_ [_ [hv [hv1 [f _]]]]].
    destruct (Rtotal_order y v) as [a|[a|a]].
    + pose proof (fixed_product_order y v hy a hv1). lra.
    + exact a.
    + pose proof (fixed_product_order v y hv a hy1). lra.
Qed.

Lemma target_strict (x y p u v q:R) :
  match_target x y p -> match_target u v q -> q < p -> x<u /\ y<v.
Proof.
  intros h k lt.
  split.
  - destruct (Rtotal_order x u) as [a|[a|a]].
    + exact a.
    + subst u. destruct h as [_ [_ [_ [_ [_ [l r]]]]]].
      destruct k as [_ [_ [_ [_ [_ [l1 r1]]]]]].
      destruct (Rle_dec (3*x) 2) as [lo|hi].
      * specialize (l lo). specialize (l1 lo). lra.
      * specialize (r (ltac:(lra))). specialize (r1 (ltac:(lra))). lra.
    + pose proof (free_product_order _ _ _ _ _ _ k h a). lra.
  - destruct h as [_ [_ [hy [hy1 [e _]]]]].
    destruct k as [_ [_ [hv [hv1 [f _]]]]].
    destruct (Rtotal_order y v) as [a|[a|a]].
    + exact a.
    + subst v. lra.
    + pose proof (fixed_product_order v y hv a hy1). lra.
Qed.

Definition signal (e:R) := ln 2 + e*ln e + (1-e)*ln (1-e).
Definition product (e:R) := exp (-4*signal e).

Lemma tangent (a b:R) : 0 <= a -> 0 < b -> a<>b ->
   a*(ln b - ln a) < b-a.
Proof.
  intros ha hb h.
  destruct (Rle_dec a 0) as [lo|pos].
  - assert (a=0) by lra. subst a. lra.
  - assert (pa: 0<a) by lra.
    assert (neq: ln b - ln a <> 0).
    { intro eq. assert (eq2:ln b = ln a) by lra.
      pose proof (f_equal exp eq2) as eq3.
      rewrite (exp_ln b hb),(exp_ln a pa) in eq3. lra. }
    pose proof (Rmult_lt_compat_l _ _ _ pa (exp_ineq1 _ neq)) as bound.
    assert (val: a*exp(ln b - ln a) = b).
    { rewrite <- (exp_ln a pa) at 1. rewrite <-exp_plus.
      replace (ln a + (ln b - ln a)) with (ln b) by ring.
      apply exp_ln. assumption. }
    lra.
Qed.

Theorem signal_strict (a b:R) : 0 <= a -> a < b -> b <= 1/2 ->
    signal b < signal a.
Proof.
  intros ha h hb.
  pose proof (tangent a b ha (ltac:(lra)) (ltac:(lra))) as f.
  pose proof (tangent (1-a) (1-b) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))) as g.
  assert (hlog: ln b <= ln (1-b)).
  { destruct (Rtotal_order b (1-b)) as [l|[l|l]].
    - apply Rlt_le. apply ln_increasing; lra.
    - rewrite <- l. lra.
    - lra. }
  assert (k: 0 <= (b-a)*(ln (1-b)-ln b)) by (apply Rmult_le_pos; lra).
  unfold signal. lra.
Qed.

Lemma product_strict (a b:R) : 0 <= a -> a < b -> b <= 1/2 -> product a < product b.
Proof.
  intros ha h hb. unfold product. apply exp_increasing.
  pose proof (signal_strict _ _ ha h hb). lra.
Qed.

Lemma product_reflect (e:R) : product (1-e) = product e.
Proof.
  unfold product,signal. replace (1-(1-e)) with e by ring.
  f_equal. ring.
Qed.

Lemma product_half : product (1/2) = 1.
Proof.
  pose proof (ln_mult 2 (1/2) (ltac:(lra)) (ltac:(lra))) as h.
  replace (2*(1/2)) with 1 in h by lra. rewrite ln_1 in h.
  assert (eq: signal (1/2) = 0).
  { unfold signal. replace (1-1/2) with (1/2) by lra. lra. }
  unfold product. rewrite eq. replace (-4*0) with 0 by ring. apply exp_0.
Qed.

Lemma product_zero : product 0 = 1/16.
Proof.
  assert (h: signal 0 = ln 2).
  { unfold signal. replace (1-0) with 1 by ring. rewrite ln_1. ring. }
  assert (h2: exp (4*ln 2)=16).
  { replace (4*ln 2) with (ln 2 + ln 2 + ln 2 + ln 2) by ring.
    repeat rewrite exp_plus. rewrite (exp_ln 2 (ltac:(lra))). ring. }
  pose proof (exp_plus (-4*ln 2) (4*ln 2)) as eq.
  replace (-4*ln 2 + 4*ln 2) with 0 in eq by ring.
  rewrite exp_0,h2 in eq. unfold product. rewrite h. lra.
Qed.

Definition supported (x y:R -> R) := forall e, domain e ->
    match_target (x e) (y e) (product e).

(* Interior crossings from elementary log inequalities, with no continuity
   assumption on either optimizer. *)
Lemma log_continuous (s:R) : 0 < s -> continuity_pt ln s.
Proof.
  intros hs. apply derivable_continuous_pt.
  exists (/ s). exact (derivable_pt_lim_ln s hs).
Qed.

Lemma signal_continuous (e:R) : 0 < e -> e < 1 -> continuity_pt signal e.
Proof.
  intros h1 h2.
  assert (hi: continuity_pt id e) by (apply derivable_continuous_pt; apply derivable_id).
  assert (hc: continuity_pt (fun x => 1-x) e).
  { apply (continuity_pt_minus (fun _ => 1) id).
    - apply continuity_pt_const. unfold constant. intros. reflexivity.
    - exact hi. }
  apply (continuity_pt_plus (fun x => ln 2 + x*ln x) (fun x => (1-x)*ln(1-x))).
  - apply (continuity_pt_plus (fun _ => ln 2) (fun x => x*ln x)).
    + apply continuity_pt_const. unfold constant. intros. reflexivity.
    + apply (continuity_pt_mult id ln). exact hi. apply log_continuous. lra.
  - apply (continuity_pt_mult (fun x => 1-x) (fun x => ln (1-x))). exact hc.
    apply (continuity_pt_comp (fun x => 1-x) ln). exact hc.
    apply log_continuous. cbn beta. lra.
Qed.

Lemma lower_signal : ln 9 / 4 < signal (1/64).
Proof.
  assert (l: 2*ln 9 < 7*ln 2).
  { pose proof (ln_increasing (9^2) (2^7) (ltac:(lra)) (ltac:(lra))) as h.
    rewrite (ln_pow 9 (ltac:(lra))), (ln_pow 2 (ltac:(lra))) in h.
    simpl in h. lra. }
  assert (e: ln (1/64) = -6*ln 2).
  { pose proof (ln_mult (2^6) (1/64) (ltac:(lra)) (ltac:(lra))) as h.
    replace (2^6*(1/64)) with 1 in h by lra.
    rewrite ln_1,(ln_pow 2 (ltac:(lra))) in h.
    simpl in h. lra. }
  pose proof (tangent (1-1/64) 1 (ltac:(lra)) (ltac:(lra)) (ltac:(lra))) as t.
  rewrite ln_1 in t.
  pose proof ln_lt_2 as k. unfold signal. lra.
Qed.

Lemma fair_signal : signal (1/2) = 0.
Proof.
  pose proof (ln_mult 2 (1/2) (ltac:(lra)) (ltac:(lra))) as h.
  replace (2*(1/2)) with 1 in h by lra. rewrite ln_1 in h.
  unfold signal. replace (1-1/2) with (1/2) by lra. lra.
Qed.

Theorem interior_crossing : exists t:R,
    1/64 < t < 1/2 /\ product t = 1/9.
Proof.
  set (g := fun e => ln 9/4 - signal e).
  assert (hc: forall e, 1/64 <= e <= 1/2 -> continuity_pt g e).
  { intros e he. unfold g. apply (continuity_pt_minus (fun _ => ln 9/4) signal).
    - apply continuity_pt_const. unfold constant. intros. reflexivity.
    - apply signal_continuous; lra. }
  assert (a: g (1/64) < 0) by (unfold g; pose proof lower_signal; lra).
  assert (b: 0 < g (1/2)).
  { unfold g. rewrite fair_signal.
    pose proof (ln_increasing 1 9 (ltac:(lra)) (ltac:(lra))) as h.
    rewrite ln_1 in h. lra. }
  destruct (Ranalysis5.IVT_interv g (1/64) (1/2) hc (ltac:(lra)) a b)
    as [t [[ha hb] eq]].
  exists t. split.
  - split.
    + destruct (Rtotal_order (1/64) t) as [h|[h|h]]; try lra. subst t. lra.
    + destruct (Rtotal_order t (1/2)) as [h|[h|h]]; try lra. subst t. lra.
  - unfold product. unfold g in eq. replace (-4*signal t) with (-ln 9) by lra.
    rewrite exp_Ropp, (exp_ln 9 (ltac:(lra))). field.
Qed.
