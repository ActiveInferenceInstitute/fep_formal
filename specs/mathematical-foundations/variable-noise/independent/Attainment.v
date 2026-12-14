(* The full range in the normalized one-step parity experiment.
   Let r=1-1/B. The complete range includes both endpoints, also for r=0. *)
Definition interpolate (t a:R) := (1-t)*a+t.
Definition deviation (a b c d z t:R) :=
  interpolate t a*interpolate t b*interpolate t c*interpolate t d-z.

Lemma interpolate_continuous (a x:R) :
  continuity_pt (fun t => interpolate t a) x.
Proof.
  assert (hi:continuity_pt id x) by (apply derivable_continuous_pt; apply derivable_id).
  assert (hc:forall r:R, continuity_pt (fun _ => r) x).
  { intro r. apply continuity_pt_const. unfold constant. intros. reflexivity. }
  unfold interpolate.
  apply (continuity_pt_plus (fun t => (1-t)*a) id). 2: assumption.
  apply (continuity_pt_mult (fun t => 1-t) (fun _ => a)). 2: auto.
  apply (continuity_pt_minus (fun _ => 1) id); auto.
Qed.

Lemma deviation_continuous (a b c d z:R) : continuity (deviation a b c d z).
Proof.
  intro x. unfold deviation.
  apply (continuity_pt_minus
    (fun t => interpolate t a*interpolate t b*interpolate t c*interpolate t d)
    (fun _ => z)).
  2: { apply continuity_pt_const. unfold constant. intros. reflexivity. }
  apply (continuity_pt_mult
    (fun t => interpolate t a*interpolate t b*interpolate t c)
    (fun t => interpolate t d)). 2: apply interpolate_continuous.
  apply (continuity_pt_mult
    (fun t => interpolate t a*interpolate t b)
    (fun t => interpolate t c)). 2: apply interpolate_continuous.
  apply (continuity_pt_mult (fun t => interpolate t a) (fun t => interpolate t b));
    apply interpolate_continuous.
Qed.

Lemma interpolate_within (l u t a:R) : l<=1<=u -> 0<=t<=1 -> l<=a<=u ->
  l<=interpolate t a<=u.
Proof.
  intros h ht ha. unfold interpolate.
  pose proof (Rmult_le_pos (1-t) (a-l) (ltac:(lra)) (ltac:(lra))).
  pose proof (Rmult_le_pos (1-t) (u-a) (ltac:(lra)) (ltac:(lra))).
  pose proof (Rmult_le_pos t (1-l) (ltac:(lra)) (ltac:(lra))).
  pose proof (Rmult_le_pos t (u-1) (ltac:(lra)) (ltac:(lra))).
  split; lra.
Qed.

Lemma box_segment (m:bool) (r t a b c d:R) : radius r -> 0<=t<=1 ->
  box m r a b c d ->
  box m r (interpolate t a) (interpolate t b) (interpolate t c) (interpolate t d).
Proof.
  intros hr ht [[sum [ha [hb [hc hd]]]] fixed].
  assert (h:1-r<=1<=bound r) by lra.
  split.
  - split.
    + unfold interpolate.
      replace ((1-t)*a+t+((1-t)*b+t)+((1-t)*c+t)+((1-t)*d+t))
        with ((1-t)*(a+b+c+d)+4*t) by ring.
      rewrite sum. ring.
    + split. apply interpolate_within; assumption. split. apply interpolate_within; assumption.
      split; apply interpolate_within; assumption.
  - assert (pair:forall x y:R, x+y=2 -> interpolate t x + interpolate t y=2).
    { intros x y s. unfold interpolate.
      replace ((1-t)*x+t+((1-t)*y+t)) with ((1-t)*(x+y)+2*t) by ring.
      rewrite s. ring. }
    intro f. destruct (fixed f) as [p [q [u v]]]. repeat split; apply pair; assumption.
Qed.

(* AM-GM applied to both pairs, then to their two sums. *)
Lemma box_product_cap (m:bool) (r a b c d:R) : radius r -> box m r a b c d ->
  0<a*b*c*d<=1.
Proof.
  intros hr h. pose proof (preference_law _ _ _ _ _ _ hr h) as probs.
  assert (h1:0<a*b) by (apply Rmult_lt_0_compat; lra).
  assert (h2:0<c*d) by (apply Rmult_lt_0_compat; lra).
  replace (a*b*c*d) with ((a*b)*(c*d)) by ring.
  split. apply Rmult_lt_0_compat; assumption.
  assert (q:a*b<=(a+b)^2/4) by (pose proof (Rle_0_sqr (a-b)); unfold Rsqr in *; lra).
  assert (w:c*d<=(c+d)^2/4) by (pose proof (Rle_0_sqr (c-d)); unfold Rsqr in *; lra).
  assert (u:0<=(a+b)*(c+d)<=4).
  { split. apply Rmult_le_pos; lra.
    assert (j:a+b+(c+d)=4) by lra.
    replace (c+d) with (4-(a+b)) by lra. pose proof (Rle_0_sqr (a+b-2)); unfold Rsqr in *; lra. }
  apply Rle_trans with ((a+b)^2/4 * ((c+d)^2/4)).
  - apply Rmult_le_compat; lra.
  - replace ((a+b)^2/4*((c+d)^2/4)) with (((a+b)*(c+d))^2/16) by field.
    pose proof (Rmult_le_pos (4-(a+b)*(c+d)) (4+(a+b)*(c+d)) (ltac:(lra)) (ltac:(lra))); lra.
Qed.

(* The weak-sign IVT includes ties at the endpoints of the segment. *)
Theorem product_range (m:bool) (r z:R) : radius r ->
  ((exists a b c d, box m r a b c d /\ a*b*c*d=z) <->
   floor_product m r <= z <= 1).
Proof.
  intro hr. destruct (box_minimum m r hr) as [low [a [b [c [d [h f]]]]]].
  split.
  - intros [i [j [k [l [hh hh1]]]]]. rewrite <-hh1.
    split. apply low. assumption. apply (proj2 (box_product_cap m r i j k l hr hh)).
  - intros [u v].
    assert (sign:deviation a b c d z 0 * deviation a b c d z 1 <= 0).
    { replace (deviation a b c d z 0) with (a*b*c*d-z) by (unfold deviation,interpolate; ring).
      replace (deviation a b c d z 1) with (1-z) by (unfold deviation,interpolate; ring).
      rewrite f.
      pose proof (Rmult_le_pos (z-floor_product m r) (1-z) (ltac:(lra)) (ltac:(lra))). lra. }
    destruct (IVT_cor _ 0 1 (deviation_continuous a b c d z) (ltac:(lra)) sign)
      as [t [ht ht1]].
    exists (interpolate t a),(interpolate t b),(interpolate t c),(interpolate t d).
    split. apply box_segment; assumption. unfold deviation in ht1. lra.
Qed.

Check product_range.
Lemma log_order (x y:R) : 0<x -> x<=y -> ln x<=ln y.
Proof.
  intros hp h. destruct h as [lt|eq].
  - apply Rlt_le. apply ln_increasing; assumption.
  - rewrite eq. lra.
Qed.

(* Exponentiate a proposed gap to select the required product. *)
Theorem gap_range (m:bool) (e r g:R) : domain e -> radius r ->
  ((exists a b c d, box m r a b c d /\ gap e a b c d=g) <->
   signal e + ln (floor_product m r)/4 <= g <= signal e).
Proof.
  intros he hr.
  assert (pf:0<floor_product m r).
  { destruct (box_minimum m r hr) as [_ [a [b [c [d [h f]]]]]].
    rewrite <-f. apply (proj1 (box_product_cap _ _ _ _ _ _ hr h)). }
  split.
  - intros [a [b [c [d [h hg]]]]]. rewrite <-hg.
    pose proof (preference_law _ _ _ _ _ _ hr h).
    rewrite gap_exact by (assumption || lra).
    pose proof (box_product_cap _ _ _ _ _ _ hr h) as [p v].
    pose proof (proj1 (box_minimum _ _ hr) a b c d h) as u.
    pose proof (log_order _ _ pf u).
    pose proof (log_order _ _ p v) as k. rewrite ln_1 in k. split; lra.
  - intros [l u].
    assert (q:floor_product m r<=exp(4*(g-signal e))<=1).
    { split.
      - rewrite <- (exp_ln _ pf).
        destruct (Rtotal_order (ln (floor_product m r)) (4*(g-signal e))) as [a|[a|a]].
        + apply Rlt_le. apply exp_increasing. assumption.
        + rewrite a. lra.
        + lra.
      - rewrite <- exp_0.
        destruct (Rtotal_order (4*(g-signal e)) 0) as [a|[a|a]].
        + apply Rlt_le. apply exp_increasing. assumption.
        + rewrite a. lra.
        + lra. }
    destruct (proj2 (product_range _ _ _ hr) q) as [a [b [c [d [h p]]]]].
    exists a,b,c,d. split. assumption.
    pose proof (preference_law _ _ _ _ _ _ hr h).
    rewrite gap_exact by (assumption || lra). rewrite p,ln_exp. lra.
Qed.

Check gap_range.
