(* A common proof of the first tie and strict reversal in either family.
   A radius r denotes the ratio box [1-r, 1/(1-r)]. *)
Definition radius (r:R) := 0<=r /\ r<1.
Definition bound (r:R) := 1/(1-r).
Definition box (fixed:bool) (r a b c d:R) :=
  fits (1-r) (bound r) a b c d /\ (fixed=true -> margins a b c d).
Definition floor_product (fixed:bool) (r:R) :=
  if fixed then (1-r^2)^2 else if Rle_dec (3*r) 2 then 1-2*r^2
  else (1-r)^3*(1+3*r).
Definition cutoff (fixed:bool) := if fixed then fixed_radius else free_radius.

Lemma inverse_floor (r:R) : radius r -> (1-r)*bound r=1.
Proof. unfold bound,radius. intros. field. lra. Qed.

Lemma bound_strict (s r:R) : radius s -> radius r -> s<r -> bound s<bound r.
Proof. unfold radius,bound. intros. apply rat_order; lra. Qed.

Lemma box_nested (fixed:bool) (s r a b c d:R) :
  radius s -> radius r -> s<=r -> box fixed s a b c d -> box fixed r a b c d.
Proof.
  intros hs hr h [p q].
  assert (k:bound s<=bound r).
  { destruct (Rtotal_order s r) as [lt|[eq|gt]].
    - apply Rlt_le. apply bound_strict; assumption.
    - subst s. lra.
    - lra. }
  split. unfold fits in *. repeat split; lra. exact q.
Qed.

Lemma box_minimum (fixed:bool) (r:R) : radius r ->
   achieves (box fixed r) (floor_product fixed r).
Proof.
  intro hr. pose proof (inverse_floor _ hr) as inv. unfold radius in hr.
  destruct fixed.
  - destruct (fixed_minimum (1-r) (bound r) (ltac:(lra)) (ltac:(lra)) inv)
      as [lower [a [b [c [d [[fit margins_ok] eq]]]]]].
    unfold floor_product. replace (1-(1-r)) with r in lower,eq by lra.
    split.
    + intros j k l m [p q]. apply lower. split. exact p. apply q. reflexivity.
    + exists a,b,c,d. split. split. exact fit. auto. exact eq.
  - destruct (free_minimum (1-r) (bound r) (ltac:(lra)) (ltac:(lra)) inv) as [lo hi].
    assert (p : achieves (fits (1-r) (bound r)) (floor_product false r)).
    { unfold floor_product. destruct (Rle_dec (3*r) 2).
      - specialize (lo (ltac:(lra))). replace (1-(1-r)) with r in lo by lra. exact lo.
      - specialize (hi (ltac:(lra))). replace (4-3*(1-r)) with (1+3*r) in hi by lra. exact hi. }
    destruct p as [lower [a [b [c [d [fit eq]]]]]].
    split.
    + intros j k l m [f _]. apply lower. exact f.
    + exists a,b,c,d. split. split. exact fit. discriminate. exact eq.
Qed.

Lemma floor_matched (r:R) : radius r -> exists y,
    match_target r y (floor_product false r).
Proof.
  unfold radius. intros [hr h1]. set (p:=floor_product false r).
  assert (lo:3*r<=2 -> p=1-2*r^2).
  { intro h. unfold p,floor_product. destruct (Rle_dec (3*r) 2); lra. }
  assert (hi:2<=3*r -> p=(1-r)^3*(1+3*r)).
  { intro h. unfold p,floor_product. destruct (Rle_dec (3*r) 2).
    - replace r with (2/3) by lra. lra.
    - reflexivity. }
  assert (pos:0<p).
  { destruct (Rle_dec (3*r) 2).
    - rewrite lo by lra. nra.
    - rewrite hi by lra. apply Rmult_lt_0_compat. apply pow_lt. lra. lra. }
  assert (le:p<=1).
  { destruct (Rle_dec r 0).
    - rewrite lo by lra. nra.
    - pose proof (free_strict r p (ltac:(lra)) h1 lo hi).
      assert (u:0<=1-r^2<=1) by (split;nra). nra. }
  destruct (fixed_root p pos le) as [hn [ht eq]].
  exists (sqrt (1-sqrt p)). unfold match_target. repeat split; assumption.
Qed.

Lemma floor_strict (fixed:bool) (s r:R) : radius s -> radius r -> s<r ->
   floor_product fixed r < floor_product fixed s.
Proof.
  intros hs hr h. destruct fixed.
  - unfold floor_product. apply fixed_product_order; unfold radius in *; lra.
  - destruct (floor_matched _ hs) as [y p]. destruct (floor_matched _ hr) as [z q].
    exact (free_product_order _ _ _ _ _ _ p q h).
Qed.

Lemma cutoff_product (fixed:bool) (e:R) : domain e ->
  radius (cutoff fixed e) /\ floor_product fixed (cutoff fixed e)=product e.
Proof.
  intro he. destruct (radii_match e he) as [a [b [c [d [h [p q]]]]]].
  unfold radius,cutoff,floor_product. destruct fixed.
  - repeat split; auto.
  - split. split; assumption. destruct (Rle_dec (3*free_radius e) 2); symmetry.
    + apply p. assumption.
    + apply q. lra.
Qed.

Definition tie (m:bool) (e r:R) :=
  exists a b c d, box m r a b c d /\ gap e a b c d = 0.
Definition reversal (m:bool) (e r:R) :=
  exists a b c d, box m r a b c d /\ gap e a b c d < 0.
Definition preserves (m:bool) (e r:R) :=
  forall a b c d, box m r a b c d -> 0 < gap e a b c d.

Lemma box_sign (m:bool) (e r a b c d:R) : domain e -> radius r ->
  box m r a b c d ->
  (gap e a b c d = 0 <-> a*b*c*d=product e) /\
  (gap e a b c d < 0 <-> a*b*c*d<product e).
Proof.
  intros he hr [f _]. unfold fits in f. unfold radius in hr.
  apply gap_sign; [exact he|lra|lra|lra|lra].
Qed.

Theorem tie_exact (m:bool) (e r:R) : domain e -> radius r ->
    (tie m e r <-> cutoff m e <= r).
Proof.
  intros he hr. destruct (cutoff_product m e he) as [ht eq]. split.
  - intros [a [b [c [d [f h]]]]].
    destruct (box_sign m e r a b c d he hr f) as [[q _] _]. specialize (q h).
    destruct (box_minimum m r hr) as [lb _]. specialize (lb _ _ _ _ f).
    destruct (Rle_dec (cutoff m e) r); [assumption|].
    pose proof (floor_strict m _ _ hr ht (ltac:(lra))). lra.
  - intro le. destruct (box_minimum m _ ht) as [_ [a [b [c [d [f h]]]]]].
    pose proof (box_nested m _ _ _ _ _ _ ht hr le f) as g.
    exists a,b,c,d. split. exact g.
    destruct (box_sign m e r a b c d he hr g) as [[_ q] _]. apply q. lra.
Qed.

Theorem reversal_exact (m:bool) (e r:R) : domain e -> radius r ->
    (reversal m e r <-> cutoff m e < r).
Proof.
  intros he hr. destruct (cutoff_product m e he) as [ht eq]. split.
  - intros [a [b [c [d [f h]]]]].
    destruct (box_sign m e r a b c d he hr f) as [_ [q _]]. specialize (q h).
    destruct (Rle_dec r (cutoff m e)) as [le|gt]; [|lra].
    pose proof (box_nested m _ _ _ _ _ _ hr ht le f) as g.
    destruct (box_minimum m _ ht) as [lb _]. specialize (lb _ _ _ _ g). lra.
  - intro lt. destruct (box_minimum m r hr) as [_ [a [b [c [d [f h]]]]]].
    exists a,b,c,d. split. exact f.
    destruct (box_sign m e r a b c d he hr f) as [_ [_ q]]. apply q.
    pose proof (floor_strict m _ _ ht hr lt). lra.
Qed.

Theorem preserves_exact (m:bool) (e r:R) : domain e -> radius r ->
    (preserves m e r <-> r < cutoff m e).
Proof.
  intros he hr. split.
  - intros h. destruct (Rle_dec (cutoff m e) r) as [le|gt]; [|lra].
    destruct (proj2 (tie_exact m e r he hr) le) as [a [b [c [d [f k]]]]].
    specialize (h _ _ _ _ f). lra.
  - intros h a b c d f. destruct (Rtotal_order (gap e a b c d) 0) as [lt|[eq|gt]].
    + assert (k:reversal m e r) by (exists a,b,c,d; auto).
      apply (proj1 (reversal_exact m e r he hr)) in k. lra.
    + assert (k:tie m e r) by (exists a,b,c,d; auto).
      apply (proj1 (tie_exact m e r he hr)) in k. lra.
    + assumption.
Qed.

Lemma bound_order (s r:R) : radius s -> radius r ->
  (bound s < bound r <-> s < r).
Proof.
  intros hs hr. split.
  - intro h. destruct (Rtotal_order s r) as [lt|[eq|gt]].
    + exact lt.
    + subst s. lra.
    + pose proof (bound_strict r s hr hs gt). lra.
  - apply bound_strict; assumption.
Qed.

(* Both endpoints are excluded. The free family cannot reverse at its first
   tie. The fixed family no longer preserves a strict gap at its own tie. *)
Theorem separating_interval (e B:R) : domain e -> 1<=B ->
  (reversal false e (1-1/B) /\ preserves true e (1-1/B) <->
   bound (free_radius e) < B < bound (fixed_radius e)).
Proof.
  intros he hb.
  assert (hr:radius (1-1/B)).
  { unfold radius. split.
    - apply (Rmult_le_reg_r B). lra. replace ((1-1/B)*B) with (B-1) by (field;lra). lra.
    - apply (Rmult_lt_reg_r B). lra. replace ((1-1/B)*B) with (B-1) by (field;lra). lra. }
  assert (eq:bound (1-1/B)=B) by (unfold bound; field; lra).
  destruct (cutoff_product false e he) as [hf _].
  destruct (cutoff_product true e he) as [hg _].
  rewrite (reversal_exact false _ _ he hr),(preserves_exact true _ _ he hr).
  rewrite <-(bound_order _ _ hf hr),<-(bound_order _ _ hr hg),eq.
  reflexivity.
Qed.

Theorem preference_law (m:bool) (r a b c d:R) : radius r -> box m r a b c d ->
  0<a/4 /\ 0<b/4 /\ 0<c/4 /\ 0<d/4 /\ a/4+b/4+c/4+d/4=1 /\
  (m=true -> a/4+b/4=1/2 /\ c/4+d/4=1/2 /\ a/4+c/4=1/2 /\ b/4+d/4=1/2).
Proof.
  unfold radius,box,fits,margins. intros hr [f m0].
  split. lra. split. lra. split. lra. split. lra. split. lra.
  intro h. specialize (m0 h). repeat split; lra.
Qed.

Theorem unit_box (m:bool) (a b c d:R) : box m 0 a b c d ->
  a=1 /\ b=1 /\ c=1 /\ d=1.
Proof.
  unfold box,fits,bound. intros [f _].
  replace (1/(1-0)) with 1 in f by field. repeat split; lra.
Qed.

Theorem branch_three :
  bound (2/3)=3 /\ achieves (box false (2/3)) (1/9).
Proof.
  split. unfold bound. field.
  pose proof (box_minimum false (2/3) (ltac:(unfold radius;split;lra))) as lo.
  assert (k:floor_product false (2/3)=1/9)
    by (unfold floor_product; destruct (Rle_dec (3*(2/3)) 2); lra).
  rewrite k in lo. exact lo.
Qed.

Check tie_exact.
Check reversal_exact.
Check preserves_exact.
Check separating_interval.
