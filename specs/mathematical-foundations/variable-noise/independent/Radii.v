(* A target in (0,1] determines each radius, even at the branch change.
   Keep the two implications so that both formulas must hold at the join. *)
Definition free_equations (w x:R) :=
  0 <= x /\ x < 1 /\
  (3*x <= 2 -> w = 1-2*x^2) /\
  (2 <= 3*x -> w = (1-x)^3*(1+3*x)).

Lemma high_continuous (w:R) :
  continuity (fun t => w-(1-t)^3*(1+3*t)).
Proof.
  intro a.
  assert (hi : continuity_pt id a) by (apply derivable_continuous_pt; apply derivable_id).
  assert (hc : forall r:R, continuity_pt (fun _ => r) a).
  { intro r. apply continuity_pt_const. unfold constant. intros. reflexivity. }
  assert (hd : continuity_pt (fun t => 1-t) a).
  { apply (continuity_pt_minus (fun _ => 1) id); auto. }
  apply (continuity_pt_minus (fun _ => w) (fun t => (1-t)^3*(1+3*t))). auto.
  apply (continuity_pt_mult (fun t => (1-t)^3) (fun t => 1+3*t)).
  - apply (continuity_pt_mult (fun t => 1-t) (fun t => (1-t)^2)). auto.
    apply (continuity_pt_mult (fun t => 1-t) (fun t => (1-t)^1)). auto.
    apply (continuity_pt_mult (fun t => 1-t) (fun _ => 1)); auto.
  - apply (continuity_pt_plus (fun _ => 1) (fun t => 3*t)). auto.
    apply (continuity_pt_mult (fun _ => 3) id); auto.
Qed.

Lemma free_root (w:R) : 0 < w -> w <= 1 -> {x : R | free_equations w x}.
Proof.
  intros hp h1. destruct (Rle_dec (1/9) w) as [hw|hw].
  - exists (sqrt ((1-w)/2)).
    pose proof (sqrt_pos ((1-w)/2)) as hn.
    pose proof (sqrt_def ((1-w)/2) (ltac:(lra))) as hs.
    assert (hb : 3*sqrt ((1-w)/2) <= 2) by nra.
    unfold free_equations. split. exact hn. split. lra. split.
    + intro h. lra.
    + intro h. replace (sqrt ((1-w)/2)) with (2/3) in * by lra. lra.
  - destruct (IVT _ (2/3) 1 (high_continuous w)
                   (ltac:(lra)) (ltac:(lra)) (ltac:(lra))) as [x [hx eq]].
    assert (lt : x < 1) by (destruct (Rle_dec 1 x); [replace x with 1 in eq by lra|]; lra).
    assert (gt : 2 < 3*x) by (destruct (Rle_dec (3*x) 2); [replace x with (2/3) in eq by lra|]; lra).
    exists x. unfold free_equations. repeat split; intros; lra.
Qed.

Lemma fixed_root (w:R) : 0 < w -> w <= 1 ->
  let y := sqrt (1-sqrt w) in 0 <= y /\ y < 1 /\ w = (1-y^2)^2.
Proof.
  intros hp h1. cbv zeta.
  pose proof (sqrt_pos w) as hn.
  pose proof (sqrt_def w (ltac:(lra))) as hw.
  assert (hb : 0 < sqrt w <= 1) by (split; nra).
  pose proof (sqrt_pos (1-sqrt w)) as hy.
  pose proof (sqrt_def (1-sqrt w) (ltac:(lra))) as hq.
  split. exact hy. split. nra.
  replace (1 - sqrt (1-sqrt w)^2) with (sqrt w) by lra. lra.
Qed.

Lemma product_upper (e:R) : domain e -> product e <= 1.
Proof.
  unfold domain. intro he.
  destruct (Rtotal_order e (1/2)) as [h|[h|h]].
  - pose proof (product_strict e (1/2) (ltac:(lra)) h (ltac:(lra))) as h1.
    rewrite product_half in h1. lra.
  - subst e. rewrite product_half. lra.
  - pose proof (product_strict (1-e) (1/2) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))) as h1.
    rewrite product_reflect,product_half in h1. lra.
Qed.

(* Total functions. Only values on the probability interval enter the results. *)
Definition free_radius (e:R) :=
  match Rle_dec (product e) 1 with
  | left h => proj1_sig (free_root _ (exp_pos (-4*signal e)) h)
  | right _ => 0
  end.
Definition fixed_radius (e:R) := sqrt (1-sqrt (product e)).

Theorem radii_match : supported free_radius fixed_radius.
Proof.
  intros e he. unfold free_radius, fixed_radius.
  pose proof (product_upper e he) as h.
  destruct (Rle_dec (product e) 1) as [hw|hw]; [|contradiction].
  destruct (free_root _ (exp_pos (-4*signal e)) hw) as [x [a [b [c d]]]].
  destruct (fixed_root (product e) (exp_pos _) h) as [f [g k]].
  unfold match_target. simpl proj1_sig. repeat split; assumption.
Qed.

Theorem radii_unique (e x y:R) : domain e ->
  match_target x y (product e) -> x = free_radius e /\ y = fixed_radius e.
Proof. intros he h. exact (target_eq _ _ _ _ _ h (radii_match e he)). Qed.

(* The low branch gives 1/9 at x=2/3. The high branch meets it precisely
   for coefficient 3. This rules out a nearby but wrong coefficient. *)
Lemma join_constraint (c:R) :
  (1-(2/3))^3*(1+c*(2/3)) = 1-2*(2/3)^2 <-> c=3.
Proof. split; intro h; lra. Qed.

(* Changing the signal source from the closed form to the finite law needs
   no regularity assumption. The output radii are pointwise unique. *)
Theorem channel_radii (e:R) : domain e ->
  match_target (free_radius e) (fixed_radius e) (exp (-4 * information e)) /\
  forall x y, match_target x y (exp (-4 * information e)) ->
              x = free_radius e /\ y = fixed_radius e.
Proof.
  intro he. rewrite channel_information by assumption.
  split. exact (radii_match e he). intros x y h. exact (radii_unique e x y he h).
Qed.
