(* Budget frontier for two actions. Load after Selector.v. The scalar
   baselines and all outcome laws remain fixed while the budget varies. *)

Definition feasible xs L b c :=
  exists ds, span L xs ds /\
    0 < b + dot slope0 xs ds /\ 0 < c + dot slope1 xs ds.

Theorem wins_iff xs L b c rho (mass : balanced xs) (opt : optimum xs L b c rho) :
  feasible xs L b c <-> 0 < rho.
Proof.
  rewrite <- (possible xs L b c rho opt). split.
  - intros [ds [ok [first second]]].
    destruct (translate_span xs L ds mass ok) as [es [good [left right]]].
    exists es. split. exact good. rewrite left, right. auto.
  - intros [ds [ok win]]. exists ds. split. now apply box_span. exact win.
Qed.

Lemma tv_nonneg xs t : 0 <= tv xs t.
Proof.
  unfold tv. induction xs as [|p ps ih]; simpl. lra.
  pose proof (Rabs_pos (selected p - mix t (action0 p) (action1 p))). lra.
Qed.

Theorem finite_test xs L b c (h : 0 <= L) (mass : balanced xs) :
  feasible xs L b c <-> forall t, candidate xs t -> 0 < dual xs L b c t.
Proof.
  destruct (tv_minimax xs L b c h mass) as [rho opt].
  rewrite (wins_iff xs L b c rho mass opt).
  destruct opt as [_ [_ [[t [ct eq]] upper]]]. split.
  - intros pos u [_ hu]. specialize (upper u hu). lra.
  - intro all. rewrite <- eq. now apply all.
Qed.

Definition blocked xs b c :=
  exists t, candidate xs t /\ tv xs t = 0 /\ mix t b c <= 0.
Definition clear_flats xs b c :=
  forall t, candidate xs t -> tv xs t = 0 -> 0 < mix t b c.
Definition rising xs t := candidate xs t /\ 0 < tv xs t.
Definition threshold xs b c t := - mix t b c / tv xs t.
Definition critical xs b c t :=
  clear_flats xs b c /\ rising xs t /\
    forall u, rising xs u -> threshold xs b c u <= threshold xs b c t.

Lemma divide_margin xs L b c t (gt : 0 < tv xs t) :
  dual xs L b c t = tv xs t * (L - threshold xs b c t).
Proof.
  unfold dual, threshold. field. lra.
Qed.

Lemma first_contact xs L b c t (crit : critical xs b c t)
    (eq : L = threshold xs b c t) :
  dual xs L b c t = 0 /\ forall u, candidate xs u -> 0 <= dual xs L b c u.
Proof.
  destruct crit as [good [[ct gt] best]]. split.
  - rewrite divide_margin by exact gt. rewrite eq. ring.
  - intros u cu. destruct (Rle_dec (tv xs u) 0).
    + assert (zero : tv xs u = 0) by (pose proof (tv_nonneg xs u); lra).
      specialize (good u cu zero). unfold dual. rewrite zero. lra.
    + assert (pos : 0 < tv xs u) by lra. specialize (best u (conj cu pos)).
      rewrite divide_margin by exact pos. apply Rmult_le_pos; lra.
Qed.

Theorem exact_sign xs L b c t rho (crit : critical xs b c t)
    (opt : optimum xs L b c rho) :
  (rho < 0 <-> L < threshold xs b c t) /\
  (rho = 0 <-> L = threshold xs b c t) /\
  (0 < rho <-> threshold xs b c t < L).
Proof.
  destruct opt as [_ [_ [[u [cu eq]] upper]]].
  pose proof (first_contact xs (threshold xs b c t) b c t crit eq_refl)
    as [zero nonneg].
  destruct crit as [good [[[ct ht] gt] best]].
  specialize (upper t ht). specialize (nonneg u cu).
  destruct (Rtotal_order L (threshold xs b c t)) as [lo|[tie|hi]].
  - assert (below : dual xs L b c t < 0).
    { rewrite divide_margin by exact gt. nra. } lra.
  - rewrite tie in upper, eq. lra.
  - assert (above : 0 < dual xs L b c u).
    { destruct (Rle_dec (tv xs u) 0).
      - assert (flat : tv xs u = 0) by (pose proof (tv_nonneg xs u); lra).
        specialize (good u cu flat). unfold dual. rewrite flat. lra.
      - unfold dual in *. nra. } lra.
Qed.

Theorem critical_tie xs b c t (mass : balanced xs) (crit : critical xs b c t)
    (ok : 0 <= threshold xs b c t) :
  optimum xs (threshold xs b c t) b c 0 /\
  ~ feasible xs (threshold xs b c t) b c.
Proof.
  destruct (tv_minimax xs _ b c ok mass) as [rho opt].
  pose proof (exact_sign xs _ b c t rho crit opt) as [_ [zero _]].
  assert (rho = 0) by (apply zero; reflexivity). subst rho.
  split. exact opt. rewrite (wins_iff xs _ b c 0 mass opt). lra.
Qed.

Theorem budget_frontier xs b c (mass : balanced xs) :
  (blocked xs b c /\ forall L, 0 <= L -> ~ feasible xs L b c) \/
  ((forall t, candidate xs t -> tv xs t = 0 /\ 0 < mix t b c) /\
    forall L, 0 <= L -> feasible xs L b c) \/
  (exists t, critical xs b c t /\
    forall L, 0 <= L -> (feasible xs L b c <-> threshold xs b c t < L)).
Proof.
  destruct (classic (blocked xs b c)) as [stop|go].
  - left. split. exact stop. intros L h.
    rewrite finite_test by assumption. destruct stop as [t [ct [zero bad]]].
    intro all. specialize (all t ct). unfold dual in all. rewrite zero in all. lra.
  - assert (good : clear_flats xs b c).
    { intros t ct zero. destruct (Rle_dec (mix t b c) 0). exfalso.
      apply go. exists t. auto. lra. }
    right. destruct (classic (exists t, rising xs t)) as [rise|flat].
    + right.
      destruct (finite_min (fun t => unit t /\ 0 < tv xs t)
        (fun t => -threshold xs b c t) (grid xs)) as [t [gt [[ht pos] best]]].
      * destruct rise as [v [[gv hv] pv]]. exists v. auto.
      * assert (crit : critical xs b c t).
        { split. exact good. split. split. split; assumption. exact pos.
          intros u [[gu hu] pu]. specialize (best u gu (conj hu pu)). lra. }
        exists t. split. exact crit. intros L h.
        destruct (tv_minimax xs L b c h mass) as [rho opt].
        rewrite (wins_iff xs L b c rho mass opt). exact (proj2 (proj2
          (exact_sign xs L b c t rho crit opt))).
    + left. assert (constant : forall t, candidate xs t -> tv xs t = 0).
      { intros t ct. destruct (Rle_dec (tv xs t) 0).
        - pose proof (tv_nonneg xs t). lra.
        - exfalso. apply flat. exists t. split. exact ct. lra. }
      split.
      * intros t ct. split. exact (constant t ct). apply good; auto.
      * intros L h. rewrite finite_test by assumption. intros t ct.
        unfold dual. rewrite constant by exact ct.
        specialize (good t ct (constant t ct)). lra.
Qed.

(* An optimal weight supplies a supporting line for the entire curve.
   For two budgets the two lines bound the secant on opposite sides. *)
Definition active xs L b c rho t := unit t /\ dual xs L b c t = rho.

Lemma active_exists xs L b c rho (opt : optimum xs L b c rho) :
  exists t, active xs L b c rho t.
Proof.
  destruct opt as [_ [_ [[t [[_ ht] eq]] _]]]. exists t. split; assumption.
Qed.

Theorem sensitivity xs b c L M r s t u
    (atL : optimum xs L b c r) (atM : optimum xs M b c s)
    (left : active xs L b c r t) (right : active xs M b c s u) :
  tv xs u * (M-L) <= s-r <= tv xs t * (M-L).
Proof.
  destruct atL as [_ [_ [_ dl]]], atM as [_ [_ [_ dm]]].
  destruct left as [ht et], right as [hu eu].
  specialize (dl u hu). specialize (dm t ht). unfold dual in *. split; lra.
Qed.

Theorem diminishing_slope xs b c L M r s t u
    (lt : L < M) (atL : optimum xs L b c r) (atM : optimum xs M b c s)
    (left : active xs L b c r t) (right : active xs M b c s u) :
  tv xs u <= tv xs t.
Proof.
  pose proof (sensitivity xs b c L M r s t u atL atM left right) as bounds.
  apply (Rmult_le_reg_r (M-L)); lra.
Qed.

Lemma variation_bound xs t (ht : unit t)
    (good : Forall (fun p => 0 <= selected p /\ 0 <= action0 p /\ 0 <= action1 p) xs) :
  2*tv xs t <= total selected xs + mix t (total action0 xs) (total action1 xs).
Proof.
  unfold tv, mix. unfold unit in ht. induction good as [|p ps [hr [ha hb]] rest ih].
  - simpl. lra.
  - simpl. assert (nonnegative : 0 <= t*action0 p + (1-t)*action1 p) by nra.
    destruct (Rle_dec 0 (selected p - (t*action0 p + (1-t)*action1 p))).
    + rewrite Rabs_pos_eq by assumption. lra.
    + rewrite Rabs_left by lra. lra.
Qed.

Theorem monotone_lipschitz xs b c L M r s
    (laws : normalized xs) (le : L <= M)
    (atL : optimum xs L b c r) (atM : optimum xs M b c s) :
  0 <= s-r <= M-L.
Proof.
  destruct (active_exists xs L b c r atL) as [t left].
  destruct (active_exists xs M b c s atM) as [u right].
  pose proof (sensitivity xs b c L M r s t u atL atM left right) as bounds.
  destruct laws as [one [two [three good]]].
  pose proof (variation_bound xs t (proj1 left) good) as bound.
  rewrite one, two, three in bound. unfold mix in bound.
  pose proof (tv_nonneg xs u). split; nra.
Qed.

Theorem concavity xs b c L M w r s y
    (hw : unit w) (atL : optimum xs L b c r) (atM : optimum xs M b c s)
    (atMix : optimum xs (mix w L M) b c y) :
  mix w r s <= y.
Proof.
  destruct (active_exists xs _ b c y atMix) as [t [ht eq]].
  destruct atL as [_ [_ [_ dl]]], atM as [_ [_ [_ dm]]].
  specialize (dl t ht). specialize (dm t ht).
  assert (line : y = mix w (dual xs L b c t) (dual xs M b c t)).
  { rewrite <- eq. unfold dual, mix. ring. }
  rewrite line. unfold unit in hw. unfold mix. nra.
Qed.

Theorem common_line xs b c L M w r s y t
    (hw : unit w) (atL : optimum xs L b c r) (atM : optimum xs M b c s)
    (atMix : optimum xs (mix w L M) b c y)
    (left : active xs L b c r t) (right : active xs M b c s t) :
  y = mix w r s /\ active xs (mix w L M) b c y t.
Proof.
  pose proof (concavity xs b c L M w r s y hw atL atM atMix) as lower.
  destruct atMix as [_ [_ [_ upper]]].
  destruct left as [ht eq], right as [_ eq']. specialize (upper t ht).
  assert (line : dual xs (mix w L M) b c t = mix w r s).
  { rewrite <- eq, <- eq'. unfold dual, mix. ring. }
  split. lra. split. exact ht. lra.
Qed.

(* The smallest slope, then smallest intercept, determines the final ray.
   Its onset is the largest crossover with any steeper line, clipped at zero. *)
Definition final_weight xs b c t :=
  candidate xs t /\
  (forall u, candidate xs u -> tv xs t <= tv xs u) /\
  (forall u, candidate xs u -> tv xs u = tv xs t -> mix t b c <= mix u b c).
Definition overtake xs b c t u :=
  (mix t b c - mix u b c) / (tv xs u - tv xs t).

Lemma final_choice xs b c : exists t, final_weight xs b c t.
Proof.
  destruct (finite_min unit (tv xs) (grid xs)) as [v [gv [hv small]]].
  - exists 0. split. left. reflexivity. unfold unit. lra.
  - destruct (finite_min (fun u => unit u /\ tv xs u = tv xs v)
      (fun u => mix u b c) (grid xs)) as [t [gt [[ht eq] best]]].
    + exists v. auto.
    + exists t. split. split; assumption. split.
      * intros u [gu hu]. rewrite eq. now apply small.
      * intros u [gu hu] same. apply best. exact gu. split. exact hu. now rewrite same.
Qed.

Lemma cutoff xs b c t (fin : final_weight xs b c t) :
  exists K, 0 <= K /\
    forall L, 0 <= L ->
      (K <= L <-> forall u, candidate xs u -> dual xs L b c t <= dual xs L b c u).
Proof.
  destruct fin as [ct [small best]].
  destruct (finite_min unit (fun u => -overtake xs b c t u) (grid xs))
    as [v [gv [hv high]]].
  - exists 0. split. left. reflexivity. unfold unit. lra.
  - exists (Rmax 0 (overtake xs b c t v)). split. apply Rmax_l.
    intros L h. split.
    + intros ge u [gu hu]. pose proof (small u (conj gu hu)) as le.
      destruct (Rle_dec (tv xs u) (tv xs t)).
      * assert (eq : tv xs u = tv xs t) by lra.
        specialize (best u (conj gu hu) eq). unfold dual. rewrite eq. lra.
      * specialize (high u gu hu). pose proof (Rmax_r 0 (overtake xs b c t v)).
        assert (bound : overtake xs b c t u <= L) by lra.
        assert (cross : overtake xs b c t u * (tv xs u - tv xs t) =
                        mix t b c - mix u b c) by (unfold overtake; field; lra).
        apply (Rmult_le_compat_r (tv xs u - tv xs t)) in bound.
        -- unfold dual. lra.
        -- lra.
    + intro all. apply Rmax_lub. exact h.
      specialize (all v (conj gv hv)). specialize (small v (conj gv hv)).
      destruct (Rle_dec (tv xs v) (tv xs t)).
      * assert (zero : tv xs v - tv xs t = 0) by lra.
        unfold overtake, Rdiv. rewrite zero, Rinv_0, Rmult_0_r. exact h.
      * apply (Rmult_le_reg_r (tv xs v - tv xs t)). lra.
        assert (cross : overtake xs b c t v * (tv xs v - tv xs t) =
                        mix t b c - mix v b c) by (unfold overtake; field; lra).
        unfold dual in all. lra.
Qed.

Theorem eventual_ray xs b c :
  exists t K, final_weight xs b c t /\ 0 <= K /\
    forall L rho, 0 <= L -> optimum xs L b c rho ->
      (K <= L <-> rho = dual xs L b c t).
Proof.
  destruct (final_choice xs b c) as [t fin].
  destruct (cutoff xs b c t fin) as [K [hk iff]].
  exists t, K. split. exact fin. split. exact hk. intros L rho h opt.
  destruct opt as [_ [_ [[u [cu eq]] upper]]]. rewrite (iff L h). split.
  - intros all. specialize (all u cu). specialize (upper t (proj2 (proj1 fin))). lra.
  - intros same v [_ hv]. rewrite <- same. exact (upper v hv).
Qed.

Theorem closest_weight xs b c t (mass : balanced xs) (fin : final_weight xs b c t) :
  forall u, unit u -> tv xs t <= tv xs u.
Proof.
  destruct (tv_minimax xs 1 0 0 ltac:(lra) mass) as [rho [_ [_ [[v [cv eq]] upper]]]].
  intros u hu. specialize (upper u hu). destruct fin as [_ [least _]].
  specialize (least v cv). unfold dual, mix in upper, eq. lra.
Qed.

Lemma tv_zero xs t : tv xs t = 0 <-> hidden xs t.
Proof.
  induction xs as [|p ps ih].
  - split. intro. constructor. intro. unfold tv. simpl. lra.
  - unfold hidden. rewrite Forall_cons_iff. fold (hidden ps t).
    assert (rec : tv (p::ps) t =
      Rabs (selected p - mix t (action0 p) (action1 p))/2 + tv ps t).
    { unfold tv. simpl. lra. }
    rewrite rec. split.
    + intro zero. pose proof (tv_nonneg ps t).
      pose proof (Rabs_pos (selected p - mix t (action0 p) (action1 p))).
      split.
      * destruct (Rle_dec 0 (selected p - mix t (action0 p) (action1 p))).
        -- rewrite Rabs_pos_eq in zero by assumption. lra.
        -- rewrite Rabs_left in zero by lra. lra.
      * apply ih. lra.
    + intros [same rest]. apply ih in rest. rewrite same, Rminus_diag_eq by reflexivity.
      rewrite Rabs_R0. lra.
Qed.

Definition plateau xs b c :=
  exists K y, 0 <= K /\ forall L rho, K <= L -> optimum xs L b c rho -> rho = y.

Theorem plateau_iff xs b c (mass : balanced xs) :
  plateau xs b c <-> exists u, unit u /\ hidden xs u.
Proof.
  destruct (eventual_ray xs b c) as [t [K [fin [hk iff]]]].
  split.
  - intros [M [y [hm constant]]]. set (L := K+M).
    assert (h : 0 <= L) by (unfold L; lra).
    destruct (tv_minimax xs L b c h mass) as [r ro].
    destruct (tv_minimax xs (L+1) b c ltac:(lra) mass) as [s so].
    pose proof (proj1 (iff L r h ro) ltac:(unfold L; lra)) as right.
    pose proof (proj1 (iff (L+1) s ltac:(lra) so) ltac:(unfold L; lra)) as next.
    pose proof (constant L r ltac:(unfold L; lra) ro).
    pose proof (constant (L+1) s ltac:(unfold L; lra) so).
    exists t. split. exact (proj2 (proj1 fin)).
    apply tv_zero. unfold dual in right, next. lra.
  - intros [u [hu equality]]. apply tv_zero in equality.
    pose proof (closest_weight xs b c t mass fin u hu).
    assert (zero : tv xs t = 0) by (pose proof (tv_nonneg xs t); lra).
    exists K, (mix t b c). split. exact hk. intros L rho ge opt.
    rewrite (proj1 (iff L rho ltac:(lra) opt) ge). unfold dual. rewrite zero. ring.
Qed.

Theorem obstruction_iff xs b c (mass : balanced xs) :
  (~ exists L, 0 <= L /\ feasible xs L b c) <->
  exists u, unit u /\ hidden xs u /\ mix u b c <= 0.
Proof.
  split.
  - intro none. destruct (budget_frontier xs b c mass) as [[stop _]|[[_ all]|[t [_ rule]]]].
    + destruct stop as [u [[_ hu] [zero bad]]]. exists u. split. exact hu. split.
      apply tv_zero. exact zero. exact bad.
    + exfalso. apply none. exists 0. split. lra. apply all. lra.
    + exfalso. apply none. set (L := Rmax 0 (threshold xs b c t) + 1).
      pose proof (Rmax_l 0 (threshold xs b c t)).
      pose proof (Rmax_r 0 (threshold xs b c t)).
      exists L. unfold L. split. lra. apply rule; lra.
  - intros [u [hu [same bad]]] [L [h win]].
    destruct (tv_minimax xs L b c h mass) as [rho opt].
    apply (wins_iff xs L b c rho mass opt) in win.
    destruct opt as [_ [_ [_ upper]]]. specialize (upper u hu).
    apply tv_zero in same. unfold dual in upper. rewrite same in upper. lra.
Qed.

(* The sensor example's first common tie is ln(27/4), independently
   of decimal approximations to the three logarithms. *)
Lemma sensor_budget b L (h : 0 <= L) :
  feasible example L b b <-> -6*b < L.
Proof.
  assert (mass : balanced example) by (unfold balanced, example; simpl; split; lra).
  destruct (tv_minimax example L b b h mass) as [rho opt].
  rewrite (wins_iff example L b b rho mass opt).
  destruct opt as [[ds [ok eq]] [upper _]].
  pose proof (example_bound b L ds ok).
  destruct (example_joint b L h) as [ad both].
  specialize (upper _ ad). lra.
Qed.

Theorem sensor_threshold L (h : 0 <= L) :
  let b := ln 2 / 3 - ln 3 / 2 in
  feasible example L b b <-> ln (27/4) < L.
Proof.
  intro b. rewrite sensor_budget by exact h.
  pose proof (ln_mult (27/4) (2^2) ltac:(lra) ltac:(lra)) as logs.
  replace (27/4 * 2^2) with (3^3) in logs by lra.
  rewrite (ln_pow 3 ltac:(lra)), (ln_pow 2 ltac:(lra)) in logs.
  simpl in logs. unfold b. lra.
Qed.

(* In two outcomes the midpoint forecast has a flat constraint at t = 1/2.
   Baselines 0 and 2 give a kink at L = 2, followed by a plateau at 1. *)
Definition midpoint := [masses (1/2) 1 0; masses (1/2) 0 1].

Lemma midpoint_bound L ds (ok : allowed L midpoint ds) :
  joint midpoint 0 2 ds <= Rmin (L/2) 1.
Proof.
  pose proof (weak_duality midpoint L 0 2 1 ds ltac:(unfold unit; lra) ok) as left.
  pose proof (weak_duality midpoint L 0 2 (1/2) ds ltac:(unfold unit; lra) ok) as mid.
  unfold support, midpoint in left, mid. simpl in left, mid.
  unfold coeff, mix, slope0, slope1 in left, mid. simpl in left, mid.
  rewrite Rmax_left in left by lra. rewrite Rmax_right in left by lra.
  rewrite !Rmax_left in mid by lra. fold midpoint in left, mid. apply Rmin_glb; lra.
Qed.

Theorem midpoint_plateau L rho (h : 0 <= L) (opt : optimum midpoint L 0 2 rho) :
  rho = Rmin (L/2) 1.
Proof.
  destruct opt as [[ds [ok eq]] [upper _]].
  pose proof (midpoint_bound L ds ok).
  assert (ad : allowed L midpoint [0; Rmin L 2]).
  { split. reflexivity. constructor. lra. constructor. unfold Rmin. destruct Rle_dec; lra.
    constructor. }
  specialize (upper _ ad).
  assert (value : joint midpoint 0 2 [0; Rmin L 2] = Rmin (L/2) 1).
  { unfold joint, midpoint. simpl. unfold slope0, slope1. simpl.
    unfold Rmin. repeat destruct Rle_dec; lra. }
  lra.
Qed.

Theorem permanent_tie :
  ~ exists L, 0 <= L /\ feasible midpoint L (-2) 2.
Proof.
  assert (mass : balanced midpoint) by (unfold balanced, midpoint; simpl; split; lra).
  apply (proj2 (obstruction_iff midpoint (-2) 2 mass)).
  exists (1/2). split. unfold unit. lra. split.
  - unfold hidden, midpoint, mix. constructor. simpl. lra.
    constructor. simpl. lra. constructor.
  - unfold mix. lra.
Qed.

Check wins_iff.
Check finite_test.
Check exact_sign.
Check critical_tie.
Check budget_frontier.
Check sensitivity.
Check diminishing_slope.
Check monotone_lipschitz.
Check concavity.
Check common_line.
Check eventual_ray.
Check closest_weight.
Check plateau_iff.
Check obstruction_iff.
Check sensor_threshold.
Check midpoint_plateau.
Check permanent_tie.
