From Coq Require Import Reals Psatz List Classical_Prop.
Import ListNotations.
Open Scope R_scope.

(* Each row records one outcome under the selector and both interventions.
   The finite optimization does not assume nonnegativity or normalization. *)
Record row := masses { selected : R; action0 : R; action1 : R }.

Definition mix (t x y : R) := t*x + (1-t)*y.
Definition unit (t : R) := 0 <= t <= 1.
Definition slope0 (p : row) := selected p - action0 p.
Definition slope1 (p : row) := selected p - action1 p.
Definition coeff (t : R) (p : row) := mix t (slope0 p) (slope1 p).
Definition crossing (p : row) := slope1 p / (action0 p - action1 p).
Definition grid (xs : list row) := 0 :: 1 :: map crossing xs.
Definition candidate xs t := In t (grid xs) /\ unit t.

Fixpoint total (f : row -> R) (xs : list row) : R :=
  match xs with [] => 0 | p :: ps => f p + total f ps end.

Fixpoint dot (f : row -> R) (xs : list row) (ds : list R) : R :=
  match xs, ds with
  | p :: ps, d :: es => f p * d + dot f ps es
  | _, _ => 0
  end.

Definition allowed (L : R) (xs : list row) (ds : list R) :=
  length xs = length ds /\ Forall (fun d => 0 <= d <= L) ds.
Definition weighted xs b c t ds :=
  mix t (b + dot slope0 xs ds) (c + dot slope1 xs ds).
Definition support xs L b c t :=
  mix t b c + L * total (fun p => Rmax 0 (coeff t p)) xs.
Definition joint xs b c ds :=
  Rmin (b + dot slope0 xs ds) (c + dot slope1 xs ds).

(* A finite constrained extremum. Crossings outside the interval are ignored.
   If action masses coincide, division is total in R and yields zero. *)
Lemma finite_min (P : R -> Prop)
    (f : R -> R) (ts : list R) :
  (exists t, In t ts /\ P t) ->
  exists t, In t ts /\ P t /\ forall u, In u ts -> P u -> f t <= f u.
Proof.
  induction ts as [|v vs ih].
  - intros [t [h _]]. inversion h.
  - intros [t [ht pt]]. destruct (classic (P v)) as [pv|nv].
    + destruct (classic (exists u, In u vs /\ P u)) as [some|none].
      * destruct (ih some) as [w [hw [pw best]]].
        destruct (Rle_dec (f v) (f w)).
        -- exists v. split. left. reflexivity. split. exact pv.
           intros u [<-|hu] pu. lra. specialize (best u hu pu). lra.
        -- exists w. split. right. exact hw. split. exact pw.
           intros u [<-|hu] pu. lra. exact (best u hu pu).
      * exists v. split. left. reflexivity. split. exact pv.
        intros u [<-|hu] pu. lra. exfalso. apply none. now exists u.
    + destruct ht as [<-|ht]. contradiction.
      destruct (ih (ex_intro _ t (conj ht pt))) as [w [hw [pw best]]].
      exists w. split. right. exact hw. split. exact pw.
      intros u [<-|hu] pu. contradiction. exact (best u hu pu).
Qed.

Lemma left_neighbor xs t (ht : unit t) (pos : 0 < t) :
  exists u, candidate xs u /\ u < t /\
    forall v, In v (grid xs) -> ~ (u < v < t).
Proof.
  destruct (finite_min (fun v => unit v /\ v < t) (fun v => -v) (grid xs)) as [u [gu [[hu lt] best]]].
  - exists 0. split. left. reflexivity. unfold unit. lra.
  - exists u. split. split; assumption. split. exact lt.
    intros v gv mid. specialize (best v gv). unfold unit in *. lra.
Qed.

Lemma right_neighbor xs t (ht : unit t) (small : t < 1) :
  exists u, candidate xs u /\ t < u /\
    forall v, In v (grid xs) -> ~ (t < v < u).
Proof.
  destruct (finite_min (fun v => unit v /\ t < v) (fun v => v) (grid xs)) as [u [gu [[hu gt] best]]].
  - exists 1. split. right. left. reflexivity. unfold unit. lra.
  - exists u. split. split; assumption. split. exact gt.
    intros v gv mid. specialize (best v gv). unfold unit in *. lra.
Qed.

(* No coordinate changes strict sign between neighboring grid points.
   A zero coefficient at either end leaves the choice free there. *)
Lemma adjacent_sign (p : row) (u v : R)
    (lt : u < v) (none : ~ (u < crossing p < v)) :
  (0 <= coeff u p /\ 0 <= coeff v p) \/
  (coeff u p <= 0 /\ coeff v p <= 0).
Proof.
  assert (line : forall t, coeff t p = slope1 p - t*(action0 p - action1 p)).
  { intro t. unfold coeff, mix, slope0, slope1. ring. }
  rewrite !line. unfold crossing in none.
  set (z := action0 p - action1 p) in *.
  set (x := slope1 p) in *.
  destruct (Rtotal_order z 0) as [neg|[zero|pos]].
  - assert (eq : x / z * z = x) by (field; lra).
    assert (anti : forall a b : R, a <= b -> b*z <= a*z).
    { intros a b ab. nra. }
    destruct (Rle_dec (x/z) u).
    + left. pose proof (anti (x/z) u ltac:(lra)).
      pose proof (anti (x/z) v ltac:(lra)). lra.
    + right. pose proof (anti u (x/z) ltac:(lra)).
      pose proof (anti v (x/z) ltac:(lra)). lra.
  - rewrite zero, !Rmult_0_r. lra.
  - assert (eq : x / z * z = x) by (field; lra).
    assert (mono : forall a b : R, a <= b -> a*z <= b*z).
    { intros a b ab. nra. }
    destruct (Rle_dec (x/z) u).
    + right. pose proof (mono (x/z) u ltac:(lra)).
      pose proof (mono (x/z) v ltac:(lra)). lra.
    + left. pose proof (mono u (x/z) ltac:(lra)).
      pose proof (mono v (x/z) ltac:(lra)). lra.
Qed.

Lemma common_endpoint p L u v (h : 0 <= L) (lt : u < v)
    (none : ~ (u < crossing p < v)) :
  exists d, 0 <= d <= L /\ coeff u p*d = L*Rmax 0 (coeff u p) /\
                           coeff v p*d = L*Rmax 0 (coeff v p).
Proof.
  destruct (adjacent_sign p u v lt none) as [[hu hv]|[hu hv]].
  - exists L. split. lra. rewrite !Rmax_right by assumption. split; ring.
  - exists 0. split. lra. rewrite !Rmax_left by assumption. split; ring.
Qed.

Lemma weighted_dot xs b c t ds :
  weighted xs b c t ds = mix t b c + dot (coeff t) xs ds.
Proof.
  unfold weighted, mix. revert ds.
  induction xs as [|p ps ih]; intros [|d es]; simpl; try ring.
  specialize (ih es). unfold coeff, mix in *. lra.
Qed.

Lemma common_corner xs L u v (h : 0 <= L) (lt : u < v)
    (none : forall p, In p xs -> ~ (u < crossing p < v)) :
  exists ds, allowed L xs ds /\
    dot (coeff u) xs ds = L*total (fun p => Rmax 0 (coeff u p)) xs /\
    dot (coeff v) xs ds = L*total (fun p => Rmax 0 (coeff v p)) xs.
Proof.
  induction xs as [|p ps ih].
  - exists []. split. split; constructor. simpl. split; ring.
  - destruct (common_endpoint p L u v h lt (none p (or_introl eq_refl)))
      as [d [hd [hu hv]]].
    destruct (ih (fun q hq => none q (or_intror hq))) as [es [[len good] [eu ev]]].
    exists (d::es). split.
    + split. simpl. now rewrite len. constructor; assumption.
    + simpl. rewrite hu, hv, eu, ev. split; ring.
Qed.

Lemma common_support xs L b c u v (h : 0 <= L) (lt : u < v)
    (none : forall w, In w (grid xs) -> ~ (u < w < v)) :
  exists ds, allowed L xs ds /\ weighted xs b c u ds = support xs L b c u /\
                               weighted xs b c v ds = support xs L b c v.
Proof.
  destruct (common_corner xs L u v h lt) as [ds [ok [hu hv]]].
  - intros p hp. apply none. right. right. now apply in_map.
  - exists ds. split. exact ok. unfold support. rewrite !weighted_dot, hu, hv. auto.
Qed.

(* Interpolation only changes coordinates free on the common support face. *)
Fixpoint interpolate (s : R) (ds es : list R) : list R :=
  match ds, es with
  | d :: dt, e :: et => mix s d e :: interpolate s dt et
  | _, _ => []
  end.

Lemma convex xs L ds es s (ok : unit s)
    (hd : allowed L xs ds) (he : allowed L xs es) :
  allowed L xs (interpolate s ds es) /\
  forall f, dot f xs (interpolate s ds es) = mix s (dot f xs ds) (dot f xs es).
Proof.
  revert ds es hd he. induction xs as [|p ps ih];
    intros [|d ds] [|e es] [ld ad] [le ae]; try discriminate.
  - split. split; constructor. intro f. simpl. unfold mix. ring.
  - apply Forall_cons_iff in ad, ae. destruct ad as [hd ad], ae as [he ae].
    simpl in ld, le. injection ld as ld. injection le as le.
    destruct (ih ds es (conj ld ad) (conj le ae))
      as [[len good] lin].
    split.
    + split. simpl. now rewrite len. constructor.
      * unfold unit in ok. unfold mix. split; nra.
      * exact good.
    + intro f. simpl. rewrite lin. unfold mix. ring.
Qed.

Lemma equalizer a b (ha : a <= 0) (hb : 0 <= b) :
  exists s, unit s /\ mix s a b = 0.
Proof.
  destruct (Rle_dec b a).
  - exists 0. unfold unit, mix. split; lra.
  - exists (b/(b-a)). split.
    + assert (eq : (b-a)*(b/(b-a)) = b) by (field; lra).
      unfold unit. split; apply (Rmult_le_reg_l (b-a)); lra.
    + unfold mix. field. lra.
Qed.

Lemma balance xs L b c t k ds es
    (hd : allowed L xs ds) (he : allowed L xs es)
    (wd : weighted xs b c t ds = k) (we : weighted xs b c t es = k)
    (neg : b + dot slope0 xs ds <= c + dot slope1 xs ds)
    (pos : c + dot slope1 xs es <= b + dot slope0 xs es) :
  exists fs, allowed L xs fs /\ b + dot slope0 xs fs = k /\ c + dot slope1 xs fs = k.
Proof.
  destruct (equalizer (b + dot slope0 xs ds - (c + dot slope1 xs ds))
                      (b + dot slope0 xs es - (c + dot slope1 xs es))
                      ltac:(lra) ltac:(lra)) as [s [hs eq]].
  destruct (convex xs L ds es s hs hd he) as [ok lin].
  exists (interpolate s ds es). split. exact ok.
  rewrite !lin.
  assert (same : b + mix s (dot slope0 xs ds) (dot slope0 xs es) =
                 c + mix s (dot slope1 xs ds) (dot slope1 xs es)).
  { unfold mix in *. lra. }
  assert (value :
      mix t (b + mix s (dot slope0 xs ds) (dot slope0 xs es))
            (c + mix s (dot slope1 xs ds) (dot slope1 xs es)) = k).
  { replace k with (mix s (weighted xs b c t ds) (weighted xs b c t es)).
    - unfold weighted, mix. ring.
    - rewrite wd, we. unfold mix. ring. }
  rewrite same in value. rewrite same. unfold mix in value |- *. split; lra.
Qed.

(* The slope of a corner's weighted margin is the difference of its margins.
   These corners need only be chosen at two adjacent grid points at a time. *)
Definition grid_min xs L b c t :=
  forall u, candidate xs u -> support xs L b c t <= support xs L b c u.

Lemma from_left xs L b c t (h : 0 <= L) (ht : unit t)
    (pos : 0 < t) (best : grid_min xs L b c t) :
  exists ds, allowed L xs ds /\ weighted xs b c t ds = support xs L b c t /\
             b + dot slope0 xs ds <= c + dot slope1 xs ds.
Proof.
  destruct (left_neighbor xs t ht pos) as [u [hu [lt gap]]].
  destruct (common_support xs L b c u t h lt gap) as [ds [ok [eu et]]].
  exists ds. split. exact ok. split. exact et.
  specialize (best u hu). rewrite <- eu, <- et in best.
  unfold weighted, mix in best.
  apply (Rmult_le_reg_l (t-u)). lra. lra.
Qed.

Lemma from_right xs L b c t (h : 0 <= L) (ht : unit t)
    (small : t < 1) (best : grid_min xs L b c t) :
  exists ds, allowed L xs ds /\ weighted xs b c t ds = support xs L b c t /\
             c + dot slope1 xs ds <= b + dot slope0 xs ds.
Proof.
  destruct (right_neighbor xs t ht small) as [u [hu [lt gap]]].
  destruct (common_support xs L b c t u h lt gap) as [ds [ok [et eu]]].
  exists ds. split. exact ok. split. exact et.
  specialize (best u hu). rewrite <- eu, <- et in best.
  unfold weighted, mix in best.
  apply (Rmult_le_reg_l (u-t)). lra. lra.
Qed.

Theorem grid_attainment xs L b c t (h : 0 <= L) (ht : unit t)
    (best : grid_min xs L b c t) :
  exists ds, allowed L xs ds /\ joint xs b c ds = support xs L b c t.
Proof.
  destruct (Rle_dec t 0).
  - destruct (from_right xs L b c t h ht ltac:(unfold unit in ht; lra) best)
      as [ds [ok [eq le]]].
    exists ds. split. exact ok. unfold joint. rewrite Rmin_right by assumption.
    assert (t = 0) by (unfold unit in ht; lra). subst t.
    unfold weighted, mix in eq. lra.
  - destruct (from_left xs L b c t h ht ltac:(lra) best) as [ds [ok [eq le]]].
    destruct (Rle_dec 1 t).
    + exists ds. split. exact ok. unfold joint. rewrite Rmin_left by assumption.
      assert (t = 1) by (unfold unit in ht; lra). subst t.
      unfold weighted, mix in eq. lra.
    + destruct (from_right xs L b c t h ht ltac:(lra) best) as [es [ok' [eq' le']]].
      destruct (balance xs L b c t _ ds es ok ok' eq eq' le le')
        as [fs [ad [first second]]].
      exists fs. split. exact ad. unfold joint. rewrite first, second.
      apply Rmin_left. lra.
Qed.

Lemma dot_upper xs L ds (ok : allowed L xs ds) (f : row -> R) :
  dot f xs ds <= L * total (fun p => Rmax 0 (f p)) xs.
Proof.
  revert ds ok. induction xs as [|p ps ih]; intros [|d es] [len good]; try discriminate.
  - simpl. lra.
  - simpl in len. injection len as len. apply Forall_cons_iff in good.
    destruct good as [hd rest]. specialize (ih es (conj len rest)). simpl.
    destruct (Rle_dec 0 (f p)).
    + rewrite Rmax_right by assumption. nra.
    + rewrite Rmax_left by lra. nra.
Qed.

Theorem weak_duality xs L b c t ds (ht : unit t) (ok : allowed L xs ds) :
  joint xs b c ds <= support xs L b c t.
Proof.
  apply Rle_trans with (weighted xs b c t ds).
  - unfold joint, weighted, mix, Rmin. unfold unit in ht.
    destruct Rle_dec; nra.
  - rewrite weighted_dot. unfold support. pose proof (dot_upper xs L ds ok (coeff t)). lra.
Qed.

Theorem finite_minimax xs L b c (h : 0 <= L) :
  exists t ds, candidate xs t /\ allowed L xs ds /\
    joint xs b c ds = support xs L b c t /\
    (forall es, allowed L xs es -> joint xs b c es <= joint xs b c ds) /\
    (forall u, unit u -> support xs L b c t <= support xs L b c u).
Proof.
  destruct (finite_min unit (support xs L b c) (grid xs)) as [t [gt [ht best]]].
  - exists 0. split. left. reflexivity. unfold unit. lra.
  - assert (minimizes : grid_min xs L b c t).
    { intros u [gu hu]. apply best; assumption. }
    destruct (grid_attainment xs L b c t h ht minimizes) as [ds [ok eq]].
    exists t, ds. split. split; assumption. split. exact ok. split. exact eq. split.
    + intros es he. rewrite eq. exact (weak_duality xs L b c t es ht he).
    + intros u hu. rewrite <- eq. exact (weak_duality xs L b c u ds hu ok).
Qed.

(* Half the L1 distance enters because the coefficients have zero sum. *)
Definition balanced xs :=
  total selected xs = total action0 xs /\ total selected xs = total action1 xs.
Definition tv xs t :=
  total (fun p => Rabs (selected p - mix t (action0 p) (action1 p))) xs / 2.
Definition dual xs L b c t := mix t b c + L*tv xs t.

Lemma total_diff xs (f g : row -> R) :
  total (fun p => f p - g p) xs = total f xs - total g xs.
Proof.
  induction xs as [|p ps ih]; simpl; lra.
Qed.

Lemma coeff_mass xs t :
  total (coeff t) xs =
    total selected xs - mix t (total action0 xs) (total action1 xs).
Proof.
  induction xs as [|p ps ih]; simpl.
  - unfold mix. ring.
  - unfold coeff, mix, slope0, slope1 in *. lra.
Qed.

Lemma positive_part xs (f : row -> R) :
  total (fun p => Rmax 0 (f p)) xs =
    (total f xs + total (fun p => Rabs (f p)) xs) / 2.
Proof.
  induction xs as [|p ps ih]; simpl. lra.
  destruct (Rle_dec 0 (f p)).
  - rewrite Rmax_right, Rabs_pos_eq by assumption. lra.
  - rewrite Rmax_left, Rabs_left by lra. lra.
Qed.

Lemma coeff_norm xs t :
  total (fun p => Rabs (coeff t p)) xs = 2*tv xs t.
Proof.
  unfold tv. induction xs as [|p ps ih]; simpl. lra.
  assert (eq : coeff t p = selected p - mix t (action0 p) (action1 p)).
  { unfold coeff, slope0, slope1, mix. ring. }
  rewrite eq. lra.
Qed.

Theorem support_tv xs L b c t (mass : balanced xs) :
  support xs L b c t = dual xs L b c t.
Proof.
  unfold support, dual. rewrite positive_part, coeff_norm, coeff_mass.
  destruct mass as [same0 same1]. rewrite <- same0, <- same1. unfold mix. field.
Qed.

Definition optimum xs L b c rho :=
  (exists ds, allowed L xs ds /\ joint xs b c ds = rho) /\
  (forall ds, allowed L xs ds -> joint xs b c ds <= rho) /\
  (exists t, candidate xs t /\ dual xs L b c t = rho) /\
  (forall t, unit t -> rho <= dual xs L b c t).

Theorem tv_minimax xs L b c (h : 0 <= L) (mass : balanced xs) :
  exists rho, optimum xs L b c rho.
Proof.
  destruct (finite_minimax xs L b c h)
    as [t [ds [gt [ok [eq [primal both]]]]]].
  exists (joint xs b c ds). split. now exists ds. split. exact primal. split.
  - exists t. split. exact gt. rewrite <- support_tv by exact mass. symmetry. exact eq.
  - intros u hu. rewrite eq, <- support_tv by exact mass. exact (both u hu).
Qed.

Theorem possible xs L b c rho (opt : optimum xs L b c rho) :
  (exists ds, allowed L xs ds /\
    0 < b + dot slope0 xs ds /\ 0 < c + dot slope1 xs ds) <-> 0 < rho.
Proof.
  destruct opt as [[ds [ok eq]] [upper _]]. split.
  - intros [es [he [first second]]]. specialize (upper es he).
    unfold joint, Rmin in upper. destruct Rle_dec; lra.
  - intro win. exists ds. split. exact ok. unfold joint, Rmin in eq.
    destruct Rle_dec; lra.
Qed.

Theorem boundary xs L b c (opt : optimum xs L b c 0) :
  (exists ds, allowed L xs ds /\
    0 <= b + dot slope0 xs ds /\ 0 <= c + dot slope1 xs ds) /\
  (forall ds, allowed L xs ds ->
    0 <= b + dot slope0 xs ds -> 0 <= c + dot slope1 xs ds ->
    b + dot slope0 xs ds = 0 \/ c + dot slope1 xs ds = 0).
Proof.
  destruct opt as [[ds [ok eq]] [upper _]]. split.
  - exists ds. split. exact ok. unfold joint, Rmin in eq. destruct Rle_dec; lra.
  - intros es he first second. specialize (upper es he).
    unfold joint, Rmin in upper. destruct Rle_dec; lra.
Qed.

(* Worst perturbations for the two actions may differ. This separation is
   valid for a universal decision and generally invalid for an existential one. *)
Lemma sharp_lower xs L f (h : 0 <= L) :
  exists ds, allowed L xs ds /\
    dot f xs ds = L * total (fun p => Rmin 0 (f p)) xs /\
    forall es, allowed L xs es -> dot f xs ds <= dot f xs es.
Proof.
  induction xs as [|p ps ih].
  - exists []. split. split; constructor. simpl. split. lra. intros. lra.
  - destruct ih as [ds [[len good] [eq lower]]].
    destruct (Rle_dec 0 (f p)) as [nonneg|neg].
    + exists (0::ds). split.
      * split. simpl. now rewrite len. constructor. lra. exact good.
      * simpl. rewrite Rmin_left by assumption. split. lra.
        intros [|e es] [n he]. discriminate.
        apply Forall_cons_iff in he. destruct he as [ok rest].
        injection n as n. specialize (lower es (conj n rest)). simpl. nra.
    + exists (L::ds). split.
      * split. simpl. now rewrite len. constructor. lra. exact good.
      * simpl. rewrite Rmin_right by lra. split. lra.
        intros [|e es] [n he]. discriminate.
        apply Forall_cons_iff in he. destruct he as [ok rest].
        injection n as n. specialize (lower es (conj n rest)). simpl. nra.
Qed.

Lemma negative_part xs (f : row -> R) :
  total (fun p => Rmin 0 (f p)) xs =
    (total f xs - total (fun p => Rabs (f p)) xs) / 2.
Proof.
  induction xs as [|p ps ih]; simpl. lra.
  destruct (Rle_dec 0 (f p)) as [nonneg|neg].
  - rewrite Rmin_left, Rabs_pos_eq by assumption. lra.
  - rewrite Rmin_right, Rabs_left by lra. lra.
Qed.

Lemma strict_all xs L b f (h : 0 <= L) (zero : total f xs = 0) :
  (forall ds, allowed L xs ds -> 0 < b + dot f xs ds) <->
  0 < b - L*(total (fun p => Rabs (f p)) xs / 2).
Proof.
  destruct (sharp_lower xs L f h) as [ds [ok [eq best]]].
  rewrite negative_part, zero in eq. split.
  - intro all. specialize (all ds ok). lra.
  - intros pos es he. specialize (best es he). lra.
Qed.

Theorem uniform xs L b c (h : 0 <= L) (mass : balanced xs) :
  (forall ds, allowed L xs ds ->
    0 < b + dot slope0 xs ds /\ 0 < c + dot slope1 xs ds) <->
  0 < Rmin (b-L*tv xs 1) (c-L*tv xs 0).
Proof.
  destruct mass as [same0 same1].
  assert (z0 : total slope0 xs = 0) by (unfold slope0; rewrite total_diff; lra).
  assert (z1 : total slope1 xs = 0) by (unfold slope1; rewrite total_diff; lra).
  assert (e0 : total (fun p => Rabs (slope0 p)) xs = 2*tv xs 1).
  { rewrite <- coeff_norm. clear same0 same1 z0 z1.
    induction xs as [|p ps ih]. reflexivity. simpl. rewrite ih.
    replace (coeff 1 p) with (slope0 p) by (unfold coeff, mix; ring). reflexivity. }
  assert (e1 : total (fun p => Rabs (slope1 p)) xs = 2*tv xs 0).
  { rewrite <- coeff_norm. clear same0 same1 z0 z1 e0.
    induction xs as [|p ps ih]. reflexivity. simpl. rewrite ih.
    replace (coeff 0 p) with (slope1 p) by (unfold coeff, mix; ring). reflexivity. }
  pose proof (strict_all xs L b slope0 h z0) as a.
  pose proof (strict_all xs L c slope1 h z1) as d.
  rewrite e0 in a. rewrite e1 in d. split.
  - intro both.
    assert (first : forall ds, allowed L xs ds -> 0 < b + dot slope0 xs ds).
    { intros ds ok. exact (proj1 (both ds ok)). }
    assert (second : forall ds, allowed L xs ds -> 0 < c + dot slope1 xs ds).
    { intros ds ok. exact (proj2 (both ds ok)). }
    apply a in first. apply d in second. unfold Rmin. destruct Rle_dec; lra.
  - intros win ds ok. unfold Rmin in win. split.
    + apply (proj2 a). destruct Rle_dec; lra. exact ok.
    + apply (proj2 d). destruct Rle_dec; lra. exact ok.
Qed.

(* Span at most L means the increments fit in a common interval of length L. *)
Definition span L xs (ds : list R) :=
  length (xs : list row) = length ds /\
  exists a, Forall (fun d => a <= d <= a+L) ds.

Lemma box_span xs L ds (ok : allowed L xs ds) : span L xs ds.
Proof.
  destruct ok as [len good]. split. exact len. exists 0. now rewrite Rplus_0_l.
Qed.

Lemma dot_shift xs ds a f (len : length xs = length ds) :
  dot f xs (map (fun d => d-a) ds) = dot f xs ds - a * total f xs.
Proof.
  revert ds len. induction xs as [|p ps ih]; intros [|d es] n; try discriminate.
  - simpl. ring.
  - simpl. injection n as n. rewrite ih by assumption. ring.
Qed.

Theorem translate_span xs L ds (mass : balanced xs) (ok : span L xs ds) :
  exists es, allowed L xs es /\ dot slope0 xs es = dot slope0 xs ds /\
                               dot slope1 xs es = dot slope1 xs ds.
Proof.
  destruct ok as [len [a good]]. destruct mass as [same0 same1].
  exists (map (fun d => d-a) ds). split.
  - split. now rewrite map_length. apply Forall_forall. intros y hy.
    apply in_map_iff in hy. destruct hy as [d [<- hd]].
    rewrite Forall_forall in good. specialize (good d hd). lra.
  - rewrite !dot_shift by exact len. unfold slope0, slope1.
    rewrite !total_diff, <- same0, <- same1. split; ring.
Qed.

(* Fixed laws and expected ambiguities. Z is any common log normalizer.
   For EFE choose the log-sum-exp of baseline logits plus the increment.
   The predictive entropy term uses zero times ln zero at zero mass. *)
Definition cost xs f A z Z ds :=
  A + total (fun p => f p * ln (f p)) xs - dot f xs z + Z - dot f xs ds.
Definition offset xs f A B z :=
  cost xs f A z 0 [] - cost xs selected B z 0 [].
Definition score xs A B C z Z ds :=
  Rmin (cost xs action0 A z Z ds - cost xs selected C z Z ds)
       (cost xs action1 B z Z ds - cost xs selected C z Z ds).

Lemma dot_sub xs ds (f g : row -> R) :
  dot (fun p => f p - g p) xs ds = dot f xs ds - dot g xs ds.
Proof.
  revert ds. induction xs as [|p ps ih]; intros [|d es]; simpl; try ring.
  rewrite ih. ring.
Qed.

Theorem cost_difference xs f A B z Z ds :
  cost xs f A z Z ds - cost xs selected B z Z ds =
  offset xs f A B z + dot (fun p => selected p - f p) xs ds.
Proof.
  rewrite dot_sub. unfold offset, cost. destruct xs; simpl; ring.
Qed.

Lemma shared_score xs A B C z Z ds :
  score xs A B C z Z ds =
  joint xs (offset xs action0 A C z) (offset xs action1 B C z) ds.
Proof.
  unfold score. rewrite !cost_difference. reflexivity.
Qed.

Definition normalized xs :=
  total selected xs = 1 /\ total action0 xs = 1 /\ total action1 xs = 1 /\
  Forall (fun p => 0 <= selected p /\ 0 <= action0 p /\ 0 <= action1 p) xs.

Theorem selector_efe xs L A B C z (Z : list R -> R)
    (h : 0 <= L) (laws : normalized xs) (logits : length z = length xs) :
  let b := offset xs action0 A C z in
  let c := offset xs action1 B C z in
  exists rho, optimum xs L b c rho /\
    (exists ds, span L xs ds /\ score xs A B C z (Z ds) ds = rho) /\
    (forall ds, span L xs ds -> score xs A B C z (Z ds) ds <= rho).
Proof.
  intros b c. destruct laws as [r [p [q _]]].
  assert (mass : balanced xs) by (unfold balanced; lra).
  destruct (tv_minimax xs L b c h mass) as [rho opt].
  exists rho. split. exact opt. destruct opt as [[ds [ok eq]] [upper _]]. split.
  - exists ds. split. now apply box_span. now rewrite shared_score.
  - intros es he. destruct (translate_span xs L es mass he) as [fs [hf [d0 d1]]].
    specialize (upper fs hf). unfold joint in upper. rewrite d0, d1 in upper.
    rewrite shared_score. exact upper.
Qed.

(* Independent hidden coin as a special case. Both hypotheses matter.
   The entropy gap is the weighted Jensen-Shannon divergence in nats. *)
Definition hidden xs w :=
  Forall (fun p => selected p = mix w (action0 p) (action1 p)) xs.
Definition entropy_gap xs w :=
  mix w (total (fun p => action0 p * ln (action0 p)) xs)
        (total (fun p => action1 p * ln (action1 p)) xs) -
  total (fun p => selected p * ln (selected p)) xs.

Lemma hidden_dot xs w ds (law : hidden xs w) :
  dot selected xs ds = mix w (dot action0 xs ds) (dot action1 xs ds).
Proof.
  revert ds. induction law as [|p ps eq rest ih]; intros [|d es]; simpl;
    unfold mix; try ring.
  rewrite eq, ih. unfold mix. ring.
Qed.

Theorem hidden_window xs A B C z Z ds w
    (law : hidden xs w) (ambiguity : C = mix w A B) (interior : 0 < w < 1) :
  let x := cost xs action0 A z Z ds in
  let y := cost xs action1 B z Z ds in
  let r := cost xs selected C z Z ds in
  let J := entropy_gap xs w in
  (r < x /\ r < y) <-> -J/(1-w) < x-y < J/w.
Proof.
  intros x y r J.
  assert (identity : r = mix w x y - J).
  { unfold x, y, r, cost, J, entropy_gap. rewrite ambiguity, (hidden_dot xs w z law), (hidden_dot xs w ds law).
    unfold mix. ring. }
  assert (left : (1-w)*(-J/(1-w)) = -J) by (field; lra).
  assert (right : w*(J/w) = J) by (field; lra).
  unfold mix in identity. split.
  - intros [first second]. split.
    + apply (Rmult_lt_reg_l (1-w)); lra.
    + apply (Rmult_lt_reg_l w); lra.
  - intros [lo hi].
    apply (Rmult_lt_compat_l (1-w)) in lo. 2: lra.
    apply (Rmult_lt_compat_l w) in hi. 2: lra. split; lra.
Qed.

(* A common uniform forecast, and two fixed interventions.
   At unit budget the separate optima can both be positive while every
   common perturbation fails. The scalar baseline is bounded externally. *)
Definition example := [masses (1/3) (2/3) (1/6);
                       masses (1/3) (1/6) (2/3);
                       masses (1/3) (1/6) (1/6)].

Lemma example_bound b L ds (ok : allowed L example ds) :
  joint example b b ds <= b + L/6.
Proof.
  apply Rle_trans with (support example L b b (1/2)).
  - apply weak_duality. unfold unit. lra. exact ok.
  - unfold support, example. simpl. unfold coeff, mix, slope0, slope1. simpl.
    rewrite Rmax_left by lra. rewrite Rmax_left by lra. rewrite Rmax_right by lra. lra.
Qed.

Theorem example_joint b L (h : 0 <= L) :
  allowed L example [0; 0; L] /\ joint example b b [0; 0; L] = b + L/6.
Proof.
  split.
  - split. reflexivity.
    constructor. lra. constructor. lra. constructor. lra. constructor.
  - unfold joint, example, Rmin. simpl. unfold slope0, slope1. simpl.
    destruct Rle_dec; lra.
Qed.

Theorem separate_failure b (hb : -1/3 < b < -1/6) :
  (exists ds, allowed 1 example ds /\ 0 < b + dot slope0 example ds) /\
  (exists es, allowed 1 example es /\ 0 < b + dot slope1 example es) /\
  (forall ds, allowed 1 example ds -> joint example b b ds < 0) /\
  (exists ds, allowed 2 example ds /\ 0 < joint example b b ds).
Proof.
  split.
  - exists [0; 1; 1]. split. split. reflexivity.
    constructor. lra. constructor. lra. constructor. lra. constructor.
    unfold example. simpl. unfold slope0. simpl. lra.
  - split.
    + exists [1; 0; 1]. split. split. reflexivity.
      constructor. lra. constructor. lra. constructor. lra. constructor.
      unfold example. simpl. unfold slope1. simpl. lra.
    + split.
      * intros ds ok. pose proof (example_bound b 1 ds ok). lra.
      * exists [0; 0; 2]. destruct (example_joint b 2 ltac:(lra)) as [ok eq].
        split. exact ok. lra.
Qed.

Check grid_attainment.
Check weak_duality.
Check finite_minimax.
Check support_tv.
Check tv_minimax.
Check possible.
Check boundary.
Check uniform.
Check translate_span.
Check cost_difference.
Check selector_efe.
Check hidden_window.
Check example_joint.
Check separate_failure.
