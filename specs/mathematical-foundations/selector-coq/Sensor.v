(* Delayed plateau from a common two-outcome sensor.
   Append to Selector.v. One transition with a uniform old state.
   The same deterministic next-state rule is used for every forecast. *)
Inductive Next := D0 | D1 | U.
Inductive Act := Act0 | Act1.
Definition plan := bool -> Act.
Definition fixed0 : plan := fun _ => Act0.
Definition fixed1 : plan := fun _ => Act1.
Definition choose (clear : bool) : plan :=
  fun old => if Bool.eqb old clear then Act1 else Act0.
Definition transit old act :=
  match old, act with
  | false, Act0 => D0
  | true, Act1 => D1
  | _, _ => U
  end.
Definition observe (state : Next) : R * R :=
  match state with
  | D0 => (1, 0)
  | D1 => (0, 1)
  | U => (1/2, 1/2)
  end.
Definition sensor (a : plan) (old : bool) := observe (transit old (a old)).
Definition predict (a : plan) :=
  ((fst (sensor a false) + fst (sensor a true))/2,
   (snd (sensor a false) + snd (sensor a true))/2).
Definition row_entropy (v : R * R) :=
  - (fst v * ln (fst v) + snd v * ln (snd v)).
Definition ambiguity (a : plan) :=
  (row_entropy (sensor a false) + row_entropy (sensor a true))/2.

Definition h2 := ln 2.
Definition js_gap := 3/4 * ln 3 - h2.
Definition cutoff_budget := 2*h2 - 4*js_gap.
Definition level (clear : bool) := js_gap + (if clear then h2/2 else -h2/2).
Definition logits := [4*h2; 0].
Definition rows (clear : bool) :=
  [masses (fst (predict (choose clear))) (fst (predict fixed0)) (fst (predict fixed1));
   masses (snd (predict (choose clear))) (snd (predict fixed0)) (snd (predict fixed1))].
Definition forecasts := [masses (1/2) (3/4) (1/4); masses (1/2) (1/4) (3/4)].

Theorem realized_sensor :
  predict fixed0 = (3/4,1/4) /\ predict fixed1 = (1/4,3/4) /\
  (forall clear, predict (choose clear) = (1/2,1/2)) /\
  (forall state, 0 <= fst (observe state) /\ 0 <= snd (observe state) /\
      fst (observe state) + snd (observe state) = 1).
Proof.
  split. unfold predict, sensor, fixed0. simpl. f_equal; lra.
  split. unfold predict, sensor, fixed1. simpl. f_equal; lra.
  split.
  - intros []; unfold predict, sensor, choose; simpl; f_equal; lra.
  - intros []; simpl; repeat split; lra.
Qed.

Theorem realized_forecasts clear :
  rows clear = forecasts /\ normalized forecasts /\ hidden forecasts (1/2).
Proof.
  destruct realized_sensor as [p [q [r _]]].
  split. unfold rows. rewrite p, q, r. reflexivity.
  split.
  - unfold normalized, forecasts. simpl.
    split. lra. split. lra. split. lra.
    constructor. simpl. repeat split; lra. constructor. simpl. repeat split; lra.
    constructor.
  - unfold hidden, forecasts, mix.
    constructor. simpl. lra. constructor. simpl. lra. constructor.
Qed.

Lemma log_parts :
  ln (1/2) = -h2 /\ ln (1/4) = -2*h2 /\ ln (3/4) = ln 3 - 2*h2.
Proof.
  pose proof (ln_mult (1/2) 2 ltac:(lra) ltac:(lra)) as half.
  pose proof (ln_mult (1/4) (2^2) ltac:(lra) ltac:(lra)) as quarter.
  pose proof (ln_mult (3/4) (2^2) ltac:(lra) ltac:(lra)) as three.
  replace (1/2*2) with 1 in half by lra.
  replace (1/4*2^2) with 1 in quarter by lra.
  replace (3/4*2^2) with 3 in three by lra.
  rewrite ln_1 in half, quarter.
  rewrite (ln_pow 2 ltac:(lra)) in quarter, three.
  simpl in quarter, three. unfold h2. repeat split; lra.
Qed.

Theorem log_bounds :
  0 < h2 /\ 0 < js_gap < h2/2 /\
  cutoff_budget = 3 * ln (4/3) /\ 0 < cutoff_budget < 4*h2.
Proof.
  pose proof (ln_increasing 1 2 ltac:(lra) ltac:(lra)) as pos.
  rewrite ln_1 in pos.
  pose proof (ln_increasing (2^4) (3^3) ltac:(lra) ltac:(lra)) as low.
  pose proof (ln_increasing (3^3) (2^6) ltac:(lra) ltac:(lra)) as high.
  rewrite (ln_pow 2 ltac:(lra)), (ln_pow 3 ltac:(lra)) in low, high.
  pose proof (ln_mult (4/3) 3 ltac:(lra) ltac:(lra)) as eq.
  replace (4/3*3) with (2^2) in eq by lra.
  rewrite (ln_pow 2 ltac:(lra)) in eq.
  simpl in low, high, eq. unfold cutoff_budget, js_gap, h2. repeat split; lra.
Qed.

Theorem realized_ambiguity :
  ambiguity fixed0 = h2/2 /\ ambiguity fixed1 = h2/2 /\
  ambiguity (choose true) = 0 /\ ambiguity (choose false) = h2.
Proof.
  destruct log_parts as [half _].
  unfold ambiguity, sensor, fixed0, fixed1, choose, row_entropy. simpl.
  rewrite ln_1, half. repeat split; lra.
Qed.

Theorem common_entropy_gap : entropy_gap forecasts (1/2) = js_gap.
Proof.
  destruct log_parts as [half [quarter three]].
  unfold entropy_gap, forecasts, mix. simpl. rewrite half, quarter, three.
  unfold js_gap. lra.
Qed.

Definition realized_score clear Z ds :=
  score (rows clear) (ambiguity fixed0) (ambiguity fixed1)
    (ambiguity (choose clear)) logits Z ds.

Theorem realized_offsets clear :
  offset (rows clear) action0 (ambiguity fixed0) (ambiguity (choose clear)) logits =
    level clear - h2 /\
  offset (rows clear) action1 (ambiguity fixed1) (ambiguity (choose clear)) logits =
    level clear + h2.
Proof.
  destruct realized_ambiguity as [a [b [u v]]].
  destruct log_parts as [half [quarter three]].
  rewrite (proj1 (realized_forecasts clear)), a, b.
  unfold offset, cost, forecasts, logits, level, js_gap. simpl.
  rewrite half, quarter, three.
  destruct clear; [rewrite u | rewrite v]; split; lra.
Qed.

Theorem score_reduction clear Z ds :
  realized_score clear Z ds =
    joint forecasts (level clear - h2) (level clear + h2) ds.
Proof.
  destruct (realized_offsets clear) as [first second].
  unfold realized_score. rewrite shared_score, first, second.
  now rewrite (proj1 (realized_forecasts clear)).
Qed.

(* A common increment. Translation is immaterial. *)
Definition curve clear L := level clear - Rmax (4*h2 - L) 0 / 4.
Definition change L := [0; Rmin L (4*h2)].

Lemma span_shape L ds (ok : span L forecasts ds) :
  exists x y, ds = [x; y] /\ y - x <= L.
Proof.
  destruct ok as [len [z bounds]]. unfold forecasts in len.
  destruct ds as [|x [|y [|w ds]]]; try discriminate.
  inversion bounds as [|? ? px rest]; subst.
  inversion rest as [|? ? py tail]; subst.
  exists x, y. split. reflexivity. lra.
Qed.

Theorem attained clear L Z (budget : 0 <= L) :
  span L (rows clear) (change L) /\
  realized_score clear Z (change L) = curve clear L.
Proof.
  destruct log_bounds as [pos _].
  rewrite (proj1 (realized_forecasts clear)), score_reduction. split.
  - unfold change. split. reflexivity. exists 0.
    constructor. lra. constructor. unfold Rmin. destruct Rle_dec; lra. constructor.
  - unfold curve, joint, forecasts, change. simpl.
    unfold slope0, slope1. simpl. unfold Rmax, Rmin. repeat destruct Rle_dec; lra.
Qed.

Theorem upper_bound clear L Z ds (ok : span L (rows clear) ds) :
  realized_score clear Z ds <= curve clear L.
Proof.
  rewrite (proj1 (realized_forecasts clear)) in ok.
  destruct (span_shape L ds ok) as [x [y [-> bound]]].
  rewrite score_reduction. unfold curve, joint, forecasts. simpl.
  unfold slope0, slope1. simpl. unfold Rmax, Rmin. repeat destruct Rle_dec; lra.
Qed.

Theorem exact_maximum clear L (Z : list R -> R) (budget : 0 <= L) :
  (span L (rows clear) (change L) /\
     realized_score clear (Z (change L)) (change L) = curve clear L) /\
  (forall ds, span L (rows clear) ds -> realized_score clear (Z ds) ds <= curve clear L).
Proof.
  split. apply attained. exact budget. intros ds ok. apply upper_bound. exact ok.
Qed.

Definition strict_win clear L (Z : list R -> R) :=
  exists ds, span L (rows clear) ds /\ 0 < realized_score clear (Z ds) ds.

Lemma strict_sign clear L Z (budget : 0 <= L) :
  strict_win clear L Z <-> 0 < curve clear L.
Proof.
  destruct (exact_maximum clear L Z budget) as [[ok eq] bound]. split.
  - intros [ds [good gt]]. specialize (bound ds good). lra.
  - intro gt. exists (change L). split. exact ok. lra.
Qed.

Theorem exact_onset clear L :
  curve clear L = level clear <-> 4*h2 <= L.
Proof. unfold curve, Rmax. destruct Rle_dec; split; intros; lra. Qed.

Theorem strictly_rising clear L M (lt : L < M) (pre : L < 4*h2) :
  curve clear L < curve clear M.
Proof. unfold curve, Rmax. repeat destruct Rle_dec; lra. Qed.

Theorem clear_threshold L (Z : list R -> R) (budget : 0 <= L) :
  strict_win true L Z <-> 3 * ln (4/3) < L.
Proof.
  rewrite strict_sign by exact budget.
  destruct log_bounds as [p [[low hi] [eq range]]].
  unfold cutoff_budget in eq, range.
  unfold curve, level, Rmax. destruct Rle_dec; split; simpl; intros; lra.
Qed.

Theorem clear_sign L :
  (curve true L < 0 <-> L < cutoff_budget) /\
  (curve true L = 0 <-> L = cutoff_budget) /\
  (0 < curve true L <-> cutoff_budget < L).
Proof.
  destruct log_bounds as [p [[low hi] [eq range]]].
  unfold cutoff_budget in *. unfold curve, level, Rmax.
  destruct Rle_dec; simpl; repeat split; intros; lra.
Qed.

Theorem noisy_loss L Z ds (ok : span L (rows false) ds) :
  realized_score false Z ds < 0.
Proof.
  apply Rle_lt_trans with (curve false L).
  - apply upper_bound. exact ok.
  - destruct log_bounds as [p [[low hi] _]].
    unfold curve, level, Rmax. destruct Rle_dec; simpl; lra.
Qed.

Theorem noisy_never_wins L Z : ~ strict_win false L Z.
Proof.
  intros [ds [good gt]]. pose proof (noisy_loss L (Z ds) ds good). lra.
Qed.

(* At contact only action 0 ties. At the plateau both comparisons bind. *)
Definition first_gap clear Z ds :=
  cost (rows clear) action0 (ambiguity fixed0) logits Z ds -
  cost (rows clear) selected (ambiguity (choose clear)) logits Z ds.
Definition second_gap clear Z ds :=
  cost (rows clear) action1 (ambiguity fixed1) logits Z ds -
  cost (rows clear) selected (ambiguity (choose clear)) logits Z ds.

Theorem gap_formula clear Z x y :
  first_gap clear Z [x; y] = level clear - h2 + (y-x)/4 /\
  second_gap clear Z [x; y] = level clear + h2 - (y-x)/4.
Proof.
  unfold first_gap, second_gap. rewrite !cost_difference.
  destruct (realized_offsets clear) as [first second].
  rewrite first, second, (proj1 (realized_forecasts clear)).
  unfold forecasts. simpl. split; lra.
Qed.

Theorem exact_tie Z :
  span cutoff_budget (rows true) [0; cutoff_budget] /\
  first_gap true Z [0; cutoff_budget] = 0 /\
  second_gap true Z [0; cutoff_budget] = 2 * level true /\
  0 < second_gap true Z [0; cutoff_budget].
Proof.
  destruct log_bounds as [pos [[low high] [_ [start stop]]]].
  destruct (gap_formula true Z 0 cutoff_budget) as [a b].
  split.
  - rewrite (proj1 (realized_forecasts true)).
    split. reflexivity. exists 0.
    constructor. lra. constructor. lra. constructor.
  - rewrite a, b. unfold level, cutoff_budget. simpl. repeat split; lra.
Qed.

Theorem contact_unique Z x y (ok : span cutoff_budget (rows true) [x; y]) :
  0 <= realized_score true Z [x; y] <-> y-x = cutoff_budget.
Proof.
  rewrite (proj1 (realized_forecasts true)) in ok.
  destruct (span_shape cutoff_budget _ ok) as [u [v [eq bound]]].
  inversion eq; subst u v.
  destruct log_bounds as [p [[low hi] _]].
  rewrite score_reduction. unfold joint, forecasts. simpl.
  unfold slope0, slope1, level, Rmin. simpl.
  unfold cutoff_budget in *. destruct Rle_dec; split; intros; lra.
Qed.

Theorem plateau_unique clear Z x y :
  realized_score clear Z [x; y] = level clear <-> y-x = 4*h2.
Proof.
  rewrite score_reduction. unfold joint, forecasts. simpl.
  unfold slope0, slope1, Rmin. simpl. destruct Rle_dec; split; intros; lra.
Qed.

Theorem plateau_tie clear Z :
  first_gap clear Z [0; 4*h2] = level clear /\
  second_gap clear Z [0; 4*h2] = level clear.
Proof.
  destruct (gap_formula clear Z 0 (4*h2)) as [first second]. split; lra.
Qed.


(* Matching the same predictive mixture does not imply matching ambiguity. *)
Theorem ambiguity_mismatch clear :
  ambiguity (choose clear) <> mix (1/2) (ambiguity fixed0) (ambiguity fixed1).
Proof.
  destruct realized_ambiguity as [a [b [u v]]].
  destruct log_bounds as [positive _]. unfold mix. rewrite a, b.
  destruct clear; [rewrite u | rewrite v]; lra.
Qed.

Theorem ranking_contrast Z ds :
  rows true = rows false /\
  realized_score true Z ds - realized_score false Z ds = h2.
Proof.
  split.
  - rewrite (proj1 (realized_forecasts true)), (proj1 (realized_forecasts false)).
    reflexivity.
  - rewrite !score_reduction. unfold joint, level, Rmin.
    simpl. repeat destruct Rle_dec; lra.
Qed.

Theorem early_win (Z : list R -> R) :
  (exists L, 0 <= L < 2*h2 /\ strict_win true L Z) /\
  strict_win true (2*h2) Z.
Proof.
  destruct log_bounds as [pos [[low hi] [eq range]]].
  unfold cutoff_budget in eq, range. split.
  - exists (2*h2-2*js_gap). split. split; lra.
    rewrite clear_threshold by lra. lra.
  - rewrite clear_threshold by lra. lra.
Qed.


(* The two old states have mass 1/2 each. This explicit pushforward
   through the deterministic rule records the predicted latent law. *)
Definition indicator state target : R :=
  match state, target with
  | D0, D0 | D1, D1 | U, U => 1
  | _, _ => 0
  end.
Definition latent_mass (a : plan) state :=
  (indicator (transit false (a false)) state +
   indicator (transit true (a true)) state)/2.
Definition latent_law a := [latent_mass a D0; latent_mass a D1; latent_mass a U].

Theorem latent_laws :
  latent_law fixed0 = [1/2; 0; 1/2] /\ latent_law fixed1 = [0; 1/2; 1/2] /\
  latent_law (choose true) = [1/2; 1/2; 0] /\ latent_law (choose false) = [0; 0; 1].
Proof.
  unfold latent_law, latent_mass, fixed0, fixed1, choose. simpl.
  repeat split; repeat f_equal; lra.
Qed.

Theorem optimizer_iff clear Z L x y (ok : span L (rows clear) [x; y]) :
  realized_score clear Z [x; y] = curve clear L <-> y-x = Rmin L (4*h2).
Proof.
  rewrite (proj1 (realized_forecasts clear)) in ok.
  destruct (span_shape L _ ok) as [u [v [eq bound]]].
  inversion eq; subst u v.
  rewrite score_reduction. unfold curve, joint, forecasts. simpl.
  unfold slope0, slope1, Rmin, Rmax. simpl.
  repeat destruct Rle_dec; split; intros; lra.
Qed.

Theorem unique_mixture t :
  hidden forecasts t <-> t = 1/2.
Proof.
  split.
  - unfold hidden, forecasts, mix. intro hidden_law.
    inversion hidden_law as [|? ? first _]. simpl in first. lra.
  - intro eq. subst t. exact (proj2 (proj2 (realized_forecasts true))).
Qed.

Theorem no_independent_coin clear t :
  ambiguity (choose clear) <> mix t (ambiguity fixed0) (ambiguity fixed1).
Proof.
  destruct realized_ambiguity as [a [b [u v]]].
  rewrite a, b. unfold mix. replace (t*(h2/2)+(1-t)*(h2/2)) with (h2/2) by ring.
  destruct log_bounds as [pos _]. destruct clear; [rewrite u|rewrite v]; lra.
Qed.

Theorem entropy_control : curve true (2*h2) = js_gap /\ 0 < curve true (2*h2).
Proof.
  destruct log_bounds as [pos [[low hi] _]].
  unfold curve, level. simpl. rewrite Rmax_left by lra. split; lra.
Qed.

Theorem policy_cost_difference Z ds :
  cost (rows false) selected (ambiguity (choose false)) logits Z ds -
  cost (rows true) selected (ambiguity (choose true)) logits Z ds = h2.
Proof.
  destruct realized_ambiguity as [_ [_ [u v]]].
  rewrite (proj1 (realized_forecasts true)), (proj1 (realized_forecasts false)), u, v.
  unfold cost. ring.
Qed.

Theorem dual_witness clear L :
  (L <= 4*h2 ->
    dual forecasts L (level clear - h2) (level clear + h2) 1 = curve clear L) /\
  (4*h2 <= L ->
    dual forecasts L (level clear - h2) (level clear + h2) (1/2) = curve clear L).
Proof.
  split; intro part; unfold dual, tv, forecasts, mix, curve; simpl.
  - rewrite Rabs_left by lra. rewrite Rabs_pos_eq by lra.
    rewrite Rmax_left by lra. lra.
  - rewrite !Rabs_pos_eq by lra. rewrite Rmax_right by lra. lra.
Qed.


(* Identify the value in the original joint primal/dual contract. *)
Theorem certified_optimum clear L (budget : 0 <= L) :
  optimum forecasts L (level clear - h2) (level clear + h2) (curve clear L).
Proof.
  assert (mass : balanced forecasts) by
    (unfold balanced, forecasts; simpl; split; lra).
  destruct (tv_minimax forecasts L (level clear - h2) (level clear + h2)
    budget mass) as [value opt].
  assert (eq : curve clear L = value).
  { pose proof opt as [[ds [ok reach]] [upper _]].
    assert (ad : allowed L forecasts (change L)).
    { destruct log_bounds as [pos _].
      split. reflexivity. constructor. lra. constructor.
      unfold Rmin. destruct Rle_dec; lra. constructor. }
    specialize (upper _ ad).
    pose proof (proj2 (attained clear L 0 budget)) as here.
    rewrite score_reduction in here.
    assert (good : span L (rows clear) ds).
    { rewrite (proj1 (realized_forecasts clear)). exact (box_span _ _ _ ok). }
    pose proof (upper_bound clear L 0 ds good) as bound.
    rewrite score_reduction in bound. lra. }
  rewrite eq. exact opt.
Qed.

Check realized_sensor.
Check realized_forecasts.
Check log_bounds.
Check realized_ambiguity.
Check common_entropy_gap.
Check realized_offsets.
Check score_reduction.
Check attained.
Check upper_bound.
Check exact_maximum.
Check exact_onset.
Check strictly_rising.
Check clear_threshold.
Check clear_sign.
Check noisy_loss.
Check noisy_never_wins.
Check gap_formula.
Check exact_tie.
Check contact_unique.
Check plateau_unique.
Check plateau_tie.
Check ambiguity_mismatch.
Check ranking_contrast.
Check early_win.
Check latent_laws.
Check optimizer_iff.
Check unique_mixture.
Check no_independent_coin.
Check entropy_control.
Check policy_cost_difference.
Check dual_witness.
Check certified_optimum.
