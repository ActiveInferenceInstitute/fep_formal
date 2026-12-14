(* Compute ambiguity as the conditional entropy and risk as the relative
   entropy of the predictive report law with respect to preference. *)
Definition ambiguity4 (e:R) (h:bool) :=
  -sum4 (fun a b => report e h a b * ln (report e h a b)).
Definition risk_cell (e a:R) (i j:bool) :=
  weighted_log (forecast e i j) (a/4).
Definition risk4 (e a b c d:R) :=
  risk_cell e a false false + risk_cell e b false true +
  risk_cell e c true false + risk_cell e d true true.
Definition joint_cost (e a b c d:R) :=
  (ambiguity4 e false + ambiguity4 e true)/2 + risk4 e a b c d.
Definition fair_cost :=
  -(1/2 * ln (1/2) + 1/2 * ln (1/2)) +
   weighted_log (1/2) (1/2) + weighted_log (1/2) (1/2).
Definition gap (e a b c d:R) := fair_cost + fair_cost - joint_cost e a b c d.

Lemma half_log : ln (1/2) = -ln 2.
Proof.
  pose proof (ln_mult 2 (1/2) (ltac:(lra)) (ltac:(lra))) as h.
  replace (2*(1/2)) with 1 in h by lra. rewrite ln_1 in h. lra.
Qed.

Lemma fair_cost_exact : fair_cost = ln 2.
Proof.
  unfold fair_cost, weighted_log.
  replace (1/2/(1/2)) with 1 by field. rewrite ln_1,half_log. lra.
Qed.

Lemma half_weight (p:R) : 0<=p ->
  p/2 * ln (p/2) = p/2 * (ln p - ln 2).
Proof.
  intro hp. destruct (Rle_dec p 0).
  - replace p with 0 by lra. lra.
  - replace (p/2) with (p*(1/2)) by field.
    rewrite (ln_mult p (1/2) (ltac:(lra)) (ltac:(lra))),half_log. lra.
Qed.

Theorem ambiguity_exact (e:R) (h:bool) : domain e ->
  ambiguity4 e h = 2*ln 2-signal e.
Proof.
  unfold domain. intro he. unfold ambiguity4, sum4, report.
  destruct h; simpl;
  rewrite (half_weight e (ltac:(lra))), (half_weight (1-e) (ltac:(lra)));
  unfold signal; lra.
Qed.

Lemma risk_cell_exact (e a:R) (i j:bool) : 0<a ->
  risk_cell e a i j = -(ln a)/4.
Proof.
  intro ha. unfold risk_cell,weighted_log. rewrite uniform_forecast.
  replace (1/4/(a/4)) with (/a) by (field; lra).
  assert (h:0 </a) by (apply Rinv_0_lt_compat; assumption).
  pose proof (ln_mult a (/a) ha h) as m.
  replace (a*/a) with 1 in m by (field; lra). rewrite ln_1 in m. lra.
Qed.

Lemma risk_exact (e a b c d:R) : 0<a -> 0<b -> 0<c -> 0<d ->
  risk4 e a b c d = -(ln (a*b*c*d))/4.
Proof.
  intros ha hb hc hd. unfold risk4.
  rewrite !risk_cell_exact by assumption.
  assert (p : 0<a*b) by (apply Rmult_lt_0_compat; assumption).
  assert (q : 0<a*b*c) by (apply Rmult_lt_0_compat; assumption).
  rewrite (ln_mult _ _ q hd), (ln_mult _ _ p hc), (ln_mult _ _ ha hb). lra.
Qed.

Theorem gap_exact (e a b c d:R) : domain e -> 0<a -> 0<b -> 0<c -> 0<d ->
  gap e a b c d = signal e + ln (a*b*c*d)/4.
Proof.
  intros he ha hb hc hd. unfold gap, joint_cost. rewrite fair_cost_exact.
  rewrite !ambiguity_exact by assumption. rewrite risk_exact by assumption. lra.
Qed.

Theorem gap_sign (e a b c d:R) : domain e -> 0<a -> 0<b -> 0<c -> 0<d ->
  (gap e a b c d = 0 <-> a*b*c*d = product e) /\
  (gap e a b c d < 0 <-> a*b*c*d < product e).
Proof.
  intros he ha hb hc hd. rewrite gap_exact by assumption. unfold product.
  assert (p:0<a*b*c*d) by (repeat first [apply Rmult_lt_0_compat|assumption]).
  split; split; intro h.
  - replace (-4*signal e) with (ln (a*b*c*d)) by lra. rewrite exp_ln by assumption. reflexivity.
  - rewrite h,ln_exp. lra.
  - rewrite <-(exp_ln _ p). apply exp_increasing. lra.
  - pose proof (ln_increasing _ _ p h) as q. rewrite ln_exp in q. lra.
Qed.

(* Verify that the two costs abbreviated by fair_cost are precisely the
   costs of the observed marginals, using their actual conditional laws. *)
Definition marginal (first:bool) (e:R) (h a:bool) :=
  if first then report e h a false + report e h a true
  else report e h false a + report e h true a.
Definition entropy2 (p:bool->R) := -(p false*ln(p false)+p true*ln(p true)).
Definition marginal_forecast (first:bool) (e:R) (a:bool) :=
  (marginal first e false a + marginal first e true a)/2.
Definition marginal_cost (first:bool) (e:R) :=
  (entropy2 (marginal first e false)+entropy2 (marginal first e true))/2 +
  weighted_log (marginal_forecast first e false) (1/2) +
  weighted_log (marginal_forecast first e true) (1/2).

Lemma marginal_fair (first:bool) (e:R) (h a:bool) : domain e ->
  marginal first e h a=1/2.
Proof.
  intro he. destruct (report_law e h he) as [_ [_ [p q]]].
  unfold marginal. destruct first. apply p. apply q.
Qed.

Theorem single_cost (first:bool) (e:R) : domain e -> marginal_cost first e=fair_cost.
Proof.
  intro he. unfold marginal_cost, entropy2, marginal_forecast, fair_cost.
  rewrite !marginal_fair by assumption.
  replace ((1/2+1/2)/2) with (1/2) by lra. lra.
Qed.

Theorem experiment_gap (e a b c d:R) : domain e ->
  marginal_cost true e + marginal_cost false e - joint_cost e a b c d =
  gap e a b c d.
Proof. intro he. rewrite !single_cost by assumption. reflexivity. Qed.
