(* Given a fair hidden bit, the first report is fair and the second equals
   its parity with the bit, followed by an independent flip of probability e.
   row sums and marginal sums enumerate the finite law explicitly. *)
Definition report (e:R) (h a b:bool) :=
  if Bool.eqb (xorb h a) b then (1-e)/2 else e/2.
Definition sum4 (p:bool -> bool -> R) :=
  p false false + p false true + p true false + p true true.
Definition forecast (e:R) (a b:bool) :=
  (report e false a b + report e true a b)/2.

Theorem report_law (e:R) (h:bool) : domain e ->
  (forall a b, 0 <= report e h a b) /\
  sum4 (report e h) = 1 /\
  (forall a, report e h a false + report e h a true = 1/2) /\
  (forall b, report e h false b + report e h true b = 1/2).
Proof.
  unfold domain. intro he. unfold sum4, report.
  destruct h; repeat split; intros; repeat match goal with z:bool |- _ => destruct z end; simpl; lra.
Qed.

Theorem uniform_forecast (e:R) (a b:bool) : forecast e a b = 1/4.
Proof. unfold forecast, report. destruct a,b; simpl; lra. Qed.

Definition weighted_log (p q:R) := p * ln (p/q).
Definition info_row (e:R) (h:bool) :=
  sum4 (fun a b => weighted_log (report e h a b) (forecast e a b)).
Definition information (e:R) := (info_row e false + info_row e true) / 2.

(* The zero-mass term is identically zero, independent of ln at zero. *)
Lemma cell_weight (p:R) : 0 <= p ->
  weighted_log (p/2) (1/4) = p/2*(ln p + ln 2).
Proof.
  intro hp. unfold weighted_log.
  destruct (Rle_dec p 0) as [hz|hz].
  - replace p with 0 by lra. lra.
  - replace (p/2/(1/4)) with (p*2) by field.
    rewrite (ln_mult p 2 (ltac:(lra)) (ltac:(lra))). reflexivity.
Qed.

Lemma row_information (e:R) (h:bool) : domain e -> info_row e h = signal e.
Proof.
  unfold domain. intro he. unfold info_row, sum4.
  repeat rewrite uniform_forecast.
  unfold report. destruct h; simpl;
  rewrite (cell_weight e (ltac:(lra))), (cell_weight (1-e) (ltac:(lra)));
  unfold signal; lra.
Qed.

Theorem channel_information (e:R) : domain e -> information e = signal e.
Proof.
  intro he. unfold information. rewrite !row_information by assumption. lra.
Qed.
