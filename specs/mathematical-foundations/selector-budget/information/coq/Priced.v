(* Independent real-valued formulation. One fair bit, one binary action.
   z = P(A=1), r = P(S=1|A=0), x = P(S=0|A=1). *)
From Coq Require Import Reals Psatz.
Open Scope R_scope.

Definition bit (x:R) := 0 <= x <= 1.
Definition interior (x:R) := 0 < x < 1.
Definition fair (z r x:R) := (1-z)*r + z*(1-x) = 1/2.
Definition feasible (z r x:R) := bit z /\ bit r /\ bit x /\ fair z r x.
Definition alpha (z x:R) := 2*z*x.
Definition beta (z x:R) := 2*z*(1-x).
Definition h := ln 2.
Definition B (x:R) := x*ln x+(1-x)*ln (1-x).
Definition D (x y:R) := B x-x*ln y-(1-x)*ln (1-y).
Definition forecast (z:R) := 3/4-z/2.
Definition odds (p:R) := ln p - ln (1-p).
Definition pref (v:R) := exp v / (1+exp v).
Definition mistake (z r x:R) := (1-z)*r+z*x.
Definition info (z r x:R) := (1-z)*(B r+h) + z*(B x+h).
Definition cost (t v z r x:R) :=
 D (forecast z) (pref v) + h*mistake z r x + t*info z r x.
Definition optimum (t v d a b:R) :=
  feasible d a b /\ forall z r x, feasible z r x ->
    cost t v d a b <= cost t v z r x /\
    (cost t v z r x = cost t v d a b ->
       alpha z x = alpha d b /\ beta z x = beta d b).

Lemma hpos : 0<h.
Proof. unfold h. rewrite <-ln_1. apply ln_increasing; lra. Qed.

Lemma exp_diff (y x:R) (px:0<x) (py:0<y) :
 x*exp(ln y-ln x)=y.
Proof.
 replace (ln y-ln x) with (ln y + -ln x) by ring.
 rewrite exp_plus, exp_Ropp, !exp_ln by assumption. field. lra.
Qed.

Lemma strict_cell (x y:R) (hx:0<=x) (hy:0<y) (ne:x<>y) :
 x-y < x*(ln x - ln y).
Proof.
 destruct (Req_dec x 0) as [->|nz]; [lra|].
 assert (px:0<x) by lra.
 assert (hn:ln y-ln x <> 0).
 { intro q. apply ne. rewrite <- (exp_ln x px), <- (exp_ln y hy).
   f_equal. lra. }
 pose proof (Rmult_lt_compat_l _ _ _ px (exp_ineq1 _ hn)) as ht.
 rewrite exp_diff in ht by lra. lra.
Qed.

Lemma weak_cell (x y:R) (hx:0<=x) (hy:0<y) :
 x-y <= x*(ln x - ln y).
Proof.
 destruct (Req_dec x y) as [->|ne]; [lra|].
 apply Rlt_le. apply strict_cell; assumption.
Qed.

Lemma d_self (x:R) : D x x = 0.
Proof. unfold D,B. ring. Qed.

Theorem binary_kl (x y:R) (hx:bit x) (hy:interior y) :
 0<=D x y /\ (D x y=0 <-> x=y).
Proof.
 unfold bit,interior in *.
 destruct (Req_dec x y) as [->|ne]; [rewrite d_self; tauto || lra|].
 assert (hp:0<D x y).
 { pose proof (strict_cell x y ltac:(lra) ltac:(lra) ne).
   pose proof (weak_cell (1-x) (1-y) ltac:(lra) ltac:(lra)).
   unfold D,B. lra. } split; [lra|]. split; lra.
Qed.

Lemma pref_in (v:R): interior (pref v).
Proof.
 unfold pref,interior. pose proof (exp_pos v).
 split; [apply Rdiv_lt_0_compat; lra|].
 apply Rmult_lt_reg_r with (r:=1+exp v); [lra|].
 replace (exp v / (1+exp v) * (1+exp v)) with (exp v) by (field; lra).
 lra.
Qed.

Lemma odds_pref (v:R): odds (pref v) = v.
Proof.
 unfold odds,pref. pose proof (exp_pos v).
 replace (1-exp v/(1+exp v)) with (/ (1+exp v)) by (field;lra).
 unfold Rdiv. rewrite ln_mult, ln_exp; [ring|lra|apply Rinv_0_lt_compat;lra].
Qed.

Lemma forecast_in (z:R) (hz:bit z) : interior (forecast z).
Proof. unfold bit,interior,forecast in *; split; lra. Qed.

Lemma d_uniform (x:R): D x (1/2)=B x+h.
Proof.
 unfold D,h. replace (1-1/2) with (1/2) by field.
 replace (1/2) with (/2) by field. rewrite ln_Rinv by lra. ring.
Qed.

Theorem posterior_information (z r x:R):
 info z r x = (1-z)*D r (1/2)+z*D x (1/2).
Proof. unfold info. rewrite !d_uniform. reflexivity. Qed.
(* Exact decomposition relative to targets with the two tilt ratios. *)
Definition tilted (t u a b:R) :=
  interior a /\ interior b /\
  ln (1-b) = ln a + u + h/t /\ ln b = ln (1-a) + u - h/t.
Definition loss (a b z r x:R) := (1-z)*D r a + z*D x b.
Definition offset (t a:R) := h/2 + t*(h+(ln a+ln (1-a))/2).
Definition slope (t v d u:R) := (v-odds(forecast d))/2 + t*u.

Lemma split_information (t u a b z r x:R) (pt:0<t)
  (ti:tilted t u a b) (fz:fair z r x) :
 h*mistake z r x + t*info z r x =
 offset t a + t*z*u + t*loss a b z r x.
Proof.
 destruct ti as [_ [_ [hr hx]]].
 replace (offset t a + t*z*u + t*loss a b z r x)
      with (offset t a + t*z*u + t*loss a b z r x +
        ((1-z)*r + z*(1-x) - 1/2)*(h+t*(ln a-ln (1-a))))
      by (unfold fair in fz;rewrite fz;ring).
 unfold mistake,info,offset,loss,D.
 rewrite hr,hx. field. lra.
Qed.

Lemma risk_identity (z d v:R):
 D (forecast z) (pref v) - D (forecast d) (pref v) =
 D (forecast z) (forecast d) + ((v-odds(forecast d))/2)*(z-d).
Proof.
 generalize (odds_pref v).
 generalize (pref v). intros q hq.
 replace v with (odds q) by assumption.
 replace ((odds q-odds (forecast d))/2*(z-d)) with
 ((forecast z-forecast d)*(odds (forecast d)-odds q)) by (unfold forecast;field).
 unfold D,B,odds. ring.
Qed.

Theorem exact_regret (t v u d a b z r x:R) (pt:0<t)
  (ti:tilted t u a b) (fd:fair d a b) (fz:fair z r x) :
 cost t v z r x - cost t v d a b =
 D (forecast z) (forecast d) + t*loss a b z r x + slope t v d u * (z-d).
Proof.
 assert (zero:loss a b d a b = 0) by (unfold loss;rewrite !d_self;ring).
 pose proof (split_information t u a b z r x pt ti fz) as e.
 pose proof (split_information t u a b d a b pt ti fd) as f.
 rewrite zero in f. pose proof (risk_identity z d v) as g.
unfold cost,slope.
 rewrite (Rplus_assoc (D (forecast z) (pref v))), (Rplus_assoc (D (forecast d) (pref v))), e, f.
 clear ti fd fz pt e f zero.
 lra.
Qed.


Theorem optimum_certificate (t v u d a b:R) (pt:0<t)
 (ti:tilted t u a b) (hd:bit d) (fd:fair d a b)
 (sign:forall z, bit z -> 0<=slope t v d u * (z-d)) :
 optimum t v d a b.
Proof.
 pose proof ti as [ia [ib _]].
 assert (ba:bit a) by (unfold bit,interior in *; split;lra).
 assert (bb:bit b) by (unfold bit,interior in *; split;lra).
 split; [exact (conj hd (conj ba (conj bb fd)))|].
 intros z r x [hz [hr [hx fz]]].
 pose proof (exact_regret t v u d a b z r x pt ti fd fz) as er.
 destruct (binary_kl (forecast z) (forecast d)
   ltac:(clear -hz; unfold bit,forecast in *;split;lra)
   (forecast_in d hd)) as [nnf eqf].
 destruct (binary_kl r a hr ia) as [nnr eqr].
 destruct (binary_kl x b hx ib) as [nnx eqx].
 specialize (sign z hz).
 assert (n0:0<=(1-z)*D r a) by (clear -hz nnr; apply Rmult_le_pos;unfold bit in *;lra).
 assert (n1:0<=z*D x b) by (apply Rmult_le_pos;[exact (proj1 hz)|exact nnx]).
 assert (n2:0<=t*loss a b z r x) by (apply Rmult_le_pos;[apply Rlt_le,pt|unfold loss;apply Rplus_le_le_0_compat;assumption]).
 split; [clear -er n2 nnf sign; lra |]. intro same.
 assert (f:D (forecast z) (forecast d)=0) by (clear -er sign n2 nnf same;lra).
 apply eqf in f. unfold forecast in f.
 assert (zd:z=d) by (clear -f;lra). subst d.
 assert (e:t*loss a b z r x=0) by (clear -er sign n2 nnf same;lra).
 apply Rmult_integral in e. destruct e as [e|e];[clear -e pt;lra|].
 clear er sign n2 same nnf. unfold loss in e.
 assert (q:z*D x b=0) by (clear -e n0 n1;lra).
 apply Rmult_integral in q. unfold alpha,beta.
 destruct q as [->|q];[split;ring|].
 apply eqx in q. subst x. split;reflexivity.
Qed.
(* The two posterior errors are E t (-u) and E t u. *)
Definition band (t:R) := ln ((exp(h/t)+exp(-(h/t)))/2).
Definition boundary (t:R) := ln 3+2*t*band t.
Definition den (t:R) := exp(h/t)-exp(-(h/t)).
Definition err (t u:R) := (exp u-exp(-(h/t)))/den t.

Lemma ratio_pos (t:R) (pt:0<t) : 0<h/t.
Proof. apply Rdiv_lt_0_compat;[exact hpos|assumption]. Qed.

Lemma den_pos (t:R) (pt:0<t) : 0<den t.
Proof.
 unfold den. apply Rgt_minus,exp_increasing. pose proof (ratio_pos t pt). lra.
Qed.

Lemma band_bounds (t:R) (pt:0<t): 0<band t<h/t.
Proof.
 pose proof (ratio_pos t pt) as hm.
 pose proof (exp_ineq1 (h/t) ltac:(lra)).
 pose proof (exp_ineq1 (-(h/t)) ltac:(lra)).
 pose proof (den_pos t pt) as hd. unfold den in hd.
 unfold band. split.
 - rewrite <-ln_1. apply ln_increasing;lra.
 - apply exp_lt_inv. rewrite exp_ln by lra. lra.
Qed.

Lemma err_half (t:R) (pt:0<t): err t (band t) = 1/2.
Proof.
 pose proof (exp_pos (h/t)). pose proof (exp_pos (-(h/t))).
 pose proof (den_pos t pt) as hd. unfold den in hd.
 unfold err,band,den. rewrite exp_ln by lra. field; lra.
Qed.

Lemma err_lt (t u v:R) (pt:0<t) (hu:u<v): err t u < err t v.
Proof.
 unfold err,Rdiv. apply Rmult_lt_compat_r.
 - apply Rinv_0_lt_compat,den_pos,pt.
 - pose proof (exp_increasing _ _ hu). lra.
Qed.

Lemma err_range (t u:R) (pt:0<t) (hu: -band t<=u<=band t):
 0 < err t u <= 1/2.
Proof.
 split.
 - unfold err. apply Rdiv_lt_0_compat; [ | apply den_pos,pt].
   apply Rgt_minus,exp_increasing. pose proof (band_bounds t pt). lra.
 - destruct (Req_dec u (band t)) as [->|ne].
   + rewrite err_half by assumption; lra.
   + pose proof (err_lt t u (band t) pt ltac:(lra)). rewrite err_half in H by assumption. lra.
Qed.

Lemma tilt_first (t u:R) (pt:0<t):
 1-err t u = err t (-u) * exp (u+h/t).
Proof.
 pose proof (den_pos t pt) as hd.
 assert (ha:exp(-u)*exp(u+h/t)=exp(h/t)).
 { rewrite <-exp_plus. f_equal;ring. }
 assert (hb:exp(-(h/t))*exp(u+h/t)=exp u).
 { rewrite <-exp_plus. f_equal;ring. }
 unfold err. unfold den in *.
 replace ((exp(-u)-exp(-(h/t)))/(exp(h/t)-exp(-(h/t)))*exp(u+h/t))
  with ((exp(-u)*exp(u+h/t)-exp(-(h/t))*exp(u+h/t))/(exp(h/t)-exp(-(h/t)))) by (field;lra).
 rewrite ha,hb. field;lra.
Qed.

Theorem bracket_tilt (t u:R) (pt:0<t) (hu: -band t<=u<=band t):
 tilted t u (err t (-u)) (err t u).
Proof.
 pose proof (err_range t u pt hu) as hx.
 pose proof (err_range t (-u) pt ltac:(split;lra)) as hr.
 unfold tilted,interior. repeat split;try lra.
 - rewrite tilt_first by assumption. rewrite ln_mult,ln_exp; [ring|lra|apply exp_pos].
 - pose proof (tilt_first t (-u) pt) as eq. rewrite Ropp_involutive in eq.
   rewrite eq,ln_mult,ln_exp; [ring|lra|apply exp_pos].
Qed.
(* Fairness of the two posteriors is the scalar equation. *)
Definition mass (t v u:R) := 3/2-2*pref(v+2*t*u).
Definition balance (t v u:R) :=
  1/2-((1-mass t v u)*err t (-u)+mass t v u*(1-err t u)).

Lemma odds_order (p q:R) (hp:interior p) (hq:interior q) :
 odds p < odds q -> p < q.
Proof.
 unfold interior,odds in *; intro h.
 destruct (Rlt_dec p q); [assumption|].
 destruct (Req_dec p q) as [->|ne];[lra|].
 pose proof (ln_increasing q p ltac:(lra) ltac:(lra)).
 pose proof (ln_increasing (1-p) (1-q) ltac:(lra) ltac:(lra)). lra.
Qed.

Lemma right_odds : odds (3/4) = ln 3.
Proof.
 unfold odds. replace (1-3/4) with (1/4) by field.
 replace (3/4) with (3*(1/4)) by field. rewrite ln_mult by lra. ring.
Qed.

Lemma left_odds : odds (1/4) = -ln 3.
Proof.
 pose proof right_odds as eq. unfold odds in *.
 replace (1-3/4) with (1/4) in eq by field.
 replace (1-1/4) with (3/4) by field. lra.
Qed.

Lemma cont_err (t u:R) (pt:0<t) :
 continuity_pt (fun y:R => err t y) u.
Proof.
 unfold err.
 apply (continuity_pt_div (fun y:R => exp y-exp(-(h/t))) (fun _ => den t)).
 - apply (continuity_pt_minus exp (fun _ => exp (-(h/t)))).
   + apply derivable_continuous,derivable_exp.
   + apply continuity_pt_const. unfold constant. reflexivity.
 - apply continuity_pt_const. unfold constant. reflexivity.
 - pose proof (den_pos t pt). lra.
Qed.

Lemma cont_mass (t v u:R) : continuity_pt (mass t v) u.
Proof.
 set (e:=fun y:R => exp(v+2*t*y)).
 assert (ce:continuity_pt e u).
 { unfold e. apply (continuity_pt_comp (fun y => v+2*t*y) exp).
   - apply (continuity_pt_plus (fun _ => v) (fun y => 2*t*y)).
     + apply continuity_pt_const. unfold constant. reflexivity.
     + apply (continuity_pt_mult (fun _ => 2*t) (fun y => y)).
       * apply continuity_pt_const. unfold constant. reflexivity.
       * apply derivable_continuous,derivable_id.
   - apply derivable_continuous,derivable_exp. }
 apply (continuity_pt_minus (fun _ => 3/2) (fun y => 2*(e y/(1+e y)))).
 - apply continuity_pt_const. unfold constant. reflexivity.
 - apply (continuity_pt_mult (fun _ => 2) (fun y => e y/(1+e y))).
   + apply continuity_pt_const. unfold constant. reflexivity.
   + apply (continuity_pt_div e (fun y => 1+e y)).
     * exact ce.
     * apply (continuity_pt_plus (fun _ => 1) e).
       -- apply continuity_pt_const. unfold constant. reflexivity.
       -- exact ce.
     * pose proof (exp_pos (v+2*t*u)). unfold e. lra.
Qed.

Lemma cont_balance (t v:R) (pt:0<t) : continuity (balance t v).
Proof.
 intro u. set (s:=mass t v).
 apply (continuity_pt_minus (fun _=>1/2)
   (fun y => (1-s y)*err t (-y)+s y*(1-err t y))).
 - apply continuity_pt_const. unfold constant. reflexivity.
 - apply (continuity_pt_plus (fun y => (1-s y)*err t (-y))
     (fun y => s y*(1-err t y))).
   + apply (continuity_pt_mult (fun y => 1-s y) (fun y => err t (-y))).
     * apply (continuity_pt_minus (fun _ => 1) s).
       -- apply continuity_pt_const. unfold constant. reflexivity.
       -- apply cont_mass.
     * apply (continuity_pt_comp (fun y => -y) (err t)).
       -- apply (continuity_pt_opp (fun y => y)).
          apply derivable_continuous,derivable_id.
       -- apply cont_err,pt.
   + apply (continuity_pt_mult s (fun y => 1-err t y)).
     * apply cont_mass.
     * apply (continuity_pt_minus (fun _ => 1) (err t)).
       -- apply continuity_pt_const. unfold constant. reflexivity.
       -- apply cont_err,pt.
Qed.
Lemma endpoints (t v:R) (pt:0<t) (hv:-boundary t<v<boundary t):
 balance t v (-band t) < 0 /\ 0 < balance t v (band t).
Proof.
 unfold boundary in hv.
 assert (e1:0<mass t v (-band t)).
 { pose proof (odds_order (pref(v+2*t*(-band t))) (3/4)
   (pref_in _) ltac:(unfold interior;split;lra)) as q.
   rewrite odds_pref,right_odds in q.
   specialize (q ltac:(lra)). unfold mass. lra. }
 assert (e2:0<1-mass t v (band t)).
 { pose proof (odds_order (1/4) (pref(v+2*t*band t))
   ltac:(unfold interior;split;lra) (pref_in _)) as q.
   rewrite odds_pref,left_odds in q.
   specialize (q ltac:(lra)). unfold mass. lra. }
 pose proof (band_bounds t pt) as hb.
 pose proof (err_lt t (-band t) (band t) pt ltac:(lra)) as er.
 rewrite err_half in er by assumption.
 assert (hm:0<1/2-err t (-band t)) by lra.
 pose proof (Rmult_lt_0_compat _ _ e1 hm).
 pose proof (Rmult_lt_0_compat _ _ e2 hm).
 unfold balance. rewrite Ropp_involutive, err_half by assumption. split;lra.
Qed.

Theorem interior_root (t v:R) (pt:0<t) (hv:-boundary t<v<boundary t):
 exists u, -band t < u < band t /\ balance t v u=0.
Proof.
 destruct (endpoints t v pt hv) as [l r].
 pose proof (band_bounds t pt) as hb.
 destruct (IVT (balance t v) (-band t) (band t)
   (cont_balance t v pt) ltac:(lra) l r) as [u [hu eu]].
 exists u. split; [ |exact eu].
 split.
 - destruct (Req_dec u (-band t)) as [->|ne];lra.
 - destruct (Req_dec u (band t)) as [->|ne];lra.
Qed.

Lemma mass_interior (t v u:R) (pt:0<t)
 (hu:-band t<u<band t) (eq:balance t v u=0):
 interior (mass t v u).
Proof.
 pose proof (err_lt t u (band t) pt ltac:(lra)) as x.
 pose proof (err_lt t (-u) (band t) pt ltac:(lra)) as r.
 rewrite err_half in x,r by assumption.
 assert (px:0<1/2-err t u) by lra.
 assert (pr:0<1/2-err t (-u)) by lra.
 unfold balance in eq. unfold interior. split.
 - destruct (Rlt_dec 0 (mass t v u));[assumption|].
   pose proof (Rmult_lt_0_compat (1-mass t v u) _ ltac:(lra) pr).
   pose proof (Rmult_le_pos (-mass t v u) _ ltac:(lra) (Rlt_le _ _ px)).
   lra.
 - destruct (Rlt_dec (mass t v u) 1);[assumption|].
   pose proof (Rmult_lt_0_compat (mass t v u) _ ltac:(lra) px).
   pose proof (Rmult_le_pos (mass t v u-1) _ ltac:(lra) (Rlt_le _ _ pr)).
   lra.
Qed.
(* Existence of a unique optimal ordered channel, including both closed tails. *)
Definition solution (t v u:R) :=
 optimum t v (mass t v u) (err t (-u)) (err t u).

Lemma optimal_coordinates (t v d a b z r x:R)
 (hd:optimum t v d a b) (hz:optimum t v z r x) :
 z=d /\ alpha z x=alpha d b /\ beta z x=beta d b.
Proof.
 destruct hd as [fd md]. destruct hz as [fz mz].
 specialize (md z r x fz). specialize (mz d a b fd).
 destruct md as [ld eq]. destruct mz as [lz _].
 specialize (eq (Rle_antisym _ _ lz ld)). split;[|exact eq].
 clear -eq. unfold alpha,beta in eq. destruct eq. lra.
Qed.

Theorem solution_from_root (t v u:R) (pt:0<t)
 (hu:-band t<u<band t) (eq:balance t v u=0):
 solution t v u.
Proof.
 pose proof (mass_interior _ _ _ pt hu eq) as ms.
 apply (optimum_certificate t v u);[assumption| | | |].
 - apply bracket_tilt; [assumption|split;lra].
 - unfold bit,interior in *. split;lra.
 - unfold fair. unfold balance in eq. lra.
 - intros z hz.
   assert (zero:slope t v (mass t v u) u=0).
   { unfold slope.
     replace (forecast (mass t v u)) with (pref(v+2*t*u)) by (unfold forecast,mass;field).
     rewrite odds_pref. field. }
   rewrite zero. lra.
Qed.

Theorem unique_root (t v:R) (pt:0<t) (hv:-boundary t<v<boundary t):
 exists! u, -band t < u < band t /\ balance t v u=0.
Proof.
 destruct (interior_root _ _ pt hv) as [u [hu eu]].
 exists u. split;[split;assumption|]. intros w [hw ew].
 pose proof (solution_from_root t v u pt hu eu) as su.
 pose proof (solution_from_root t v w pt hw ew) as sw.
 destruct (optimal_coordinates _ _ _ _ _ _ _ _ su sw) as [eq _].
 unfold mass in eq.
 assert (e:pref(v+2*t*w)=pref(v+2*t*u)) by (clear -eq;lra).
 apply (f_equal odds) in e. rewrite !odds_pref in e.
 apply Rmult_eq_reg_l with (r:=t); [clear -e;lra|lra].
Qed.

Lemma blind_feasible (s:R) (hs:bit s): feasible s (1/2) (1/2).
Proof.
 unfold feasible,bit,fair in *. repeat split; lra.
Qed.

Theorem right_optimum (t v:R) (pt:0<t) (hv:boundary t<=v):
 optimum t v 0 (1/2) (err t (-band t)).
Proof.
 pose proof (band_bounds t pt) as hb.
 pose proof (bracket_tilt t (-band t) pt ltac:(split;lra)) as ti.
 rewrite Ropp_involutive,err_half in ti by assumption.
 apply (optimum_certificate t v (-band t)); [assumption|assumption| | |].
 - unfold bit. split;lra.
 - unfold fair. field.
 - intros z hz. apply Rmult_le_pos.
   + unfold slope. replace (forecast 0) with (3/4) by (unfold forecast;field).
     rewrite right_odds. unfold boundary in hv. lra.
   + unfold bit in hz. lra.
Qed.

Theorem left_optimum (t v:R) (pt:0<t) (hv:v<= -boundary t):
 optimum t v 1 (err t (-band t)) (1/2).
Proof.
 pose proof (band_bounds t pt) as hb.
 pose proof (bracket_tilt t (band t) pt ltac:(split;lra)) as ti.
 rewrite (err_half t pt) in ti.
 apply (optimum_certificate t v (band t)); [assumption|assumption| | |].
 - unfold bit. split;lra.
 - unfold fair. field.
 - intros z hz.
   replace (slope t v 1 (band t)*(z-1)) with ((-slope t v 1 (band t))*(1-z)) by ring.
   apply Rmult_le_pos.
   + unfold slope. replace (forecast 1) with (1/4) by (unfold forecast;field).
     rewrite left_odds. unfold boundary in hv. lra.
   + unfold bit in hz. lra.
Qed.

Theorem all_prices (t v:R) (pt:0<t): exists z r x, optimum t v z r x.
Proof.
 destruct (Rle_dec (boundary t) v) as [hi|hi].
 - exists 0,(1/2),(err t (-band t)). now apply right_optimum.
 - destruct (Rle_dec v (-boundary t)) as [lo|lo].
   + exists 1,(err t (-band t)),(1/2). now apply left_optimum.
   + destruct (interior_root t v pt ltac:(split;lra)) as [u [hu eu]].
     exists (mass t v u),(err t (-u)),(err t u). now apply solution_from_root.
Qed.
(* The input-output law used by the numerical diagnostic, in state order. *)
Definition cell (joint independent:R) := joint * (ln joint - ln independent).
Definition joint_info (p q:R) :=
 let z := (p+q)/2 in
 cell ((1-p)/2) ((1-z)/2) + cell ((1-q)/2) ((1-z)/2)
 + cell (p/2) (z/2) + cell (q/2) (z/2).
Definition channel_cost (t v p q:R) :=
 D (3/4-(p+q)/4) (pref v) + h*((1+p-q)/2) + t*joint_info p q.
Definition channel_opt (t v p q:R) :=
 bit p /\ bit q /\ forall c d, bit c -> bit d ->
 channel_cost t v p q <= channel_cost t v c d /\
 (channel_cost t v c d = channel_cost t v p q -> c=p /\ d=q).

Lemma cell_row (w x:R) (hw:0<=w) (hx:0<=x) :
 cell (w*x) (w/2) = w*(x*(ln x+h)).
Proof.
 unfold cell,h.
 destruct (Req_dec w 0) as [->|nw]; [ring|].
 destruct (Req_dec x 0) as [->|nx]; [ring|].
 unfold Rdiv.
 rewrite (ln_mult w x), (ln_mult w (/2)), ln_Rinv;
    try (apply Rinv_0_lt_compat; lra);try lra;ring.
Qed.

Lemma action_mass (z x:R) : (alpha z x + beta z x)/2=z.
Proof. unfold alpha,beta. field. Qed.

Theorem four_cells (z r x:R) (f:feasible z r x) :
 joint_info (alpha z x) (beta z x) = info z r x.
Proof.
 destruct f as [bz [br [bx fair0]]].
 unfold joint_info. rewrite action_mass. cbv zeta.
 unfold bit in bz,br,bx. unfold fair in fair0.
 replace ((1-alpha z x)/2) with ((1-z)*(1-r)) by (unfold alpha;lra).
 replace ((1-beta z x)/2) with ((1-z)*r) by (unfold beta;lra).
 replace (alpha z x/2) with (z*x) by (unfold alpha;field).
 replace (beta z x/2) with (z*(1-x)) by (unfold beta;field).
 rewrite !cell_row by lra. unfold info,B. ring.
Qed.

Theorem ordered_cost (t v z r x:R) (f:feasible z r x) :
 channel_cost t v (alpha z x) (beta z x) = cost t v z r x.
Proof.
 unfold channel_cost. rewrite (four_cells z r x f).
 replace (3/4-(alpha z x+beta z x)/4) with (forecast z) by
   (unfold forecast,alpha,beta;field).
 replace ((1+alpha z x-beta z x)/2) with (mistake z r x).
 - reflexivity.
 - destruct f as [_ [_ [_ eq]]]. unfold fair in eq.
   unfold alpha,beta,mistake. lra.
Qed.

Lemma bounded_actions (z r x:R) (f:feasible z r x):
 bit (alpha z x) /\ bit (beta z x).
Proof.
 destruct f as [bz [br [bx eq]]]. unfold fair in eq.
 unfold bit,alpha,beta in *.
 assert (a:0<=z*x) by (apply Rmult_le_pos;lra).
 assert (b:0<=z*(1-x)) by (apply Rmult_le_pos;lra).
 assert (c:0<=(1-z)*r) by (apply Rmult_le_pos;lra).
 assert (d:0<=(1-z)*(1-r)) by (apply Rmult_le_pos;lra).
 repeat split; lra.
Qed.

Lemma row_exists (w a:R) (ha:0<=a<=w) : exists x, bit x /\ w*x=a.
Proof.
 destruct (Req_dec w 0) as [->|nw].
 - exists 0. unfold bit. repeat split;lra.
 - exists (a/w).
   assert (e:w*(a/w)=a) by (field;lra).
   split;[|exact e]. unfold bit. split.
   + apply Rmult_le_reg_l with (r:=w);lra.
   + apply Rmult_le_reg_l with (r:=w);lra.
Qed.

Theorem every_channel (p q:R) (bp:bit p) (bq:bit q):
 exists z r x, feasible z r x /\ alpha z x=p /\ beta z x=q.
Proof.
 unfold bit in *.
 set (z:=(p+q)/2).
 destruct (row_exists (1-z) ((1-q)/2) ltac:(unfold z;split;lra)) as [r [br er]].
 destruct (row_exists z (p/2) ltac:(unfold z;split;lra)) as [x [bx ex]].
 exists z,r,x. unfold alpha,beta,feasible,fair,bit in *.
 unfold z in *. repeat split; lra.
Qed.

Theorem optimizer_bridge (t v z r x:R) (best:optimum t v z r x) :
 channel_opt t v (alpha z x) (beta z x).
Proof.
 destruct best as [fz ob].
 destruct (bounded_actions z r x fz) as [bp bq].
 unfold channel_opt. split;[exact bp|]. split;[exact bq|].
 intros c d bc bd.
 destruct (every_channel c d bc bd) as [s [w [y [fs [ec ed]]]]].
 subst c. subst d. rewrite (ordered_cost _ _ _ _ _ fz), (ordered_cost _ _ _ _ _ fs).
 now apply ob.
Qed.
(* A strict win means beating every blind randomized action. *)
Definition improves (t v:R) := exists p q, bit p /\ bit q /\
 forall s, bit s -> channel_cost t v p q < channel_cost t v s s.
Definition reachable (t L:R) := exists v, 4*h-L<=v<=4*h+L /\ improves t v.

Theorem all_channels (t v:R) (pt:0<t):
 exists p q, channel_opt t v p q.
Proof.
 destruct (all_prices _ v pt) as [z [r [x best]]].
 exists (alpha z x),(beta z x). now apply (optimizer_bridge t v z r x).
Qed.

Theorem active_channel (t v u:R) (pt:0<t)
 (hu:-band t<u<band t) (eq:balance t v u=0):
 let z:=mass t v u in let x:=err t u in
 channel_opt t v (alpha z x) (beta z x) /\ alpha z x < beta z x.
Proof.
 cbv zeta. split.
 - apply (optimizer_bridge t v (mass t v u) (err t (-u)) (err t u)).
   now apply solution_from_root.
 - pose proof (mass_interior _ _ _ pt hu eq) as ms. unfold interior in ms.
   pose proof (err_lt t u (band t) pt ltac:(lra)) as hx.
   rewrite err_half in hx by assumption. unfold alpha,beta.
   apply Rmult_lt_compat_l;lra.
Qed.

Theorem constant_zero (t v:R) (pt:0<t) (hi:boundary t<=v):
 channel_opt t v 0 0.
Proof.
 pose proof (optimizer_bridge _ _ _ _ _ (right_optimum _ _ pt hi)) as e.
 unfold alpha,beta in e.
 replace (2*0*err t (-band t)) with 0 in e by ring.
 replace (2*0*(1-err t (-band t))) with 0 in e by ring. exact e.
Qed.

Theorem constant_one (t v:R) (pt:0<t) (lo:v<= -boundary t):
 channel_opt t v 1 1.
Proof.
 pose proof (optimizer_bridge _ _ _ _ _ (left_optimum _ _ pt lo)) as e.
 unfold alpha,beta in e.
 replace (2*1*(1/2)) with 1 in e by field.
 replace (2*1*(1-1/2)) with 1 in e by field. exact e.
Qed.

Lemma beats_blind (t v p q:R) (opt:channel_opt t v p q) (ne:p<q):
 improves t v.
Proof.
 destruct opt as [bp [bq all]].
 exists p,q. split;[exact bp|]. split;[exact bq|].
 intros s bs. destruct (all s s bs bs) as [le unique].
 destruct (Req_dec (channel_cost t v s s) (channel_cost t v p q)) as [eq|neq].
 - destruct (unique eq). lra.
 - lra.
Qed.

Theorem strict_region (t v:R) (pt:0<t) :
 improves t v <-> -boundary t < v < boundary t.
Proof.
 split.
 - intros [p [q [bp [bq win]]]]. split.
   + destruct (Rle_dec v (-boundary t)) as [lo|lo]; [|lra].
     destruct (constant_one _ _ pt lo) as [b [_ oc]].
     specialize (win 1 b). destruct (oc p q bp bq). lra.
   + destruct (Rle_dec (boundary t) v) as [hi|hi]; [|lra].
     destruct (constant_zero _ _ pt hi) as [b [_ oc]].
     specialize (win 0 b). destruct (oc p q bp bq). lra.
 - intro hv. destruct (interior_root t v pt hv) as [u [hu eq]].
   destruct (active_channel t v u pt hu eq) as [best ne].
   exact (beats_blind _ _ _ _ best ne).
Qed.

Lemma boundary_bounds (t:R) (pt:0<t): 0<boundary t<4*h.
Proof.
 pose proof (band_bounds t pt) as hb.
 assert (ep:0<ln 3) by (rewrite <-ln_1;apply ln_increasing;lra).
 assert (up:ln 3<2*h).
 { pose proof (ln_increasing 3 (2*2) ltac:(lra) ltac:(lra)) as le.
   rewrite ln_mult in le by lra. unfold h. lra. }
 pose proof (Rmult_lt_0_compat _ _ pt (proj1 hb)).
 pose proof (Rmult_lt_compat_l _ _ _ pt (proj2 hb)) as e.
 replace (t*(h/t)) with h in e by (field;lra).
 unfold boundary. split;lra.
Qed.

Theorem exact_budget (t L:R) (pt:0<t) :
 reachable t L <-> 4*h-boundary t<L.
Proof.
 pose proof (boundary_bounds _ pt) as b. split.
 - intros [v [hv win]]. apply (strict_region t v pt) in win. lra.
 - intro room. destruct (Rle_dec L (4*h)).
   + exists (4*h-L). split;[split;lra|].
     apply (strict_region t _ pt). split;lra.
   + exists 0. split;[split;lra|].
     apply (strict_region t _ pt). split;lra.
Qed.
