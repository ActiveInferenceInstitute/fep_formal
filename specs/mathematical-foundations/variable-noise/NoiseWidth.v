(* Integer proof of the polynomial remainder after clearing denominators.
   x = a/c and y = b/c. The assumptions are a comparison of the first
   free-product branch against the fixed product at a common target.
   These equations do not assume that a channel has rational first ties. *)
From Coq Require Import ZArith.ZArith Lia.
Open Scope Z_scope.

Definition matched a b c := 2*(b-a)*(b+a)*c^2 = b^4.
Definition scaled a b c := 4*(b-a)*c^4 - b^3*c^2.

Theorem narrow a b c :
  0 <= a -> a < b -> b < c -> matched a b c -> b < 2*a.
Proof.
  intros ha hab hbc h. unfold matched in h.
  assert (hp : 0 < b^2*(3*c^2-2*b^2)) by (apply Z.mul_pos_pos; nia).
  assert (hq : 0 < (4*a^2-b^2)*c^2) by nia.
  assert (hs : 0 < 4*a^2-b^2).
  { destruct (Z_lt_ge_dec 0 (4*a^2-b^2)); nia. }
  nia.
Qed.

Theorem balance a b c : matched a b c ->
  2*(b+a)^2*scaled a b c = b^7.
Proof.
  intros h. unfold matched in h. unfold scaled.
  replace (2*(b+a)^2*(4*(b-a)*c^4 - b^3*c^2))
    with (b^7+(4*(b+a)*c^2+b^3)*(2*(b-a)*(b+a)*c^2-b^4)) by ring.
  rewrite h. ring.
Qed.

Theorem fifth_order a b c :
  0 <= a -> a < b -> b < c -> matched a b c ->
  b^5 < 8*scaled a b c /\ 9*scaled a b c < 2*b^5.
Proof.
  intros ha hab hbc h.
  pose proof (narrow a b c ha hab hbc h) as hn.
  pose proof (balance a b c h) as he.
  assert (hp : 0 < b^5) by (apply Z.pow_pos_nonneg; lia).
  assert (hs : 0 < (b+a)^2) by nia.
  split.
  - apply Z.mul_lt_mono_pos_l with (p:=(b+a)^2); try assumption.
    assert (hq : 0 < b^5*(4*b^2-(b+a)^2)) by (apply Z.mul_pos_pos; nia).
    nia.
  - apply Z.mul_lt_mono_pos_l with (p:=(b+a)^2); try assumption.
    assert (hq : 0 < b^5*(4*(b+a)^2-9*b^2)) by (apply Z.mul_pos_pos; nia).
    nia.
Qed.

Print Assumptions narrow.
Print Assumptions balance.
Print Assumptions fifth_order.
