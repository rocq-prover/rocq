(* A term reached through a transparent head may be convertible by eta to a
   constructor of a record with eta, so dnets must not tell them apart. *)

Set Primitive Projections.
Record R := { ra : nat; rb : nat }.
Inductive W : R -> Prop := .
Definition idr (r : R) := r.
Definition swp (r : R) := {| ra := rb r; rb := ra r |}.
Axiom hm : forall a b, W {| ra := a; rb := b |}.

Create HintDb tt discriminated.
Hint Constants Transparent : tt.
Hint Projections Transparent : tt.
Hint Variables Transparent : tt.
Hint Resolve hm : tt.

Goal forall x : R, W (idr x).
Proof.
intros x.
Succeed solve [eauto with tt nocore].
Succeed solve [auto with tt nocore].
Abort.

Goal forall x : R, W (idr (idr x)).
Proof.
intros x.
Succeed solve [eauto with tt nocore].
Abort.

Goal forall x : R, W (swp x).
Proof.
intros x.
Succeed solve [eauto with tt nocore].
Abort.

Class Wc (r : R) := {}.

Section S.
Variable x0 : R.
#[local] Instance hm' : Wc {| ra := ra x0; rb := rb x0 |} := {}.
Goal Wc (idr x0).
Proof. typeclasses eauto. Qed.
End S.
