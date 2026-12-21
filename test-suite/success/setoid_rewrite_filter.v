Require Import Corelib.Setoids.Setoid Corelib.Classes.Morphisms.

Axiom T : Type.
Axiom R : T -> T -> Prop.
Axiom R_equiv : Equivalence R.
Axiom f : T -> T -> T.
Axiom f_proper : Proper (R ==> R ==> R) f.
Axiom P : T -> Prop.
Axiom P_proper : Proper (R ==> iff) P.
Axiom Q : Prop -> Prop.
Axiom Q_proper : Proper (iff ==> iff) Q.
Existing Instances R_equiv f_proper P_proper Q_proper.
Axioms x y : T.
Axiom H : R (f x x) y.

Goal R (f (f y (f x x)) (f x x)) (f x (f x x)).
Proof.
  rewrite H.
  match goal with [ |- R (f (f y y) y) (f x y) ] => idtac end.
Abort.

Goal R (f (f y (f x x)) (f x x)) (f x (f x x)).
Proof.
  rewrite H at 2.
  match goal with [ |- R (f (f y (f x x)) y) (f x (f x x)) ] => idtac end.
Abort.

Goal Q (R (f x x) y -> P (f x x)) /\ P (f x x).
Proof.
  rewrite H.
  match goal with [ |- Q (R y y -> P y) /\ P y ] => idtac end.
Abort.

Axioms A B C : Prop.
Axiom HA : A <-> C.

Goal Q (A -> B) /\ A.
Proof.
  rewrite HA.
  match goal with [ |- Q (C -> B) /\ C ] => idtac end.
Abort.
