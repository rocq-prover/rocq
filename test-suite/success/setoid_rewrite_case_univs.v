Require Import Setoid Morphisms.

Set Universe Polymorphism.
Inductive peq {A : Type} (x : A) : A -> Prop := prefl : peq x x.
Definition pf_equal {A B : Type} (f : A -> B) (x y : A) (e : peq x y) : peq (f x) (f y) :=
  match e in peq _ z return peq (f x) (f z) with prefl _ => prefl (f x) end.
Unset Universe Polymorphism.
Register peq as core.eq.type.
Register prefl as core.eq.refl.
Register pf_equal as core.eq.congr.

Universe t.
Axiom T : Type@{t}.
Axioms a b : T.
Axiom S : relation T.
Polymorphic Axiom ab@{v | v < t} : S a b.
#[export] Polymorphic Declare Instance S_sub : subrelation S (@peq T).
Axiom P : T -> Prop.
#[export] Polymorphic Declare Instance P_proper : Proper (peq ==> Basics.flip Basics.impl) P.

Goal forall c : bool, P (match c with true => a | false => b end).
Proof.
intros c.
setoid_rewrite ab.
match goal with |- P (match c with true => b | false => b end) => idtac end.
Abort.
