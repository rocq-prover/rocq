Inductive E : nat -> nat -> Type := one : forall n, E n n | var : E 0 1.

Inductive U := uone | uvar.

Inductive eval : forall n m, U -> E n m -> Prop :=
| ev_one : forall n, eval n n uone (one n)
| ev_var : eval 0 1 uvar var.

Lemma l n m z : eval n m uone z -> n = m.
Proof.
inversion 1.
reflexivity. (* Used to be left untouched as n = m *)
Qed.
