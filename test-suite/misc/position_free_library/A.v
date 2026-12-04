Definition foo := 1.
Inductive ind := Ind1 | Ind2 (n : nat).
Record rec := { fld : nat }.
Lemma bar : foo = 1.
Proof. reflexivity. Qed.

Notation "x +++ y" := (x + y) (at level 50).
Abbreviation twice x := (x + x).

Module Type T. Parameter p : nat. End T.

Module F (X : T).
  Definition q := X.p + foo.
  Notation "## x" := (S x) (at level 20).
End F.

Module M <: T. Definition p := 3. End M.
Module FM := F M.

Definition baz := 2 +++ 3.
