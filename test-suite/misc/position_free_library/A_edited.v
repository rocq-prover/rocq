(* a comment added at the top *)

Definition foo := 1.

(* inductives *)
Inductive ind :=
  | Ind1
  | Ind2 (n : nat).
Record rec := { fld : nat }.

(* another one, in the
   middle of the file *)
Lemma bar : foo = 1.
Proof.
  (* proof layout changed *)
  reflexivity.
Qed.

Notation "x +++ y" := (x + y)
  (at level 50).
(* abbreviation *)
Abbreviation twice x := (x + x).

Module Type T. Parameter p : nat. End T.

Module F (X : T).
  (* inside a functor *)
  Definition q := X.p + foo.
  Notation "## x" := (S x) (at level 20).
End F.

Module M <: T. Definition p := 3. End M.
Module FM := F M.
Definition baz := 2 +++ 3. (* trailing *)
