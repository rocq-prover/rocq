(* a comment added at the top *)

Definition foo := 1.

(* another one, in the
   middle of the file *)
Lemma bar : foo = 1.
Proof.
  (* proof layout changed *)
  reflexivity.
Qed.


Module Type T. Parameter p : nat. End T.

Module F (X : T).
  (* inside a functor *)
  Definition q := X.p + foo.
End F.

Module M <: T. Definition p := 3. End M.
Module FM := F M.
Definition baz := 2 + 3. (* trailing *)
