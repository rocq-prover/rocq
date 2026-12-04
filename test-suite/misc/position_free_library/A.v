Definition foo := 1.
Lemma bar : foo = 1.
Proof. reflexivity. Qed.

Module Type T. Parameter p : nat. End T.

Module F (X : T).
  Definition q := X.p + foo.
End F.

Module M <: T. Definition p := 3. End M.
Module FM := F M.

Definition baz := 2 + 3.
