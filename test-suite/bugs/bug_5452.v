(* -*- coq-prog-args: ("-async-proofs-tac-j" "2"); -*- *)

Lemma a1 : True.
Proof. par: abstract (abstract exact I). Qed.

Lemma a2 : True /\ True.
Proof. split. par: abstract (abstract exact I). Qed.

Lemma a3 : True /\ True.
Proof. split. par: (abstract exact I). Qed.

Lemma a4 : True /\ True /\ True.
Proof. split; [abstract exact I|]. split. par: (abstract exact I). Qed.

#[universes(polymorphic)] Lemma a5@{u} : forall A : Type@{u}, A -> A * A.
Proof. intros A x. split. par: (abstract exact x). Qed.
