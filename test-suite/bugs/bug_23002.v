Lemma example1 : (ltac:(transparent_abstract exact True) : Prop).
Proof. exact I. Qed.

Lemma example2 : (ltac:(abstract exact True) : Prop) -> True.
Proof. intros. exact I. Qed.
