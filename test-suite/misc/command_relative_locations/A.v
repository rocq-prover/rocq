Definition a := 1.
Lemma a_one : a = 1.
Proof. reflexivity. Qed.
Notation "x +++ y" := (x + y) (at level 50).
Ltac solve_it := reflexivity.
Inductive color := Red | Green.
Module M.
  Definition c := Red.
End M.
#[export] Hint Resolve a_one : core.
Definition b := a +++ a.
Lemma b_two : b = 2.
Proof. solve_it. Qed.
From Ltac2 Require Import Ltac2.
Ltac2 twice (n : int) := Int.add n n.
