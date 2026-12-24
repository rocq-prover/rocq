(* The same declarations as A.v, with comments, blank lines and
   indentation added between the commands. *)
Definition a := 1.
Lemma a_one : a = 1.
Proof. reflexivity. Qed.


(* a comment before a later declaration *)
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
From Ltac2 Require Import Ltac2.   (* comment *)
Ltac2 twice (n : int) := Int.add n n.
