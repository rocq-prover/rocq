From PFL Require Import A.

Goal foo = 1. Proof. exact bar. Qed.
Goal FM.q = 4. Proof. reflexivity. Qed.
Goal 5 = baz. Proof. reflexivity. Qed.
Module G := F M.
Goal G.q = 4. Proof. reflexivity. Qed.
