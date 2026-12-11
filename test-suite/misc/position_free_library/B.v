From PFL Require Import A.

Goal foo = 1. Proof. exact bar. Qed.
Goal FM.q = 4. Proof. reflexivity. Qed.
Goal 5 = baz. Proof. reflexivity. Qed.
Module G := F M.
Goal G.q = 4. Proof. reflexivity. Qed.
Import G.
Goal ## 0 = 1. Proof. reflexivity. Qed.
Goal twice 1 = 2. Proof. reflexivity. Qed.
Goal 5 = 2 +++ 3. Proof. reflexivity. Qed.
