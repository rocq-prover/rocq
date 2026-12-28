From Ltac2 Require Import Ltac2.
From Ltac2 Require Import Ltac1CompatNotations.

(* transitivity *)
Goal forall (a b c1 c2 : nat), a = b -> b = c1 -> b = c2 -> a = c1 /\ a = c2.
Proof.
  intros a b c1 c2 H1 H2 H3.
  split; transitivity b.
  all: assumption.
Qed.

(* pattern *)
Goal forall a : nat, a + 0 = a + 0 /\ a + 0 = a + 0.
Proof.
  intros a.
  split; pattern a.
  all: reflexivity.
Qed.

(* unify *)
Goal forall a : nat, a = a /\ a = a.
Proof.
  intros a.
  split; unify a a.
  all: reflexivity.
Qed.

(* congruence *)
Goal forall (a b : nat), a = b -> b = a /\ b = a.
Proof.
  intros a b H.
  split; congruence with H.
Qed.

(* simple congruence *)
Goal forall (a b : nat), a = b -> b = a /\ b = a.
Proof.
  intros a b H.
  split; simple congruence with H.
Qed.

(* set *)
Goal forall a : nat, a = a /\ a = a.
Proof.
  intros a.
  split; set (x := a).
  all: reflexivity.
Qed.

(* eset *)
Goal forall a : nat, a = a /\ a = a.
Proof.
  intros a.
  split; eset (x := a).
  all: reflexivity.
Qed.

(* remember *)
Goal forall a : nat, a = a /\ a = a.
Proof.
  intros a.
  split; remember a as x.
  all: reflexivity.
Qed.

(* eremember *)
Goal forall a : nat, a = a /\ a = a.
Proof.
  intros a.
  split; eremember a as x.
  all: reflexivity.
Qed.

(* simpl *)
Goal forall a : nat, id a = a /\ id a = a.
Proof.
  intros a.
  split; simpl id.
  all: reflexivity.
Qed.

(* vm_compute *)
Goal forall a : nat, id a = a /\ id a = a.
Proof.
  intros a.
  split; vm_compute id.
  all: reflexivity.
Qed.

(* native_compute *)
Goal forall a : nat, id a = a /\ id a = a.
Proof.
  intros a.
  split; native_compute id.
  all: reflexivity.
Qed.

(* change *)
Goal forall a : nat, id a = a /\ id a = a.
Proof.
  intros a.
  split; change (id ?x = ?x) with ($x = $x).
  all: reflexivity.
Qed.
