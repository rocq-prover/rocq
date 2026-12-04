(* The key of a local hint must not be rigid on a match on one of its
   variables, which may reduce once it is instantiated. *)
Set Primitive Projections.
Record F := { fobj : nat -> nat }.
Class C (b : bool) (n : nat) := c : True.

Goal forall (f g : F),
  (forall b : bool, C b (match b with true => fobj f 0 | false => fobj g 0 end)) ->
  C true (fobj f 0).
Proof.
intros f g H.
typeclasses eauto.
Qed.
