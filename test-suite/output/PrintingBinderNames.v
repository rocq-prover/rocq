(* Named binders are hidden by default. *)
Axiom demo : forall (n : nat) (H : n = n), True.
Definition named (n : nat) (H : n = n) : True := I.
About demo.
Print named.

Set Printing Unused Binder Names.
About demo.
Print named.
Check forall (n : nat) (_ : n = n), True.
Check fun (_ : nat) => 0.
Check forall (n : nat) (H : n = n), forall (n : nat), n = n.

Unset Printing Unused Binder Names.
About demo.
