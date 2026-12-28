(* Functor application can produce an unguarded fixpoint when a definition
   of the parameter's module type is implemented by a convertible one. *)

Module Type S.
  Definition K (g : nat -> nat) (m : nat) : nat := g m.
End S.

Module F (X : S).
  Fixpoint f (n : nat) : nat := match n with O => 0 | S m => X.K f m end.
End F.

Module M.
  Definition K (g : nat -> nat) (m : nat) : nat := (fun _ : nat => g m) (g (S m)).
End M.

Fail Module A := F M.

(* The same function written directly is rejected. *)
Fail Fixpoint f (n : nat) : nat := match n with O => 0 | S m => M.K f m end.

(* Positive control: the implementation is syntactically the definition of
   the module type, so the application is accepted. *)
Module M_same.
  Definition K (g : nat -> nat) (m : nat) : nat := g m.
End M_same.

Module B := F M_same.
Check B.f : nat -> nat.
Eval cbv in B.f 3.

(* Positive control: the implementation differs syntactically, but the
   substituted fixpoint is still guarded. *)
Module M_good.
  Definition K (g : nat -> nat) (m : nat) : nat := (fun _ : nat => g m) 0.
End M_good.

Module C := F M_good.
Check C.f : nat -> nat.
Eval cbv in C.f 3.

(* Include of a functor application. *)
Module D.
  Fail Include F M.
End D.

Module E.
  Include F M_good.
End E.
Check E.f : nat -> nat.

(* Nested module and partial application of a higher-order functor. *)
Module G (X : S).
  Module Sub.
    Fixpoint f (n : nat) : nat := match n with O => 0 | S m => X.K f m end.
  End Sub.
End G.

Fail Module H := G M.
Module I := G M_good.
Check I.Sub.f : nat -> nat.

Module HO (X : S) (Y : S).
  Fixpoint f (n : nat) : nat := match n with O => 0 | S m => Y.K (X.K f) m end.
End HO.

Fail Module J := HO M_same M.
Module K := HO M_same M_good.
Check K.f : nat -> nat.
Module L := HO M_same.
Fail Module L' := L M.
