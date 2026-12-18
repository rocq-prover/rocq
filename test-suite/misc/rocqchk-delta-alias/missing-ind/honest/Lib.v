(* The forged copy of this library makes X.I an alias of Y.I, declared after X,
   so that Y.I is not yet in the environment when X.I is checked. ref_y names
   Y.I for forge.ml. *)

Unset Elimination Schemes.

Module X.
  Inductive I : Prop := .
End X.

Module Y.
  Inductive I : Prop := .
End Y.

Definition ref_y : Prop := Y.I.
