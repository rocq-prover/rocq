(* The forged copy of this library makes X.I an alias of Z.I, itself an alias
   of Y.I. ref_y names Z.I for forge.ml, not the canonical name Y.I. *)

Unset Elimination Schemes.

Module Y.
  Inductive I : Prop := .
End Y.

Module Z := Y.

Module X.
  Inductive I : Prop := .
End X.

Definition ref_y : Prop := Z.I.
