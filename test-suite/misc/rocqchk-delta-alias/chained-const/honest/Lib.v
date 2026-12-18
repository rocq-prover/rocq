(* The forged copy of this library makes X.d an alias of Z.d, itself an alias
   of Y.d. ref_y names Z.d for forge.ml, not the canonical name Y.d. *)

Unset Elimination Schemes.

Inductive bool : Set := true | false.

Module Y.
  Definition d : bool := true.
End Y.

Module Z := Y.

Module X.
  Definition d : bool := true.
End X.

Definition ref_y : bool := Z.d.
