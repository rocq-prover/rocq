(* The forged copy of this library makes X.d an alias of Y.d, declared after X,
   so that Y.d is not yet in the environment when X.d is checked. ref_y names
   Y.d for forge.ml. *)

Unset Elimination Schemes.

Inductive bool : Set := true | false.

Module X.
  Definition d : bool := true.
End X.

Module Y.
  Definition d : bool := true.
End Y.

Definition ref_y : bool := Y.d.
