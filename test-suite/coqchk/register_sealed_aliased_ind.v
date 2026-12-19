(* -*- coq-prog-args: ("-noinit"); -*- *)

(* A sealed module registers an aliased inductive inside its body and
   declares a primitive operator using it. The module type declares
   the inductive without aliasing, so rocqchk must match the
   registration against the body's aliased declaration rather than
   the module type's. *)

Module Other.
  Inductive bool : Set := true | false.
End Other.

Module Type S.
  Inductive bool : Set := true | false.
End S.

Module Type T.
  Declare Module N : S.
End T.

Module M : T.
  Module N := Other.
  Register N.bool as kernel.ind_bool.
  Primitive int := #int63_type.
  Primitive eqb := #int63_eq.
End M.
