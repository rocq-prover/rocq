(* -*- coq-prog-args: ("-noinit"); -*- *)

(* After a module implementing an aliased inductive is sealed by a
   module type that declares the inductive without aliasing,
   registering the exported inductive records its unaliased name
   (M.N.bool). rocqchk must match that registration against the
   module type's unaliased declaration rather than the body's. *)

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
End M.

Register M.N.bool as kernel.ind_bool.
Primitive int := #int63_type.
Primitive eqb := #int63_eq.
