(* -*- coq-prog-args: ("-noinit"); -*- *)

(* A sealed module registers a primitive type and defines a term whose
   subtyping check against the signature reduces primitive operations.
   rocqchk must put the module body's registrations in force during
   subtyping, matching coqc's Safe_typing.end_module. *)

Inductive bool : Set := true | false.
Register bool as kernel.ind_bool.

Module Type IT.
  Parameter int : Set.
  Definition b : bool := true.
End IT.

Module MI : IT.
  Primitive int := #int63_type.
  Primitive add := #int63_add.
  Primitive eqb := #int63_eq.
  Primitive max_len := #array_max_length.
  Definition b : bool := eqb (add max_len max_len) (add max_len max_len).
End MI.
