(* -*- coq-prog-args: ("-noinit"); -*- *)

(* Registering an aliased inductive declared in the same library records
   its canonical name (M.bool) rather than its user name (N.bool).
   rocqchk must put that canonical name into the environment so later
   primitive operators that mention bool typecheck as in coqc. *)

Module M.
  Inductive bool : Set := true | false.
End M.

Module N := M.

Register N.bool as kernel.ind_bool.

Primitive int := #int63_type.
Primitive eqb := #int63_eq.
