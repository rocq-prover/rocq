(* Nested notations containing ltac:() used to be interpreted in exponential time *)

Axiom bind : nat -> nat -> nat.

Notation "'M' x" := (match (fun x : Set => x) return nat with x => ltac:(exact 0) end)
  (at level 10, only parsing).
Notation "'B' x ; c" := (bind (M x) c) (at level 10, x ident, c at level 200, only parsing).

Timeout 10 Definition test :=
  B x; B x; B x; B x; B x; B x; B x; B x; B x; B x;
  B x; B x; B x; B x; B x; B x; B x; B x; B x; B x;
  B x; B x; B x; B x; B x; B x; B x; B x; B x; B x; 0.
