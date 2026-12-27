(* Subterm paths on a deep term: a list of 300 numbers, whose
   nodes are at depth up to 300 (and whose numbers are unary, so that the
   term has about 45000 nodes). Each tag carries the offset from the
   enclosing tagged box, so tags stay short at any depth: the tail of the
   list is at <3> and its head at <2>. *)

Fixpoint seq (s n : nat) : list nat :=
  match n with 0 => nil | S n => cons s (seq (S s) n) end.

Definition l := Eval compute in seq 0 300.

Set Printing Depth 1000000.
Set Debug "subterm-paths".
Print l.
Set Debug "-subterm-paths".
