(* Three forged copies change the block of J. In the case inductive, the
   block has the label I, its type is named I, and its automaton has the
   name of I where it had its own: a second use of a label among the
   constants, inductive types and constructors. The environment then keeps
   the last block labelled I, which has no constructor, after proof was
   checked against the first. In the case typename, the type is named K,
   and in the case no-type, the block has no type: its label, J, is then
   not the name of its first type. *)

Unset Elimination Schemes.

Inductive I : Prop := i.

Definition proof : I := i.

Inductive J : Prop := .
