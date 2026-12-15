Record foo := { bar : list nat }.
Scheme Equality for foo.
Check foo_eq_dec : forall x y : foo, {x = y} + {x <> y}.

Inductive baz (A : Type) := B0 | B1 (_ : list (option A)) (_ : option (list nat)) (_ : baz A) (_ : prod A bool).
Scheme Equality for baz.

Record qux := { q1 : foo; q2 : list (baz nat) }.
Scheme Equality for qux.
Check qux_eq_dec : forall x y : qux, {x = y} + {x <> y}.

Set Primitive Projections.
Record prim := { r1 : list bool; r2 : option nat }.
Scheme Equality for prim.
Check prim_eq_dec : forall x y : prim, {x = y} + {x <> y}.
