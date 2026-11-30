(* auto, eauto and trivial convert closed terms with full transparency, so
   their hint lookups must not tell apart a transparent constant and one that
   is only opaque in the database. *)

Inductive V : nat -> Prop := .
Inductive Wp : nat * nat -> Prop := .
Definition f (x : nat) := S x.
Definition k (x : nat) := f x.
Definition c := S 0.

Axiom h_f0 : V (f 0).
Axiom h_c : V c.
Axiom hp : Wp (c, 1).

Create HintDb tt discriminated.
Hint Constants Opaque : tt.
Hint Transparent f k : tt.
Hint Resolve h_f0 : tt.

Goal V c.
Succeed solve [auto with tt nocore].
Succeed solve [eauto with tt nocore].
Succeed solve [trivial with tt nocore].
Abort.

Create HintDb tb discriminated.
Hint Constants Opaque : tb.
Hint Transparent f k : tb.
Hint Resolve h_c hp : tb.

Goal V (f 0).
Succeed solve [auto with tb nocore].
Succeed solve [eauto with tb nocore].
Succeed solve [trivial with tb nocore].
Abort.

Goal V (k 0).
Succeed solve [auto with tb nocore].
Abort.

Goal Wp (f 0, 1).
Succeed solve [auto with tb nocore].
Abort.
