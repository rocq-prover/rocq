Require Import Hexadecimal.

Fixpoint nsucc (n : nat) (d : uint) :=
match n with
| 0 => d
| S n => Little.succ (nsucc n d)
end.

Goal forall d : uint, nsucc 200 d = Nil.
Proof.
intros d; cbv [nsucc].
Timeout 10 simpl.
Abort.

Module Mutual.

Inductive expr := Var (n : nat) | App (l : exprs)
with exprs := Enil | Econs (e : expr) (l : exprs).

Fixpoint lift (p : nat) (e : expr) {struct e} : expr :=
match e with
| Var n => Var (p + n)
| App l => App (lifts p l)
end
with lifts (p : nat) (l : exprs) {struct l} : exprs :=
match l with
| Enil => Enil
| Econs e l => Econs (lift p e) (lifts p l)
end.

Definition lifts0 l := lifts 0 l.

Fixpoint length (l : exprs) : nat :=
match l with
| Enil => 0
| Econs _ l => S (length l)
end.

Goal forall e l, length (lifts0 (Econs e l)) = S (length (lifts0 l)).
Proof.
intros e l; simpl.
match goal with |- S _ = S _ => reflexivity end.
Qed.

End Mutual.
