(* A polymorphic obligation only abstracts the part of the context of its
   evar that it uses, and only the universes of its statement and body *)
Set Universe Polymorphism.
Local Obligation Tactic := idtac.

Program Definition f (A : Type) (a : A) (n : nat) (H : n = 0) : {m : nat | m = n} :=
  exist _ n _.
Next Obligation. intros. reflexivity. Qed.

Print f_obligation_1.
Print f.
