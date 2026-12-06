Fixpoint sum (f : nat -> nat) (n : nat) : nat :=
  match n with
  | 0 => f 0
  | S m => sum f m + f (S m)
  end.

Axiom sum_plus : forall f g n, sum (fun l => f l + g l) n = sum f n + sum g n.

Goal forall n, sum (fun k => k * k + (k + 1)) n = 0.
Proof.
intros n.
rewrite (sum_plus (fun k => k * k) (fun k => k + 1) n).
Abort.

Goal forall n, sum (fun k => k * k + (k + 1)) n = 0 -> False.
Proof.
intros n H.
rewrite (sum_plus (fun k => k * k) (fun k => k + 1) n) in H.
Abort.
