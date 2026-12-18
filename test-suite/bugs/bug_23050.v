(* -*- mode: coq; coq-prog-args: ("-allow-rewrite-rules") -*- *)

Symbol f : nat -> nat.
Rewrite Rule f_S := f (S ?n) => ?n.

(* Under the binder [z], the argument of [f] is an evar lifted by one, which
   matches no pattern *)
Goal exists x : nat, let y := x in (fun z : nat => f y) = fun _ => 0.
Proof.
  eexists.
  lazy.
  match goal with |- (fun _ => f ?x) = (fun _ => 0) => is_evar x end.
Abort.
