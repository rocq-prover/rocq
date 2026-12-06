(* -*- coq-prog-args: ("-time") -*- *)

Require Import Corelib.derive.Derive.
Derive x in (eq_refl x = eq_refl 0) as x_ok.
Proof.
reflexivity.
Qed.
