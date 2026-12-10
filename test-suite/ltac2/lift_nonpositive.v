Require Import Ltac2.Ltac2.
Import Constr.Unsafe.

(* Lifting shifts every index found at the root of a term, including those
   which are not positive: plugins lift by a negative amount and back. *)

Ltac2 rel (n : int) : constr := make (Rel n).

Ltac2 check (c : constr) (d : constr) :=
  if Constr.equal c d then () else Control.throw (Invalid_argument None).

Ltac2 Eval
  let m1 := Int.neg 1 in
  let t := liftn m1 1 (rel 1) in
  check t (rel 0);
  let t := liftn m1 1 t in
  check t (rel m1);
  check (liftn 2 1 t) (rel 1).

Ltac2 Eval
  let m2 := Int.neg 2 in
  let t := make (App (rel 1) [| rel 2; rel 5 |]) in
  let u := liftn m2 1 t in
  check u (make (App (rel (Int.neg 1)) [| rel 0; rel 3 |]));
  check (liftn 2 1 u) t.

(* Under a binder only the indices above the binder are shifted. *)
Ltac2 Eval
  let b := Constr.Binder.make None 'nat in
  let t := make (Lambda b (make (App (rel 0) [| rel 1; rel 2 |]))) in
  check (liftn 1 1 t) (make (Lambda b (make (App (rel 0) [| rel 1; rel 3 |])))).

(* With a threshold above 1 an index which is not positive stays put. *)
Ltac2 Eval check (liftn 3 2 (rel 0)) (rel 0).
