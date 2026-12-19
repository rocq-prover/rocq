Require Import Ltac2.Ltac2.
Require Import Ltac2.Bool.

(** Local variables are compiled to positions in the runtime environment.
    Check that every binding construct agrees with the interpreter. *)

Ltac2 check (b : bool) := if b then () else Control.throw Assertion_failure.
Ltac2 chk (m : int) (n : int) := check (Int.equal m n).

(* functions, shadowing and anonymous binders *)
Ltac2 Eval chk ((fun x y => Int.sub x y) 5 3) 2.
Ltac2 Eval chk ((fun x _ y => Int.sub x y) 5 0 3) 2.
Ltac2 Eval chk ((fun _x x => x) 1 2) 2.
Ltac2 Eval chk ((fun x _x => x) 1 2) 1.
Ltac2 Eval chk ((fun x => (fun y => (fun x => Int.sub x y) 10) x) 3) 7.

(* closures capture their environment *)
Ltac2 mk_sub (x : int) := let z := 100 in fun y => Int.sub (Int.add x z) y.
Ltac2 Eval chk (let y := 1 in let f := mk_sub 7 in let x := 50 in f (Int.add x y)) 56.

(* let: the bound terms do not see their siblings *)
Ltac2 Eval chk (let x := 1 in let x := 2 with y := x in Int.add (Int.mul 10 x) y) 21.
Ltac2 Eval chk (let x := 1 in let _ := 5 in let y := 2 in Int.sub x y) -1.
Ltac2 Eval chk (let x := 1 in (); let y := 2 in Int.sub x y) -1.

(* patterns in binders *)
Ltac2 Eval chk (let a := 1 in let (x, y) := (2, 3) in Int.add (Int.mul 100 a) (Int.sub x y)) 99.
Ltac2 Eval chk (let a := 1 in (fun (x, y) b => Int.add (Int.add a b) (Int.sub x y)) (2, 3) 10) 10.

(* let rec, including mutual recursion *)
Ltac2 Eval chk (let k := 3 in
  let rec f n acc := if Int.equal n 0 then acc else f (Int.sub n 1) (Int.add acc k) in
  f 4 0) 12.
Ltac2 Eval check (let t := true in
  let rec even n := if Int.equal n 0 then t else odd (Int.sub n 1)
  with odd n := if Int.equal n 0 then neg t else even (Int.sub n 1) in
  and (even 10) (neg (even 7))).

(* simple matches *)
Ltac2 Eval chk (let a := 1 in let b := 2 in
  match Some (10, 20) with
  | Some p => let (x, y) := p in Int.add (Int.sub y x) (Int.sub b a)
  | None => 0
  end) 11.
Ltac2 Eval chk (let a := 1 in
  match [10; 20] with
  | x :: _ => Int.sub x a
  | [] => a
  end) 9.
Ltac2 Eval chk (let a := 1 in match (5, 3) with (x, y) => Int.add a (Int.sub x y) end) 3.
Ltac2 Eval chk (let a := 1 in match 7 with x => Int.sub x a end) 6.
Ltac2 Eval chk (let a := 1 in let b := 2 in match Some 7 with _ => Int.sub a b end) -1.

(* deep patterns, or-patterns and aliases *)
Ltac2 Type t := [ A (int, int) | B (int, int) | C ].
Ltac2 f (a : int) (v : t option) :=
  let b := 1000 in
  match v with
  | Some (A x y | B y x) as w =>
    let c := match w with Some _ => 1 | None => 0 end in
    Int.add (Int.add (Int.mul 100 x) (Int.mul 10 y)) (Int.add (Int.add a b) c)
  | Some C => a
  | None => b
  end.
Ltac2 Eval chk (f 5 (Some (A 1 2))) 1126.
Ltac2 Eval chk (f 5 (Some (B 1 2))) 1216.
Ltac2 Eval chk (f 5 (Some C)) 5.
Ltac2 Eval chk (f 5 None) 1000.

(* open types *)
Ltac2 Type exn ::= [ E (int, int) ].
Ltac2 g (a : int) (e : exn) :=
  let b := 3 in
  match e with
  | E x y => Int.add (Int.sub x y) (Int.sub a b)
  | Not_found => Int.sub a b
  | _ => Int.sub b a
  end.
Ltac2 Eval chk (g 10 (E 5 1)) 11.
Ltac2 Eval chk (g 10 Not_found) 7.
Ltac2 Eval chk (g 10 Assertion_failure) -7.
Ltac2 h (a : int) (e : exn) := let b := 3 in match e with E x _ => x | e' => match e' with _ => Int.sub a b end end.
Ltac2 Eval chk (h 10 Not_found) 7.

(* records: the fields of [{ e with ... }] are evaluated under a hidden binding *)
Ltac2 Type r := { p : int; q : int; s : int }.
Ltac2 mk (x : int) := { p := x; q := Int.add x 1; s := Int.add x 2 }.
Ltac2 Eval
  let a := 10 in let b := 20 in
  let v := { (mk 1) with q := Int.sub b a } in
  chk (v.(p)) 1; chk (v.(q)) 10; chk (v.(s)) 3.
Ltac2 Eval
  let a := 10 in let b := 20 in let w := mk 1 in
  let v := { w with q := Int.sub b a } in
  chk (v.(p)) 1; chk (v.(q)) 10; chk (v.(s)) 3.

(* notations and abbreviations *)
Ltac2 Notation "sub2" x(tactic(0)) y(tactic(0)) := let z := 0 in Int.add z (Int.sub x y).
Ltac2 Eval chk (let z := 5 in let a := 9 in sub2 a z) 4.
Ltac2 Abbreviation ten := let x := 10 in x.
Ltac2 Eval chk (let x := 1 in let y := 2 in Int.sub ten (Int.sub y x)) 9.

(* quotations *)
Ltac2 Eval
  let a := 1 in
  let c := '(2 + 3) in
  let b := 2 in
  let d := constr:($c + ltac2:(let e := c in chk (Int.sub b a) 1; exact $e)) in
  check (Constr.equal d '(2 + 3 + (2 + 3))).

Ltac2 Eval
  let a := 1 in
  let p := preterm:(0) in
  let b := 2 in
  let c := Constr.pretype (let q := p in let _ := Int.sub a b in preterm:(S $preterm:q)) in
  check (Constr.equal c '1).

Goal True /\ True.
Proof.
  let a := 1 in
  let t := fun () => let b := 2 in chk (Int.sub b a) 1; exact I in
  let b := 5 in
  split > [ ltac1:(ltac2:(let c := 9 in chk (Int.sub c 1) 8; exact I)) | t () ]; chk b 5.
Qed.

(* mutable definitions *)
Ltac2 mutable m (x : int) := Int.sub x 1.
Ltac2 Set m as old := fun x => let y := 10 in Int.sub (old x) y.
Ltac2 Eval chk (let y := 100 in m y) 89.

(** Global definitions are evaluated once. This is sound because they cannot
    hold mutable data. *)
Ltac2 Type mut := { mutable contents : int }.
Fail Ltac2 bad := { contents := 0 }.
Fail Ltac2 bad := (1, "s").
Ltac2 pair := (1, [2; 3]).
Ltac2 Eval chk (let (x, l) := pair in match l with y :: _ => Int.add x y | [] => 0 end) 3.
Ltac2 mutable cst := (1, 2).
Ltac2 Eval chk (let (x, y) := cst in Int.sub x y) -1.
Ltac2 Set cst := (5, 2).
Ltac2 Eval chk (let (x, y) := cst in Int.sub x y) 3.
