(* Guard checking must inspect the prefix of a fixpoint body up to and
   including the structural argument, even when weak-head reduction erases
   parts of it (local definitions, discarded beta-arguments). See #22637. *)

(* Case 1: original 9.3.0 regression, unused local definition in a nested fixpoint *)
Definition outer_bad_let : nat -> nat.
Proof.
  fix outer 1.
  intro n.
  destruct n as [|p].
  - exact O.
  - refine ((_ : nat -> nat -> nat) p p).
    fix inner 2.
    pose (dead := inner O (S O)).
    intros a m.
    destruct m as [|k].
    + exact (outer a).
    + exact (inner a k).
Fail Defined.
Abort.

(* Case 2: unused local definition before the structural argument *)
Fail Fixpoint issue : unit -> unit :=
  let a := issue tt in fun u => tt.

Definition issue_proof : unit -> unit.
Proof.
  fix F 1.
  pose (a := F tt).
  exact (fun u => tt).
Fail Defined.
Abort.

(* Case 3: beta-redex discarding a recursive call before the structural argument *)
Fail Fixpoint f : nat -> nat := (fun _ n => O) (f O).

Definition f_proof : nat -> nat.
Proof.
  fix f 1.
  exact ((fun _ n => O) (f O)).
Fail Defined.
Abort.

(* Recursive call discarded by projection or by an applied match *)
Definition proj_discard : nat -> nat.
Proof.
  fix f 1.
  exact (fst ((fun n => O), f O)).
Fail Defined.
Abort.

Definition match_discard : nat -> nat.
Proof.
  fix f 1.
  exact ((match O with O => fun _ n => O | S _ => fun _ n => O end) (f O)).
Fail Defined.
Abort.

(* Nested fixpoint whose prefix discards a call to the outer fixpoint *)
Definition nested_discard : nat -> nat.
Proof.
  fix outer 1.
  intro n.
  refine (match n with O => O | S p => (_ : nat -> nat) p end).
  fix inner 1.
  exact ((fun (_ : nat) (m : nat) => match m with O => O | S k => inner k end) (outer n)).
Fail Defined.
Abort.

Definition nested_dead_let : nat -> nat.
Proof.
  fix outer 1.
  intro n.
  refine (match n with O => O | S p => (_ : nat -> nat) p end).
  fix inner 1.
  pose (dead := outer n).
  intro m.
  destruct m as [|k].
  + exact O.
  + exact (inner k).
Fail Defined.
Abort.

(* Control: recursive call after the structural argument is rejected *)
Fail Fixpoint h (n : nat) : nat := (fun _ => O) (h O).

(* Positive controls: the erased prefix holds no evaluated recursive call *)
Fixpoint ok_let_lambda (n : nat) : nat := let a := fun x => ok_let_lambda x in O.
Fixpoint ok_beta_lambda (n : nat) : nat := (fun _ => O) (fun x => ok_beta_lambda x).

(* Positive controls: structural lambda reached through a let, a beta-redex or a match *)
Definition ok_let_lambda_prefix : nat -> nat.
Proof.
  fix f 1.
  pose (g := fun n : nat => match n with O => O | S k => f k end).
  exact g.
Defined.

Definition ok_beta_prefix : nat -> nat.
Proof.
  fix f 1.
  exact ((fun g : nat -> nat => g) (fun n => match n with O => O | S k => f k end)).
Defined.

Definition ok_match_prefix : nat -> nat.
Proof.
  fix f 1.
  exact (match O with
         | O => fun n => match n with O => O | S k => f k end
         | S _ => fun n => f n
         end).
Defined.

Definition ok_uniform (a : nat) : nat -> nat :=
  fix f (n : nat) : nat :=
    match n with O => O | S k => (fun _ : nat => f k) a end.
