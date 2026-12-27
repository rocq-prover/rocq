(* The cases of subterm_paths_test.ml: each constant t_* is printed, and
   the subterm at the path of each tagged box must print as the text of
   the box. *)

Require Import Corelib.Strings.PrimString.
From Corelib Require ssreflect ssrbool.

Definition f (a b : nat) := a + b.
Definition idn {A : Type} (n : nat) := n.

(* applications: head 0, arguments from 1 *)
Definition t_app := fun n : nat => f n 0.
Definition t_app_head_fun := fun n : nat => (fun x : nat => x) n.
Definition t_app_head_match := fun (b : bool) (n : nat) => (if b then f else Nat.add) n n.
Definition t_app_flattened := fun n : nat => id f n 0.
(* an implicit argument is skipped: n at 2, below the root *)
Definition t_implicit := @idn bool 3.

(* notations: the head has no box *)
Definition t_infix := fun a b c : nat => a + b * c.
Definition t_prefix := forall P : Prop, ~ P.
Module Mixfix.
Notation "'IF' c 'THEN' a 'ELSE' b" := (if c then a else b) (at level 10, b at level 200).
End Mixfix.
Import Mixfix.
Definition t_mixfix := fun (b : bool) (n : nat) => IF b THEN n ELSE 0.
Definition t_scope := fun l : list nat => (0 :: l)%list.
Definition t_numbers := (3, 1000).
Definition t_string := "ab"%pstring.
Notation "[ x ; .. ; y ]" := (cons x .. (cons y nil) ..).
Definition t_list := fun a b : nat => [a; b].

(* binders: name 0, type 1, body 2 *)
Definition t_forall := forall n : nat, n = n.
Definition t_fun := fun n : nat => n.
Definition t_arrow := forall A B : Prop, A -> B.
Definition t_grouped := forall (a b : nat), a = b.
Definition t_nested := forall (A : Type) (x : A), (forall y : A, y = x) -> x = x.
Definition t_exists := exists x y : nat, x = y.
Definition t_sig := {n : nat | n = 0}.
Definition t_shadowed := forall x : nat, (forall x : nat, x = x) -> forall y, (fun x => x + y) x = x.

(* let: name 0, type 1, value 2, body 3 *)
Definition t_let := fun n : nat => let m := n + 1 in m * m.
Definition t_let_typed := fun n : nat => let m : nat := n in m.
Definition t_letpair := fun p : nat * nat => let '(a, b) := p in a + b.

(* match: scrutinee 0, return clause 1, branches from 2 *)
Definition t_match := fun n : nat => match n with 0 => true | S k => Nat.eqb k n end.
Definition t_match_pair := fun p : nat * bool => match p with (x, y) => if y then x else 0 end.
Definition t_match_nested := fun n : nat => match n with 0 => 1 | S (S k) => k | S _ => 2 end.
Definition t_match_in := fun (a b : nat) (e : a = b) =>
  match e in _ = y return y = a with eq_refl => eq_refl end.
Definition t_match_as := fun b : bool =>
  match b as c return (if c then nat else bool) with true => 0 | false => true end.
Definition t_if := fun b : bool => if b then 0 else 1.

(* casts: type 0, term 1 *)
Definition t_cast := fun n : nat => (n : nat).

(* coercions *)
Record box := Box { unbox :> nat }.
Definition t_coercion := fun b : box => b + 0.

(* records and projections *)
Record pt := Pt { px : nat; py : nat }.
Definition t_proj := fun p : pt => px p + py (Pt 1 2).
Set Primitive Projections.
Record ppt := PPt { qx : nat; qy : nat }.
Unset Primitive Projections.
Definition t_primproj := fun p : ppt => qx p + qy p.

(* sorts *)
Definition t_sorts := (Prop, Set, Type).

(* ssreflect patterns *)
Module Ssr.
Export ssreflect ssrbool.
Definition t_ssr_letpair := fun z : nat * nat => 1 + let: (x, y) := z in x + y.
Definition t_ssr_nested := fun z : nat * (nat * nat) => 1 + let: (x, (y, w)) := z in x + y + w.
Definition t_ssr_exist := fun (P : nat -> Prop) (s : {n : nat | P n}) => 1 + let: exist _ x h := s in x.
Definition t_ifis := fun o : option nat => if o is Some n then n else 0.
Definition t_ssr_and := forall A B C : Prop, [/\ A, B & C] -> A.
End Ssr.
Import Ssr.

(* a deep term: boxes down to depth 300 *)
Fixpoint seq (s n : nat) : list nat :=
  match n with 0 => nil | S n => cons s (seq (S s) n) end.
Definition t_deep := Eval compute in seq 0 300.
