(* Each printed subterm is tagged with its offset from the enclosing
   tagged box; with Set Debug "subterm-paths" the terminal shows the tags
   as <o>...</o>, <> being the whole term.
   The immediate subterms: an application has its head at 0 and its
   arguments from 1; a product or an abstraction its name at 0, its type at
   1, its body at 2; a let-in its name at 0, its type at 1, its value at 2,
   its body at 3; a match its scrutinee at 0, its return clause at 1, its
   branches from 2 (a branch is the abstraction over the arguments of its
   constructor); a cast its type at 0, its term at 1. *)

Require Import Corelib.Strings.PrimString.
From Corelib Require ssreflect ssrbool.

Definition f (a b : nat) := a + b.
Definition idn {A : Type} (n : nat) := n.

(* ---- the debug flag off (the default): no tag shown ---- *)
Check (fun n : nat => f n 0).

Set Debug "subterm-paths".

(* ---- applications ---- *)
(* head 0, arguments 1, 2 *)
Check (fun n : nat => f n 0).
(* a head that is itself a term: an abstraction, a match *)
Check (fun n : nat => (fun x : nat => x) n).
Check (fun (b : bool) (n : nat) => (if b then f else Nat.add) n n).
(* an application whose head is an application is one application (the
   head is id, f is its argument 2) *)
Check (fun n : nat => id f n 0).
(* an implicit argument is not printed (idn's A at 1, n at 2) *)
Check (@idn bool 3).
(* with Printing Implicit, @f and the implicit argument are printed *)
Set Printing Implicit.
Check (@idn bool 3).
Unset Printing Implicit.

(* ---- notations: a notation is the node of its head application, its
   arguments have their own paths; the head has no text ---- *)
(* infix (Nat.add at 0, its arguments 1 and 2) *)
Check (fun a b c : nat => a + b * c).
(* prefix *)
Check (forall P : Prop, ~ P).
(* mixfix *)
Module Mixfix.
Notation "'IF' c 'THEN' a 'ELSE' b" := (if c then a else b) (at level 10, b at level 200).
Check (fun (b : bool) (n : nat) => IF b THEN n ELSE 0).
End Mixfix.
(* scopes: the delimiter belongs to the node it is put on *)
Check (fun l : list nat => (0 :: l)%list).
(* numbers: one node, its digits are not subterms *)
Check (3, 1000).
(* strings *)
Check ("ab"%pstring).
(* lists *)
Notation "[ x ; .. ; y ]" := (cons x .. (cons y nil) ..).
Check (fun a b : nat => [a; b]).

(* ---- binders: name 0, type 1, body 2 ---- *)
Check (forall n : nat, n = n).
Check (fun n : nat => n).
(* an arrow: a product whose name is not printed *)
Check (forall A B : Prop, A -> B).
(* grouped binders: a at 0, its type (printed once) at 1, b at 2.0 *)
Check (forall (a b : nat), a = b).
(* dependent and non-dependent, nested *)
Check (forall (A : Type) (x : A), (forall y : A, y = x) -> x = x).
(* binder notations: exists, sig *)
Check (exists x y : nat, x = y).
Check ({n : nat | n = 0}).

(* ---- let: name 0, type 1, value 2, body 3 ---- *)
Check (fun n : nat => let m := n + 1 in m * m).
Check (fun n : nat => let m : nat := n in m).
(* a let with a pattern: a match with one branch *)
Check (fun p : nat * nat => let '(a, b) := p in a + b).

(* ---- match: scrutinee 0, return clause 1, branches from 2; a pattern
   variable is the name (0) of the abstraction of its branch ---- *)
(* branches with no name and one name *)
Check (fun n : nat => match n with 0 => true | S k => Nat.eqb k n end).
(* a branch with two names *)
Check (fun p : nat * bool => match p with (x, y) => if y then x else 0 end).
(* nested patterns and _ *)
Check (fun n : nat => match n with 0 => 1 | S (S k) => k | S _ => 2 end).
(* a return clause (as ... in ... return ...) *)
Check (fun (a b : nat) (e : a = b) => match e in _ = y return y = a with eq_refl => eq_refl end).
(* a return clause with as (the return clause at 1 is the abstraction over
   the term matched, its body at 1.2) *)
Check (fun b : bool => match b as c return (if c then nat else bool) with true => 0 | false => true end).
(* if then else: a match with two branches *)
Check (fun b : bool => if b then 0 else 1).

(* notations with patterns (ssreflect): the names bound by the pattern are
   those of the abstractions of the branch *)
Module Ssr.
Import ssreflect ssrbool.
(* let: (x, y) := z in e, printed let '(x, y) := z in e *)
Check (fun z : nat * nat => 1 + let: (x, y) := z in x + y).
(* a nested pattern *)
Check (fun z : nat * (nat * nat) => 1 + let: (x, (y, w)) := z in x + y + w).
(* a constructor with a parameter and an unused name *)
Check (fun (P : nat -> Prop) (s : {n : nat | P n}) => 1 + let: exist _ x h := s in x).
(* if ... is ... then ... else *)
Check (fun o : option nat => if o is Some n then n else 0).
(* a notation for an application *)
Check (forall A B C : Prop, [/\ A, B & C] -> A).
End Ssr.

(* ---- casts: type 0, term 1 ---- *)
Check (fun n : nat => (n : nat)).

(* ---- coercions: the hidden coercion has no text, its argument keeps its
   path; with Printing Coercions it is printed ---- *)
Record box := Box { unbox :> nat }.
Check (fun b : box => b + 0).
Set Printing Coercions.
Check (fun b : box => b + 0).
Unset Printing Coercions.

(* ---- existential variables (their instance has no paths) ---- *)
Goal exists n : nat, n + 0 = 3.
Proof.
eexists.
Show.
Abort.
Goal forall m : nat, exists g : nat -> nat, g m = m.
Proof.
intros m. eexists.
Show.
Abort.

(* ---- sorts and universes ---- *)
Check (Prop, Set, Type).
Polymorphic Definition idT@{u} (A : Type@{u}) : Type@{u} := A.
Universe u.
Set Printing Universes.
Check (fun A : Type@{u} => idT@{u} A).
Unset Printing Universes.

(* ---- records and projections ---- *)
Record pt := Pt { px : nat; py : nat }.
Check (fun p : pt => px p + py (Pt 1 2)).
Set Printing Projections.
Check (fun p : pt => px p + py (Pt 1 2)).
Unset Printing Projections.
Set Primitive Projections.
Record ppt := PPt { qx : nat; qy : nat }.
Unset Primitive Projections.
Check (fun p : ppt => qx p + qy p).

(* ---- a goal: each hypothesis is tagged on its own (its type from its
   root), the conclusion too ---- *)
Goal forall (A : Prop) (p : nat * nat) (n : nat) (H : A -> n = 0),
  let m := n + 1 in (fun x : nat => x) m = match p with (a, _) => a end.
Proof.
intros A p n H m.
Show.
Abort.

(* ---- shadowed names: the printed name x0 has the path of its binder ---- *)
Goal forall x : nat, (forall x : nat, x = x) -> forall y, (fun x => x + y) x = x.
Proof.
intros x H.
Show.
Abort.

(* ---- Printing All: the implicit arguments are printed, with their paths ---- *)
Set Printing All.
Check (fun a b : nat => a + b = b + a).
Unset Printing All.

(* ---- Printing Depth: the elided subterms are printed as ..., which the
   formatter writes, with no tag of their own ---- *)
Set Printing Depth 4.
Check (fun a : nat => 1 + (2 + (3 + (4 + a)))).
Unset Printing Depth.

(* ---- the debug flag off again ---- *)
Set Debug "-subterm-paths".
Check (fun n : nat => f n 0).
