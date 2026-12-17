(* Extraction of a sort-polymorphic fixpoint whose body builds a constructor
   of a sort-polymorphic inductive at the fixpoint's own quality: the body
   must be instantiated at the extracted instance (used to fail with
   Anomaly "Non-ground instance"). *)
From Corelib Require Extraction.
Set Universe Polymorphism.

Inductive pdom@{s;u} {A : Type@{u}} (x : A) : list A -> Univ@{s;u} :=
| here xs : pdom x (cons x xs)
| there y xs : pdom x xs -> pdom x (cons y xs).

Fixpoint pmap@{s;u v} {A : Type@{u}} {B : Type@{v}} (l : list A)
  : (forall x, pdom@{s;u} x l -> B) -> list B :=
  match l with
  | nil => fun _ => nil
  | cons x xs => fun fn =>
    cons (fn x (here x xs)) (pmap xs (fun y d => fn y (there y x xs d)))
  end.

Extraction pmap.

(* The variant at a logical quality: its recursive calls refer to itself. *)
Definition pmap_prop@{u v} {A : Type@{u}} {B : Type@{v}} (l : list A)
  (f : forall x, pdom@{Prop;u} x l -> B) : list B :=
  pmap@{Prop;u v} l f.

Recursive Extraction pmap pmap_prop.
