Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.
Set Warnings "-register-all".

(* [J] occurs nested, as an argument of [list], which is a CONV position:
   [J@{u}] and [J@{v}] must be convertible there, so [u] is invariant. *)
Fail Inductive J@{+u} : Type@{u+1} := bar : Type@{u} -> list J -> J.

Inductive J@{u} : Type@{u+1} := bar : Type@{u} -> list J -> J.

Section S.
  Universes u v.
  Constraint u < v.

  Fail Definition h (T : Type@{u}) (l0 : list J@{u}) : list J@{v} :=
    match (bar@{u} T l0 : J@{v}) with bar _ l => l end.

  Fail Definition h' (T : Type@{u}) (l0 : list J@{u}) : list J@{v} := l0.
End S.

(* The nested occurrence may come before the argument which makes [u]
   relevant. *)
Fail Inductive J'@{+u} : Type@{u+1} := bar' : list J' -> Type@{u} -> J'.

(* Through a constant. *)
Definition L@{w} (A : Type@{w}) : Type@{w} := list A.

Fail Inductive JL@{+u *w | u < w} : Type@{w} :=
  barL : Type@{u} -> L@{w} JL -> JL.

Inductive JL@{=u *w | u < w} : Type@{w} :=
  barL : Type@{u} -> L@{w} JL -> JL.

(* In the type of a let-in. *)
Fail Inductive Jlet@{+u} : Type@{u+1} :=
  barlet (T : Type@{u}) (l : list Jlet := nil) : Jlet.

(* In a mutual block. *)
Fail Inductive A1@{+u} : Type@{u+1} := a1 : Type@{u} -> list A2 -> A1
with A2 : Type@{u+1} := a2 : A1 -> A2.

(* A direct recursive occurrence is in a CUMUL position: [u] stays
   covariant. *)
Inductive K@{+u} : Type@{u+1} := kbar : Type@{u} -> K -> K.

Section SK.
  Universes u v.
  Constraint u < v.

  Definition hK (k : K@{u}) : K@{v} := k.
End SK.

(* A nested occurrence only forbids the universes which are relevant to be
   covariant: [u] only occurs in a parameter and stays irrelevant. *)
Inductive I@{u} (A : Type@{u}) : Type@{u} := foo : A -> list (I A) -> I A.

Section SI.
  Universes u v.
  Constraint u < v.

  Definition hI (A : Type@{u}) (l : list (I@{u} A)) : list (I@{v} A) := l.
End SI.

(* With positivity checking disabled, a nested occurrence as the argument of
   an axiom is also in a CONV position (example by SkySkimmer). *)
Axiom F@{u} : Type@{u} -> Type@{u}.

Fail #[bypass_check(positivity)]
Inductive NP@{+u v} := np : Type@{u} -> F@{v} NP -> NP.

#[bypass_check(positivity)]
Inductive NP@{=u =v} := np : Type@{u} -> F@{v} NP -> NP.

(* [u] only occurs in a parameter and stays irrelevant. *)
#[bypass_check(positivity)]
Inductive NP'@{u =v} (A : Type@{u}) := np' : A -> F@{v} (NP' A) -> NP' A.

Section SNP.
  Universes u v.
  Constraint u < v.

  Definition hNP (A : Type@{u}) (x : F (NP'@{u v} A)) : F (NP'@{v v} A) := x.
End SNP.
