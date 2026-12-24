(* Tactic unification compares universes up to cumulativity where the
   kernel does *)

Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

(* The types of the records of two projections: the record of the lemma's
   projection only needs to be a subtype of the record of the goal's *)
Module Proj.
  Set Primitive Projections.
  Cumulative Record IsGraph@{u g} (A : Type@{u}) := { Hom : A -> A -> Type@{g} }.
  Cumulative Inductive Q@{g} (T : Type@{g}) : Prop := qI.
  Axiom L@{u g} : forall (A : Type@{u}) (G : IsGraph@{u g} A) (x y : A), Q@{g} (Hom A G x y).

  Lemma same@{u g} (A : Type@{u}) (H : IsGraph@{u g} A) (x y : A) : Q@{g} (Hom A H x y).
  Proof. apply L. Qed.

  Lemma bigger@{u g' g | g' < g} (A : Type@{u}) (H : IsGraph@{u g'} A) (x y : A) :
    Q@{g} (Hom A H x y).
  Proof. apply (L@{u g}). Qed.
End Proj.

(* auto's exact: the type of the hint is a subtype of the goal, which may
   contain evars *)
Module AutoExact.
  Inductive Wrap@{u} (n : nat) : Type@{u+1} := wrap : Type@{u} -> Wrap n.
  Inductive sig2@{u v} (A : Type@{u}) (P : A -> Type@{v}) : Type@{max(u,v)} :=
    ex2 : forall x, P x -> sig2 A P.
  Arguments ex2 {A P}.
  Axiom h : Wrap@{Set} 0.
  Create HintDb mydb.
  #[local] Hint Resolve h : mydb.

  Lemma w@{a b | a < b} : sig2@{Set b} nat (fun n => Wrap@{a} n).
  Proof. eapply ex2. auto with mydb. Defined.
End AutoExact.
