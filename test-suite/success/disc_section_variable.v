(* The head of a constant body must not depend on the hypotheses of the goal
   in which the hint net is built. *)
Class P (R : nat -> Prop) := p : True.
Inductive Ra : nat -> Prop := .

Section S.
  Variable f : nat -> Prop.
  Definition c := f.
  #[local] Instance i : P c := I.

  (* A local definition hides the section variable during the first search. *)
  Goal P Ra.
  Proof. clear f. pose (f := Ra). try typeclasses eauto. Abort.

  Goal P f. Proof. typeclasses eauto. Qed.
  Goal P c. Proof. typeclasses eauto. Qed.
End S.
