(* Iris-style sealing *)
#[projections(primitive=yes)]
Record seal {A} (f : A) := { unseal : A; seal_eq : unseal = f }.
Arguments unseal {_ _} _.
Arguments seal_eq {_ _} _.

Definition foo_def (n : nat) : Prop := n = n.
Definition foo_aux : seal (@foo_def). Proof. eexists. reflexivity. Qed.
Definition foo := foo_aux.(unseal).
Definition bar_def (n : nat) : Prop := n = 0.
Definition bar_aux : seal (@bar_def). Proof. eexists. reflexivity. Qed.
Definition bar := bar_aux.(unseal).
Definition baz := bar.
Definition baz2 n := baz n.

Class C (P : Prop) := c : True.
#[global] Instance c_foo n : C (foo n) := I.
#[global] Instance c_bar n : C (bar n) := I.

(* each goal finds its own instance *)
Goal C (bar 3). Proof. typeclasses eauto. Qed.

(* forms that must still find c_bar *)
Goal C (unseal bar_aux 3). Proof. typeclasses eauto. Qed.
Goal C (baz 3). Proof. typeclasses eauto. Qed.
Goal C (baz2 3). Proof. typeclasses eauto. Qed.
Goal C (unseal {| unseal := unseal bar_aux; seal_eq := seal_eq bar_aux |} 3). Proof. typeclasses eauto. Qed.
Goal C ((fun n => bar n) 3). Proof. typeclasses eauto. Qed.
Goal exists n, C (bar n). Proof. eexists. typeclasses eauto. Unshelve. exact 0. Qed.
Goal C (foo 1). Proof. typeclasses eauto. Qed.

(* instance stated on the literal form, goal on the sealed constant *)
Class D (P : Prop) := d : True.
#[global] Instance d_lit n : D (unseal foo_aux n) := I.
Goal D (foo 3). Proof. typeclasses eauto. Qed.
Goal D (unseal foo_aux 3). Proof. typeclasses eauto. Qed.

(* unapplied and eta-expanded functions *)
Class E (f : nat -> Prop) := e : True.
#[global] Instance e_foo : E foo := I.
Goal E foo. Proof. typeclasses eauto. Qed.
Goal E (fun n => foo n). Proof. typeclasses eauto. Qed.
Goal E (unseal foo_aux). Proof. typeclasses eauto. Qed.
Goal E (fun n => unseal foo_aux n). Proof. typeclasses eauto. Qed.

(* instance with a pattern variable for the sealed record *)
Class F (P : Prop) := f : True.
#[global] Instance f_any (s : seal (@bar_def)) n : F (unseal s n) := I.
Goal F (bar 3). Proof. typeclasses eauto. Qed.

(* Hint Extern keyed on the sealed constant *)
Class G (P : Prop) := g : True.
#[global] Hint Extern 0 (G (bar _)) => exact I : typeclass_instances.
Goal G (bar 3). Proof. typeclasses eauto. Qed.

(* section variable as the sealed record *)
Section S.
  Context (s : seal (@foo_def)) (t : seal (@foo_def)).
  Definition qs := s.(unseal).
  Definition qt := t.(unseal).
  #[local] Instance c_qs n : C (qs n) := I.
  Goal C (qs 1). Proof. typeclasses eauto. Qed.
  Goal C (unseal s 1). Proof. typeclasses eauto. Qed.
End S.
#[global] Instance c_qs' s n : C (qs s n) := I.
Goal forall s, C (qs s 1). Proof. intros. typeclasses eauto. Qed.
Goal C (qs foo_aux 1). Proof. typeclasses eauto. Qed.
