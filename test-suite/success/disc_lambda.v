(* An abstraction in the body of a constant is examined when a lookup gives
   arguments to it. *)
Set Primitive Projections.
Class Dist A := dist : nat -> A -> A -> Prop.
Structure ofe := Ofe { ofe_car :> Type; ofe_dist : Dist ofe_car }.
#[global] Hint Extern 0 (Dist _) => refine (ofe_dist _); shelve : typeclass_instances.
Inductive R1 (n : nat) : nat -> nat -> Prop := .
Inductive Rb (n : nat) : bool -> bool -> Prop := .
Inductive F2 {A} (R : A -> A -> Prop) : option A -> option A -> Prop := .
(* an abstraction on [n] only: a rigid head after one argument *)
Definition nat_dist : Dist nat := fun n => R1 n.
Canonical Structure natO := Ofe nat nat_dist.
Definition opt_dist {A : ofe} : Dist (option A) := fun n => F2 (dist n).
Canonical Structure optO (A : ofe) := Ofe (option A) opt_dist.
(* an abstraction on [n], [x] and [y]: no head for [dist n] *)
Definition bool_dist : Dist bool := fun n x y => Rb n x y.
Canonical Structure boolO := Ofe bool bool_dist.

Class Q {T} (R : T -> T -> Prop) := q : True.
#[global] Instance q_nat n : Q (@dist natO _ n) := I.
#[global] Instance q_opt (A : ofe) n : Q (@dist (optO A) _ n) := I.
#[global] Instance q_bool n : Q (@dist boolO _ n) := I.
#[global] Instance q_other : Q (@eq unit) := I.

Section S.
Variable (n : nat) (A : ofe).
Goal Q (@dist natO _ n). typeclasses eauto. Qed.
Goal Q (R1 n). typeclasses eauto. Qed.
Goal Q (@dist (optO natO) _ n). typeclasses eauto. Qed.
Goal Q (@dist (optO A) _ n). typeclasses eauto. Qed.
Goal Q (F2 (@dist natO _ n)). typeclasses eauto. Qed.
Goal Q (F2 (R1 n)). typeclasses eauto. Qed.
Goal Q (@dist boolO _ n). typeclasses eauto. Qed.
Goal Q (Rb n). typeclasses eauto. Qed.
Goal Q (fun x y => Rb n x y). typeclasses eauto. Qed.
Goal exists m, Q (@dist natO _ m). eexists. typeclasses eauto. Unshelve. exact 0. Qed.
End S.

(* The abstraction is examined in a later goal than the constant: the
   hypotheses of that goal must not change its head. *)
Class P (R : nat -> Prop) := p : True.
Inductive Ra : nat -> Prop := .
Section T.
  Variable f : nat -> Prop.
  Definition lam : nat -> nat -> Prop := fun _ => f.
  Class P2 (R : nat -> nat -> Prop) := p2 : True.
  #[local] Instance i2 : P2 lam := I.
  Goal P2 lam. Proof. typeclasses eauto. Qed.
  #[local] Instance k : P (lam 0) := I.
  Goal P Ra.
  Proof. clear f. pose (f := Ra). try typeclasses eauto. Abort.
  Goal P f. Proof. typeclasses eauto. Qed.
End T.
