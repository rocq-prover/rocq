(* The field of a canonical structure keeps its label when the term has more
   arguments, as in [dist n] where [dist] comes from a structure. Each goal has
   an instance, and discrimination must not lose it. *)

Set Primitive Projections.
Class Dist A := dist : nat -> A -> A -> Prop.
Class Equiv A := equiv : A -> A -> Prop.
Structure ofe := Ofe { ofe_car :> Type; ofe_equiv : Equiv ofe_car; ofe_dist : Dist ofe_car }.
Unset Primitive Projections.

Inductive R1 (n : nat) : nat -> nat -> Prop := .
Inductive R2 : bool -> bool -> Prop := .
Inductive R3 (A : Type) : nat -> option A -> option A -> Prop := .
Definition nat_dist : Dist nat := R1.
Definition bool_dist : Dist bool := fun n => R2.
Definition unit_dist : Dist unit := fun n x y => x = y.
Definition option_dist {A} (d : Dist A) : Dist (option A) := fun n => R3 A n.
Canonical Structure natO := Ofe nat eq nat_dist.
Canonical Structure boolO := Ofe bool eq bool_dist.
Canonical Structure unitO := Ofe unit eq unit_dist.
Canonical Structure optionO (A : ofe) := Ofe (option A) eq (option_dist (ofe_dist A)).
Definition wrapO := boolO.

Class P {A : Type} (R : A -> A -> Prop) (k : nat) := p : True.
#[global] Instance p_nat n : P (@dist natO (ofe_dist natO) n) 1 := I.
#[global] Instance p_bool n : P (@dist boolO (ofe_dist boolO) n) 2 := I.
#[global] Instance p_unit n : P (@dist unitO (ofe_dist unitO) n) 3 := I.
#[global] Instance p_opt (A : ofe) n : P (@dist (optionO A) (ofe_dist (optionO A)) n) 4 := I.
#[global] Instance p_gen (A : ofe) n : P (@dist A (ofe_dist A) n) 5 := I.
#[global] Instance p_R2 : P R2 6 := I.
#[global] Instance p_equ : P (@eq unit) 7 := I.
#[global] Instance p_R1 n : P (R1 n) 8 := I.

Section S.
Variable (n : nat) (X : ofe).
Goal P (@dist natO (ofe_dist natO) n) 1. Proof. typeclasses eauto. Qed.
Goal P (@dist boolO (ofe_dist boolO) n) 2. Proof. typeclasses eauto. Qed.
Goal P (@dist unitO (ofe_dist unitO) n) 3. Proof. typeclasses eauto. Qed.
Goal P (@dist (optionO X) (ofe_dist (optionO X)) n) 4. Proof. typeclasses eauto. Qed.
Goal P (@dist (optionO natO) (ofe_dist (optionO natO)) n) 4. Proof. typeclasses eauto. Qed.
Goal P (@dist X (ofe_dist X) n) 5. Proof. typeclasses eauto. Qed.
Goal P (@dist natO (ofe_dist natO) n) 5. Proof. typeclasses eauto. Qed.
Goal P (@dist boolO (ofe_dist boolO) n) 5. Proof. typeclasses eauto. Qed.
Goal P (@dist unitO (ofe_dist unitO) n) 5. Proof. typeclasses eauto. Qed.
Goal P (@dist boolO (ofe_dist boolO) n) 6. Proof. typeclasses eauto. Qed.
Goal P (@dist unitO (ofe_dist unitO) n) 7. Proof. typeclasses eauto. Qed.
Goal P (@dist natO (ofe_dist natO) n) 8. Proof. typeclasses eauto. Qed.
Goal P (R1 n) 1. Proof. typeclasses eauto. Qed.
Goal P (@dist wrapO (ofe_dist wrapO) n) 2. Proof. typeclasses eauto. Qed.
Goal P (@dist wrapO (ofe_dist wrapO) n) 6. Proof. typeclasses eauto. Qed.
Goal P (bool_dist n) 6. Proof. typeclasses eauto. Qed.
Goal P (nat_dist n) 1. Proof. typeclasses eauto. Qed.
Goal P (unit_dist n) 7. Proof. typeclasses eauto. Qed.
Goal P (@dist (optionO boolO) (ofe_dist (optionO boolO)) n) 4. Proof. typeclasses eauto. Qed.
Goal exists A : ofe, P (@dist A (ofe_dist A) n) 2. Proof. eexists. typeclasses eauto. Qed.
Goal exists k, P (@dist boolO (ofe_dist boolO) n) k. Proof. eexists. typeclasses eauto. Qed.
End S.
