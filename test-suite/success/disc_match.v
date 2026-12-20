(* A match on a visible constructor gets the head of the selected branch. *)
Class Dist A := dist : nat -> A -> A -> Prop.
(* a structure without primitive projections *)
Structure cm := Cm { cm_car :> Type; cm_dist : Dist cm_car; cm_op : cm_car -> cm_car -> cm_car }.
Inductive R1 (n : nat) : nat -> nat -> Prop := .
Inductive R2 (n : nat) : bool -> bool -> Prop := .
Canonical Structure natC := Cm nat R1 plus.
Canonical Structure boolC := Cm bool R2 andb.
Definition wrapC := natC.
Inductive two := A1 | A2.
Definition sel (t : two) : Type := match t with A1 => nat | A2 => bool end.

Class P (T : Type) := p : True.
#[global] Instance p_nat : P (cm_car natC) := I.
#[global] Instance p_bool : P bool := I.
#[global] Instance p_sel : P (sel A2) := I.
Class Q {T} (R : T -> T -> Prop) := q : True.
#[global] Instance q_nat n : Q (@dist natC (cm_dist natC) n) := I.
#[global] Instance q_other n : Q (R2 n) := I.
#[global] Instance q_other' : Q (@eq unit) := I.

Section S.
Variable (n : nat).
Goal P (cm_car natC). typeclasses eauto. Qed.
Goal P nat. typeclasses eauto. Qed.
Goal P (cm_car boolC). typeclasses eauto. Qed.
Goal P (cm_car wrapC). typeclasses eauto. Qed.
Goal P (sel A1). typeclasses eauto. Qed.
Goal P (sel A2). typeclasses eauto. Qed.
Goal P bool. typeclasses eauto. Qed.
Goal Q (@dist natC (cm_dist natC) n). typeclasses eauto. Qed.
Goal Q (R1 n). typeclasses eauto. Qed.
Goal Q (@dist boolC (cm_dist boolC) n). typeclasses eauto. Qed.
Goal Q (@dist wrapC (cm_dist wrapC) n). typeclasses eauto. Qed.
Goal exists c : cm, P (cm_car c). eexists. typeclasses eauto. Qed.
Goal P (cm_car (Cm nat R1 plus)). typeclasses eauto. Qed.
Goal P (cm_car (Cm bool R2 andb)). typeclasses eauto. Qed.
Goal forall (y := A2), P (sel y). intros. typeclasses eauto. Qed.
Goal forall (t : two) (H : P (sel t)), P (sel t). intros. typeclasses eauto. Qed.
End S.

(* A branch is examined in a later goal than the constant: the hypotheses of
   that goal must not change its head. *)
Class P2 (R : nat -> Prop) := p2 : True.
Inductive Ra : nat -> Prop := .
Section T.
  Variable f : nat -> Prop.
  Definition sel2 (t : two) := match t with A1 => Ra | A2 => f end.
  #[local] Instance i1 : P2 (sel2 A1) := I.
  Goal P2 Ra. Proof. typeclasses eauto. Qed.
  Class P3 (R : nat -> Prop) := p3 : True.
  #[local] Instance k : P3 (sel2 A2) := I.
  Goal P3 Ra.
  Proof. clear f. pose (f := Ra). try typeclasses eauto. Abort.
  Goal P3 f. Proof. typeclasses eauto. Qed.
End T.
