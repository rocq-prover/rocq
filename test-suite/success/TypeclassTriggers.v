(* Typeclass triggers: Arguments f _ _ ? _ *)

Class Carrier (A : Type) := { carrier : Type; witness : carrier }.
#[export] Instance carrier_bool : Carrier bool := { carrier := nat; witness := 0 }.

Module Declaration.

Definition g (A : Type) {C : Carrier A} (x : carrier) : unit := tt.

Fail Arguments g ? _ _ _.
Fail Arguments g _ ? _ ? _.
Fail Arguments g _ _ _ _%_nat ? : extra scopes.
Fail Arguments g _ _ ? _ : clear typeclass trigger.

Arguments g _ _ ? _.
Arguments g : clear typeclass trigger.
(* no space between ? and the next argument *)
Arguments g _ _ ?_.
(* at the last position *)
Arguments g _ _ _ ?.
(* together with & *)
Arguments g _ _ ? & _.
Arguments g _ & _ ? _.

End Declaration.

Module Motivation.

(* The type of the last argument is computed by the instance *)
Definition k (A : Type) {C : Carrier A} (x : carrier) : unit := tt.
Fail Check k bool ltac:(constructor).
Arguments k _ _ ? _.
Check k bool ltac:(constructor).

End Motivation.

Module Refine.

(* The argument after the trigger does not depend on the instance *)
Definition g (A : Type) {C : Carrier A} (x : A) : unit := tt.
Arguments g _ _ ? _.

Check g bool true.
(* partial application *)
Check g bool.
Check @g bool.

(* unresolved instances are an error when evars are not allowed... *)
Fail Definition x := g nat 1.
Goal unit. Proof. Fail exact (g nat 1). Abort.

(* ...and are left as goals otherwise *)
Goal unit. Proof. refine (g nat 1). exact {| carrier := nat; witness := 0 |}. Qed.

#[refine] Definition x := g nat 1.
Proof.
  exact {| carrier := nat; witness := 0 |}.
Defined.

End Refine.

Module Sections.

Section S.
Variable T : Type.
Definition h (A : Type) {C : Carrier A} (x : A) (t : T) : unit := tt.
Arguments h _ _ ? _ _.
Check h bool true.
Goal T -> unit. Proof. intro t. Fail exact (h nat 1 t). Abort.
End S.

(* The trigger is shifted by the discharged section variable *)
Goal unit. Proof. Fail exact (h unit nat 1 tt). Abort.
Check h unit bool true tt.

End Sections.
