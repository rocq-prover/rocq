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

Module Bidi.

Class succ (m n : nat) := mk_succ { pf : n = S m }.
Hint Mode succ ! - : typeclass_instances.
Instance dflt_succ n : succ n (S n) := @mk_succ n (S n) eq_refl.
Definition phant (n : nat) := nat.
Definition foo (n : nat) {m : nat} `{succ n m} k (eq : k = m) : phant n := k.

(* & ? : the expected type gives n := 2, then resolution gives m := 3 *)
Arguments foo _ _ _ & ? _ _.
Check @foo _ _ _ 3 eq_refl : phant 2.
Definition x1 := @foo _ _ _ 3 eq_refl : phant 2.
Fail Check @foo _ _ _ 10 eq_refl : phant 2.
Check @foo _ _ _ ltac:(match goal with |- nat => exact 3 end)
                 ltac:(match goal with |- _ = 3 => reflexivity end) : phant 2.
(* no expected type: as ? alone *)
Fail Definition x2 := @foo _ _ _ 3 eq_refl.
Definition x2 := @foo 2 _ _ 3 ltac:(match goal with |- _ = 3 => reflexivity end).
(* no argument on the right of the modifiers *)
Definition bar (n : nat) {m : nat} `{succ n m} : phant n := m.
Arguments bar _ _ _ & ?.
Definition x3 := @bar _ _ _ : phant 2.
Check eq_refl : x3 = 3.

(* the trigger is further on the right: still after the unification *)
Arguments foo _ & _ _ ? _ _.
Check @foo _ _ _ ltac:(match goal with |- nat => exact 3 end)
                 ltac:(match goal with |- _ = 3 => reflexivity end) : phant 2.
Arguments foo _ _ _ & _ ? _.
Check @foo _ _ _ 3 ltac:(match goal with |- _ = 3 => reflexivity end) : phant 2.
Fail Check @foo _ _ _ 10 eq_refl : phant 2.

(* ? & : resolution runs before n is known: it is blocked by the mode and
   postponed to the end, so m is unknown while typing the arguments *)
Arguments foo _ _ _ ? & _ _.
Definition x4 := @foo _ _ _ 3 eq_refl : phant 2.
Fail Check @foo _ _ _ 3 ltac:(match goal with |- _ = 3 => reflexivity end) : phant 2.
Check @foo _ _ _ 10 eq_refl : phant 2.

End Bidi.

Module BidiSections.

Import Bidi.

Section S.
Variable T : Type.
Definition foo (t : T) (n : nat) {m : nat} `{succ n m} k (eq : k = m) : phant n := k.
#[global] Arguments foo _ _ _ _ & ? _ _.
End S.

(* The relative order of & and ? survives discharge *)
Definition x := @foo unit tt _ _ _ 3 eq_refl : phant 2.
Fail Check @foo unit tt _ _ _ 10 eq_refl : phant 2.

End BidiSections.
