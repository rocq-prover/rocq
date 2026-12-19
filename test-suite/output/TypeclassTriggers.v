Class Carrier (A : Type) := { carrier : Type; witness : carrier }.

Definition g (A : Type) {C : Carrier A} (x : A) (y : nat) : unit := tt.

(* Without trigger, the instance is looked for at the end *)
Goal unit. Proof. Fail exact (g nat 1 true). Abort.

Arguments g _ _ ? _ _.
About g.

(* With the trigger, the missing instance is reported before typing [true] *)
Goal unit. Proof. Fail exact (g nat 1 true). Abort.

(* With refine, the instance is left as a goal *)
#[refine] Definition x := g nat 1 0.
Proof.
  Show.
  exact {| carrier := nat; witness := 0 |}.
Defined.

Arguments g : clear typeclass trigger.
About g.
