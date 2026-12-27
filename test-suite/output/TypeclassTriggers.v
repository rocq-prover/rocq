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

(* The relative order of & and ? matters *)
Class succ (m n : nat) := mk_succ { pf : n = S m }.
Hint Mode succ ! - : typeclass_instances.
Instance dflt_succ n : succ n (S n) := @mk_succ n (S n) eq_refl.
Definition phant (n : nat) := nat.
Definition foo (n : nat) {m : nat} `{succ n m} k (eq : k = m) : phant n := k.

(* unify with the expected type, then resolve: m is 3 *)
Arguments foo _ _ _ & ? _ _.
About foo.
Fail Definition x1 := @foo _ _ _ 10 eq_refl : phant 2.

(* resolve, then unify with the expected type *)
Arguments foo _ _ _ ? & _ _.
About foo.
Fail Definition x1 := @foo _ _ _ 10 eq_refl : phant 2.
