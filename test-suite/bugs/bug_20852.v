Set Primitive Projections.

Axiom Q : Type -> Prop.

Structure A := mkA { a : Type; aP : Q a }.
Canonical defaultA (a : Type) (aP : Q a) := mkA a aP.

Structure B := mkB { b : Type; bP : Q b }.

Axiom P : Type -> Prop.

Axiom BP : forall x xP, P (b (mkB x xP)).

Goal forall (x : A), P (a x).
Proof.
intro x.
Timeout 5 eapply (BP (a x)).
Unshelve.
exact (aP x).
Qed.

Axiom c : A.

Goal P (a c).
Proof.
Timeout 5 eapply (BP (a c)).
Unshelve.
exact (aP c).
Qed.
