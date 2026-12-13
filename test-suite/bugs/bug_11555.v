Require Import CMorphisms.
From Corelib Require Import ssreflect.

Axiom obj : Type.
Axiom equiv : obj -> obj -> Type.
Axiom equiv_trans : forall a b c, equiv a b -> equiv b c -> equiv a c.
Axiom equiv_refl : forall a, equiv a a.

Instance Reflexive_equiv : Reflexive equiv := equiv_refl.
Instance Transitive_equiv : Transitive equiv := equiv_trans.
Instance: RewriteRelation equiv := {}.

Goal forall a b c, equiv a b -> equiv b c -> equiv a c.
Proof.
  move => a b c H1 H2.
  rw H1.
  exact H2.
Qed.

Goal forall a b c, equiv a b -> equiv b c -> equiv a c.
Proof.
  move => a b c H1 H2.
  rw -H1 in H2.
  exact H2.
Qed.
