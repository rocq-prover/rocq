Polymorphic Cumulative Record WType: Type := { getWType: Type; }.

Universe u.
Inductive Freer (E: WType -> Type) (R: WType@{u}): Type@{u} :=
  | Event {X: WType} (e: E X).

Definition id {E} {T: WType@{u}} (u: Freer E T) := u.

Parameter event: forall {E T}, E T -> Freer E T.
(* Accepted with the inferred variances: WType is cumulative, and the domain of E
   is contravariant in the type of Freer's argument *)
Parameter trivial: forall {E: WType -> Type} {T} (e: E T),
  id (event e) = event e.
