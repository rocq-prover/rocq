From Corelib Require Import PrimFloat FloatClass.

Open Scope float_scope.

Inductive Wrap : Set := wrap : float -> Wrap.

(* Use Eval compute so wrap_nzero contains the literal -0x0p+0 rather than
   PrimFloat.opp 0x0p+0, ensuring both are compiled as SymbValue entries. *)
Definition wrap_pzero : Wrap := Eval compute in wrap 0.
Definition wrap_nzero : Wrap := Eval compute in wrap (-0).
Definition wrap_nan : Wrap := Eval compute in wrap nan.

(* Native symbol deduplication used OCaml (=), which equates +0.0 and -0.0,
   collapsing wrap 0x0p+0 and wrap (-0x0p+0) into the same symbol table entry. *)
Fail Definition bad : wrap_pzero = wrap_nzero :=
  eq_refl wrap_pzero <<: wrap_pzero = wrap_nzero.

Definition unw (w : Wrap) : float :=
  match w with wrap x => x end.

Definition good_pzero : PrimFloat.classify (unw wrap_pzero) = PZero :=
  eq_refl PZero <<: PrimFloat.classify (unw wrap_pzero) = PZero.

Definition good_nzero : PrimFloat.classify (unw wrap_nzero) = NZero :=
  eq_refl NZero <<: PrimFloat.classify (unw wrap_nzero) = NZero.

Definition good_nan : PrimFloat.classify (unw wrap_nan) = NaN :=
  eq_refl NaN <<: PrimFloat.classify (unw wrap_nan) = NaN.
