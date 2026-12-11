From Corelib Require Import PrimInt63 CarryType.
Open Scope uint63_scope.
Set Kernel Conversion Cache.

(* If global [fconstr] cells that persist across different instances of the
   conversion cache are not given fresh ids, there can be unsound cache hits
   due to cell "impersonation". *)

Definition p1 : (@C0 int 3 , tt) = (addc 1 2 , tt) := eq_refl.

Lemma bad : (tt,  Empty_set, addc 1 2) = ((fun (T : Set) (x : T) => (tt,  T, @C0 T x)) int 3).
Proof. exact_no_check (@eq_refl _ (tt,  Empty_set, addc 1 2)). Fail Qed.
Abort.

(* If the previous definition were accepted, the following proof of [False]
   could be defined.*)
(* Definition boom : False :=
  match (match eq_sym (f_equal (fun p => snd (fst p)) bad) in _ = T return T with eq_refl => 0 end : Empty_set) with end.
Print Assumptions boom. *)
(* Axioms:
   int : Set
   addc : int -> int -> carry int *)
